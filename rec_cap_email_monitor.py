#!/usr/bin/env python3
"""
REC Networks CAP alert email monitor
------------------------------------
Checks the REC Networks CAP list every five minutes and emails every alert
whose CAP Sent time is within the last two hours.

First run: sends alerts from the previous two hours.
Later runs: sends only alerts not already recorded in SQLite.

Install:
    python -m pip install playwright beautifulsoup4
    python -m playwright install chromium

Set the SMTP environment variables below before running. For Gmail, use an
App Password (not your normal Google password).
"""

import os
import re
import time
import json
import sqlite3
import smtplib
import logging
import hashlib
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage
from email.utils import formatdate
from urllib.parse import urljoin, urlparse, parse_qs, urlencode, urlunparse

from bs4 import BeautifulSoup
from playwright.sync_api import sync_playwright, TimeoutError as PlaywrightTimeoutError


# ----------------------------- Configuration -----------------------------

BASE_URL = "https://recnet.com/cap/"
# No state filter: retrieve the general alert list.
LIST_URL = os.getenv("REC_CAP_LIST_URL", BASE_URL + "?mode=list")

CHECK_EVERY_SECONDS = int(os.getenv("CHECK_EVERY_SECONDS", "300"))
LOOKBACK_HOURS = float(os.getenv("LOOKBACK_HOURS", "2"))
DATABASE_FILE = os.getenv("DATABASE_FILE", "rec_cap_alerts.sqlite3")
HEADLESS = os.getenv("HEADLESS", "true").lower() not in ("0", "false", "no")

SMTP_HOST = os.getenv("SMTP_HOST", "smtp.gmail.com")
SMTP_PORT = int(os.getenv("SMTP_PORT") or "587")
SMTP_USERNAME = os.getenv("SMTP_USERNAME", "")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", SMTP_USERNAME)
EMAIL_TO = os.getenv("EMAIL_TO", "")  # One or more addresses, comma-separated.

LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()


# ------------------------------- Logging ---------------------------------

logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s %(levelname)s: %(message)s",
)
log = logging.getLogger("rec-cap-monitor")


# ------------------------------- Database --------------------------------

def init_db():
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute("""
            CREATE TABLE IF NOT EXISTS sent_alerts (
                alert_id TEXT PRIMARY KEY,
                sent_time TEXT,
                alert_url TEXT,
                emailed_at TEXT NOT NULL
            )
        """)
        db.commit()


def was_emailed(alert_id):
    with sqlite3.connect(DATABASE_FILE) as db:
        row = db.execute(
            "SELECT 1 FROM sent_alerts WHERE alert_id = ?", (alert_id,)
        ).fetchone()
    return row is not None


def record_emailed(alert_id, sent_time, alert_url):
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            """INSERT OR IGNORE INTO sent_alerts
               (alert_id, sent_time, alert_url, emailed_at)
               VALUES (?, ?, ?, ?)""",
            (
                alert_id,
                sent_time or "",
                alert_url,
                datetime.now(timezone.utc).isoformat(),
            ),
        )
        db.commit()


# ------------------------------ CAP parsing ------------------------------

def clean_text(value):
    return re.sub(r"\s+", " ", value or "").strip()


def parse_datetime(value):
    """Parse common CAP/REC date representations and return aware UTC datetime."""
    if not value:
        return None
    value = clean_text(value)
    candidates = [value, value.replace("Z", "+00:00")]
    for candidate in candidates:
        try:
            dt = datetime.fromisoformat(candidate)
            if dt.tzinfo is None:
                # CAP timestamps are normally UTC; assume UTC if no zone exists.
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(timezone.utc)
        except ValueError:
            pass

    for fmt in (
        "%Y-%m-%d %H:%M:%S",
        "%m/%d/%Y %H:%M:%S",
        "%m/%d/%Y %I:%M:%S %p",
        "%b %d, %Y %H:%M:%S",
        "%b %d, %Y %I:%M:%S %p",
    ):
        try:
            return datetime.strptime(value, fmt).replace(tzinfo=timezone.utc)
        except ValueError:
            continue
    return None


def alert_id_from_url(url):
    query = parse_qs(urlparse(url).query)
    values = query.get("alert", [])
    if values:
        return values[0]
    return hashlib.sha256(url.encode("utf-8")).hexdigest()


def normalize_alert_url(href):
    url = urljoin(BASE_URL, href)
    parts = urlparse(url)
    # Keep the alert identifier, but normalize the query ordering.
    query = parse_qs(parts.query)
    if "alert" not in query:
        return None
    query["mode"] = ["alert"]
    flat = [(k, v) for k, values in query.items() for v in values]
    return urlunparse((parts.scheme, parts.netloc, parts.path, "", urlencode(flat), ""))


def collect_key_value_fields(soup):
    """
    Capture key/value information in common page layouts:
    HTML tables, definition lists, and label/value elements.
    Values are kept as lists so repeated fields are not discarded.
    """
    fields = {}

    def add(key, value):
        key, value = clean_text(key), clean_text(value)
        if key and value:
            fields.setdefault(key.rstrip(": "), []).append(value)

    for row in soup.select("tr"):
        cells = row.find_all(["th", "td"], recursive=False)
        if len(cells) >= 2:
            add(cells[0].get_text(" ", strip=True),
                " | ".join(c.get_text(" ", strip=True) for c in cells[1:]))

    for dt in soup.select("dt"):
        dd = dt.find_next_sibling("dd")
        if dd:
            add(dt.get_text(" ", strip=True), dd.get_text(" ", strip=True))

    # Common label/value patterns used by Bootstrap-style pages.
    for label in soup.select("label, .label, .field-label, .key, strong, b"):
        key = clean_text(label.get_text(" ", strip=True)).rstrip(":")
        if not key or len(key) > 100:
            continue
        parent = label.parent
        if parent:
            value = clean_text(parent.get_text(" ", strip=True))
            if value and value != key:
                value = re.sub(r"^" + re.escape(key) + r"\s*:?\s*", "", value)
                if value and len(value) < 2000:
                    add(key, value)

    return fields


def extract_parameters(soup, fields):
    """
    CAP parameter blocks are often displayed as repeated parameter/value rows.
    Preserve all rows and also pick up any field whose label contains 'parameter'.
    """
    parameters = []
    for row in soup.select("tr"):
        cells = [clean_text(c.get_text(" ", strip=True))
                 for c in row.find_all(["th", "td"], recursive=False)]
        if len(cells) >= 2:
            label = cells[0].lower()
            if "parameter" in label or "value" in label or "name" in label:
                parameters.append(" | ".join(cells))

    for key, values in fields.items():
        if "parameter" in key.lower():
            for value in values:
                parameters.append(f"{key}: {value}")

    # Keep order while removing exact duplicates.
    return list(dict.fromkeys(p for p in parameters if p))


def extract_alert_details(page, alert_url):
    page.goto(alert_url, wait_until="domcontentloaded", timeout=45000)
    try:
        page.wait_for_load_state("networkidle", timeout=8000)
    except PlaywrightTimeoutError:
        pass
    page.wait_for_timeout(1200)

    html = page.content()
    soup = BeautifulSoup(html, "html.parser")
    page_text = clean_text(soup.get_text(" ", strip=True))
    fields = collect_key_value_fields(soup)

    # Also capture the document's structured data if the page embeds JSON-LD.
    embedded_json = []
    for tag in soup.select('script[type="application/ld+json"]'):
        if tag.string:
            embedded_json.append(tag.string.strip())

    parameters = extract_parameters(soup, fields)

    # Look for the CAP "sent" field by label. REC may render it as a table row.
    sent_values = []
    for key, values in fields.items():
        if key.lower().strip() in ("sent", "sent time", "sent timestamp"):
            sent_values.extend(values)

    # Fallback: extract ISO timestamps from page text and use the first plausible one.
    sent_dt = None
    for value in sent_values:
        sent_dt = parse_datetime(value)
        if sent_dt:
            break
    if not sent_dt:
        iso_candidates = re.findall(
            r"\b20\d{2}-\d{2}-\d{2}[T ]\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:?\d{2})?\b",
            page_text,
        )
        for candidate in iso_candidates:
            sent_dt = parse_datetime(candidate)
            if sent_dt:
                break

    # Best-effort headline/title.
    title = ""
    for selector in ("h1", "h2", ".alert-title", ".title"):
        node = soup.select_one(selector)
        if node:
            title = clean_text(node.get_text(" ", strip=True))
            if title:
                break
    if not title:
        title = clean_text(soup.title.get_text()) if soup.title else "CAP Alert"

    return {
        "id": alert_id_from_url(alert_url),
        "url": alert_url,
        "title": title,
        "sent_dt": sent_dt,
        "sent": sent_dt.isoformat() if sent_dt else "",
        "fields": fields,
        "parameters": parameters,
        "page_text": page_text,
        "embedded_json": embedded_json,
    }


def discover_alert_urls(page):
    page.goto(LIST_URL, wait_until="domcontentloaded", timeout=45000)
    try:
        page.wait_for_load_state("networkidle", timeout=10000)
    except PlaywrightTimeoutError:
        pass
    page.wait_for_timeout(1500)

    hrefs = page.locator('a[href*="mode=alert"][href*="alert="]').evaluate_all(
        "(els) => els.map(a => a.getAttribute('href'))"
    )
    urls = []
    seen = set()
    for href in hrefs:
        if not href:
            continue
        url = normalize_alert_url(href)
        if url and url not in seen:
            seen.add(url)
            urls.append(url)

    if not urls:
        # Some page versions may link to alert detail without mode=alert.
        hrefs = page.locator('a[href*="alert="]').evaluate_all(
            "(els) => els.map(a => a.getAttribute('href'))"
        )
        for href in hrefs:
            url = normalize_alert_url(href) if href else None
            if url and url not in seen:
                seen.add(url)
                urls.append(url)

    return urls


# ------------------------------- Email -----------------------------------

def format_field_block(fields):
    lines = []
    # Put requested high-value fields first, then all remaining captured fields.
    preferred = [
        "Alert Type", "EAS SAME Code", "Sender", "Sent", "Sent Time",
        "SAME Geocode", "Event", "Effective",
    ]
    used = set()

    def matching_key(wanted):
        for key in fields:
            if key.lower() == wanted.lower():
                return key
        return None

    for wanted in preferred:
        key = matching_key(wanted)
        if key and key not in used:
            for value in fields[key]:
                lines.append(f"{key}: {value}")
            used.add(key)

    for key, values in fields.items():
        if key not in used:
            for value in values:
                lines.append(f"{key}: {value}")
    return "\n".join(lines) if lines else "(No key/value fields were detected on the detail page.)"


def build_email(alert):
    sent_display = alert["sent"] or "Not detected"
    subject_title = alert["title"][:120]
    msg = EmailMessage()
    msg["Subject"] = f"REC CAP Alert: {subject_title}"
    msg["From"] = EMAIL_FROM
    msg["To"] = EMAIL_TO
    msg["Date"] = formatdate(localtime=True)

    body = [
        "REC NETWORKS â NEW CAP ALERT",
        "",
        f"Alert ID: {alert['id']}",
        f"Alert title: {alert['title']}",
        f"Sent (UTC): {sent_display}",
        f"Original alert: {alert['url']}",
        "",
        "CAP FIELDS / ALERT DETAILS",
        "--------------------------",
        format_field_block(alert["fields"]),
        "",
        "PARAMETERS (all detected entries)",
        "----------------------------------",
        "\n".join(alert["parameters"]) if alert["parameters"] else
            "(No separately labeled parameter rows were detected.)",
        "",
        "FULL PAGE TEXT",
        "--------------",
        alert["page_text"] or "(No page text was extracted.)",
    ]
    if alert["embedded_json"]:
        body.extend(["", "EMBEDDED STRUCTURED DATA", "------------------------"])
        body.extend(alert["embedded_json"])
    msg.set_content("\n".join(body))
    return msg


def send_email(alert):
    if not (SMTP_USERNAME and SMTP_PASSWORD and EMAIL_TO):
        raise RuntimeError(
            "Email is not configured. Set SMTP_USERNAME, SMTP_PASSWORD, and EMAIL_TO."
        )

    message = build_email(alert)
    with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=30) as server:
        server.ehlo()
        server.starttls()
        server.ehlo()
        server.login(SMTP_USERNAME, SMTP_PASSWORD)
        server.send_message(message)


# ------------------------------ Main loop -------------------------------

def check_once(browser):
    page = browser.new_page()
    try:
        urls = discover_alert_urls(page)
        log.info("Found %d alert detail links on the list page.", len(urls))
        cutoff = datetime.now(timezone.utc) - timedelta(hours=LOOKBACK_HOURS)

        # The newest alerts are usually first. Still inspect every link returned
        # by the page because page ordering can change.
        candidates = []
        for url in urls:
            try:
                alert = extract_alert_details(page, url)
                if not alert["sent_dt"]:
                    log.warning("Could not determine CAP Sent time for alert %s; skipping.",
                                alert["id"])
                    continue
                if alert["sent_dt"] < cutoff:
                    continue
                candidates.append(alert)
            except Exception:
                log.exception("Could not retrieve/parse alert page: %s", url)

        candidates.sort(key=lambda a: a["sent_dt"] or datetime.min.replace(tzinfo=timezone.utc))

        sent_count = 0
        for alert in candidates:
            if was_emailed(alert["id"]):
                continue
            try:
                send_email(alert)
                record_emailed(alert["id"], alert["sent"], alert["url"])
                sent_count += 1
                log.info("Emailed alert %s (%s).", alert["id"], alert["title"])
            except Exception:
                log.exception("Email failed for alert %s; it will be retried next cycle.",
                              alert["id"])

        log.info("Cycle complete: %d recent alerts found, %d new emails sent.",
                 len(candidates), sent_count)
    finally:
        page.close()


def main():
    if not EMAIL_TO:
        raise SystemExit("Set EMAIL_TO to the destination email address(es).")
    if not SMTP_USERNAME or not SMTP_PASSWORD:
        raise SystemExit("Set SMTP_USERNAME and SMTP_PASSWORD before running.")

    init_db()
    log.info("Starting REC CAP monitor. List=%s; lookback=%s hours; interval=%s sec",
             LIST_URL, LOOKBACK_HOURS, CHECK_EVERY_SECONDS)

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(headless=HEADLESS)
        try:
            while True:
                started = time.monotonic()
                try:
                    check_once(browser)
                except Exception:
                    log.exception("Monitoring cycle failed.")
                elapsed = time.monotonic() - started
                time.sleep(max(5, CHECK_EVERY_SECONDS - elapsed))
        finally:
            browser.close()


if __name__ == "__main__":
    main()
