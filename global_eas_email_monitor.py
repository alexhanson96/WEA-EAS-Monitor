
#!/usr/bin/env python3
"""
GlobalEAS Central Alert Repository (CAR) CAP email monitor.

Monitors all 50 U.S. states.

Alert filtering:
  - Non-RWT alerts: included when they have a recognized U.S. state geocode.
  - RWT alerts: included only when they explicitly cover an entire state.
  - County/local RWTs: excluded.

The CAR feed is documented at https://alerts.globaleas.org/ .
"""

import os
import re
import time
import json
import hashlib
import sqlite3
import smtplib
import logging
import urllib.request
import xml.etree.ElementTree as ET

from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from email.message import EmailMessage
from email.utils import formataddr, formatdate
from urllib.parse import urljoin


# ------------------------------------------------------------
# CONFIGURATION
# ------------------------------------------------------------

FEED_URL = os.getenv(
    "GLOBALEAS_FEED_URL",
    "https://alerts.globaleas.org/IPAWSOPEN_EAS_SERVICE/rest/feed",
)

CHECK_EVERY_SECONDS = int(os.getenv("CHECK_EVERY_SECONDS", "120"))
LOOKBACK_HOURS = float(os.getenv("LOOKBACK_HOURS", "2"))
DATABASE_FILE = os.getenv("DATABASE_FILE", "global_eas_alerts.sqlite3")
REQUEST_TIMEOUT = int(os.getenv("REQUEST_TIMEOUT", "30"))
USER_AGENT = os.getenv("USER_AGENT", "GlobalEAS-CAP-Email-Monitor/1.0")

SMTP_HOST = os.getenv("SMTP_HOST", "smtp.gmail.com")
SMTP_PORT = int(os.getenv("SMTP_PORT") or "587")
SMTP_USERNAME = os.getenv("SMTP_USERNAME", "")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", SMTP_USERNAME)
EMAIL_TO = os.getenv("EMAIL_TO", "")
LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()


# FIPS codes for all 50 U.S. states.
US_STATE_FIPS = {
    "01": "Alabama",
    "02": "Alaska",
    "04": "Arizona",
    "05": "Arkansas",
    "06": "California",
    "08": "Colorado",
    "09": "Connecticut",
    "10": "Delaware",
    "12": "Florida",
    "13": "Georgia",
    "15": "Hawaii",
    "16": "Idaho",
    "17": "Illinois",
    "18": "Indiana",
    "19": "Iowa",
    "20": "Kansas",
    "21": "Kentucky",
    "22": "Louisiana",
    "23": "Maine",
    "24": "Maryland",
    "25": "Massachusetts",
    "26": "Michigan",
    "27": "Minnesota",
    "28": "Mississippi",
    "29": "Missouri",
    "30": "Montana",
    "31": "Nebraska",
    "32": "Nevada",
    "33": "New Hampshire",
    "34": "New Jersey",
    "35": "New Mexico",
    "36": "New York",
    "37": "North Carolina",
    "38": "North Dakota",
    "39": "Ohio",
    "40": "Oklahoma",
    "41": "Oregon",
    "42": "Pennsylvania",
    "44": "Rhode Island",
    "45": "South Carolina",
    "46": "South Dakota",
    "47": "Tennessee",
    "48": "Texas",
    "49": "Utah",
    "50": "Vermont",
    "51": "Virginia",
    "53": "Washington",
    "54": "West Virginia",
    "55": "Wisconsin",
    "56": "Wyoming",
}


logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s %(levelname)s: %(message)s",
)

log = logging.getLogger("global-eas-monitor")


# ------------------------------------------------------------
# XML HELPERS
# ------------------------------------------------------------

def local_name(tag):
    return tag.rsplit("}", 1)[-1].lower()


def children(element, name):
    return [
        x for x in list(element)
        if local_name(x.tag) == name.lower()
    ]


def first_text(element, name, default=""):
    found = children(element, name)

    if found:
        return " ".join("".join(found[0].itertext()).split())

    return default


def all_text(element, name):
    return [
        " ".join("".join(x.itertext()).split())
        for x in children(element, name)
    ]


def parse_dt(value):
    if not value:
        return None

    try:
        dt = datetime.fromisoformat(
            value.strip().replace("Z", "+00:00")
        )

        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)

        return dt.astimezone(timezone.utc)

    except ValueError:
        return None


def http_get(url):
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": (
                "application/atom+xml, application/xml, "
                "text/xml, */*"
            ),
        },
    )

    with urllib.request.urlopen(
        req,
        timeout=REQUEST_TIMEOUT
    ) as response:
        return response.read()


# ------------------------------------------------------------
# SQLITE DUPLICATE TRACKING
# ------------------------------------------------------------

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
        return db.execute(
            "SELECT 1 FROM sent_alerts WHERE alert_id=?",
            (alert_id,)
        ).fetchone() is not None


def record_emailed(alert):
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            "INSERT OR IGNORE INTO sent_alerts VALUES (?, ?, ?, ?)",
            (
                alert["id"],
                alert["sent"],
                alert["url"],
                datetime.now(timezone.utc).isoformat(),
            ),
        )

        db.commit()


# ------------------------------------------------------------
# ATOM FEED PARSING
# ------------------------------------------------------------

def feed_entries(root, feed_url):
    entries = [
        e for e in root.iter()
        if local_name(e.tag) == "entry"
    ]

    output = []

    for entry in entries:
        links = []

        for link in entry.iter():
            if local_name(link.tag) != "link":
                continue

            href = (
                link.attrib.get("href")
                or (link.text or "").strip()
            )

            if href:
                links.append((
                    link.attrib.get("rel", ""),
                    link.attrib.get("type", ""),
                    urljoin(feed_url, href),
                ))

        ordered = sorted(
            links,
            key=lambda x: (
                0 if (
                    "cap+xml" in x[1].lower()
                    or "xml" in x[1].lower()
                ) else
                1 if x[0].lower() in (
                    "related", "alternate", "enclosure"
                ) else
                2 if x[0].lower() != "self" else
                3
            )
        )

        link_url = next(
            (
                u for rel, typ, u in ordered
                if rel.lower() != "self"
            ),
            ""
        )

        entry_id = first_text(entry, "id") or link_url

        updated = (
            first_text(entry, "updated")
            or first_text(entry, "published")
        )

        output.append({
            "id": entry_id,
            "url": link_url,
            "updated": updated,
        })

    return output


# ------------------------------------------------------------
# CAP MESSAGE PARSING
# ------------------------------------------------------------

def parse_cap(xml_bytes, source_url, entry_id=""):
    root = ET.fromstring(xml_bytes)

    if local_name(root.tag) != "alert":
        root = next(
            (
                x for x in root.iter()
                if local_name(x.tag) == "alert"
            ),
            root
        )

    sent = first_text(root, "sent")
    sent_dt = parse_dt(sent)

    identifier = (
        first_text(root, "identifier")
        or entry_id
        or hashlib.sha256(xml_bytes).hexdigest()
    )

    event_codes = []

    for node in children(root, "code"):
        value_name = node.attrib.get("valueName", "")
        value = " ".join("".join(node.itertext()).split())

        if value:
            event_codes.append((value_name, value))

    info_blocks = children(root, "info")

    info_rows = []
    geocodes = []

    for info in info_blocks:
        row = {
            "language": first_text(info, "language"),
            "category": all_text(info, "category"),
            "event": first_text(info, "event"),
            "responseType": all_text(info, "responseType"),
            "urgency": first_text(info, "urgency"),
            "severity": first_text(info, "severity"),
            "certainty": first_text(info, "certainty"),
            "effective": first_text(info, "effective"),
            "onset": first_text(info, "onset"),
            "expires": first_text(info, "expires"),
            "senderName": first_text(info, "senderName"),
            "headline": first_text(info, "headline"),
            "description": first_text(info, "description"),
            "instruction": first_text(info, "instruction"),
            "web": first_text(info, "web"),
            "contact": first_text(info, "contact"),
            "eventCodes": [],
            "parameters": [],
            "areas": [],
        }

        for code in children(info, "eventCode"):
            row["eventCodes"].append({
                "valueName": first_text(code, "valueName"),
                "value": first_text(code, "value"),
            })

        for param in children(info, "parameter"):
            row["parameters"].append({
                "valueName": first_text(param, "valueName"),
                "value": first_text(param, "value"),
            })

        for area in children(info, "area"):
            area_row = {
                "areaDesc": first_text(area, "areaDesc"),
                "polygons": all_text(area, "polygon"),
                "circles": all_text(area, "circle"),
                "geocodes": [],
            }

            for geo in children(area, "geocode"):
                item = {
                    "valueName": first_text(geo, "valueName"),
                    "value": first_text(geo, "value"),
                }

                area_row["geocodes"].append(item)
                geocodes.append(item)

            row["areas"].append(area_row)

        info_rows.append(row)

    # SAME event codes normally live inside info/eventCode.
    same_codes = [
        item.get("value", "").upper()
        for info in info_rows
        for item in info["eventCodes"]
        if "same" in item.get("valueName", "").lower()
    ]

    event_code = next(
        (v for v in same_codes if v),
        ""
    )

    if not event_code:
        known = {
            "EAN", "EAT", "NIC", "NPT", "RMT",
            "RWT", "CEM", "LAE", "TOR", "SVR", "FFW",
        }

        event_code = next(
            (
                item.get("value", "").upper()
                for info in info_rows
                for item in info["eventCodes"]
                if item.get("value", "").upper() in known
            ),
            ""
        )

    return {
        "id": identifier,
        "url": source_url,
        "sender": first_text(root, "sender"),
        "sent": sent,
        "sent_dt": sent_dt,
        "status": first_text(root, "status"),
        "msgType": first_text(root, "msgType"),
        "scope": first_text(root, "scope"),
        "source": first_text(root, "source"),
        "restriction": first_text(root, "restriction"),
        "addresses": first_text(root, "addresses"),
        "references": first_text(root, "references"),
        "incidents": first_text(root, "incidents"),
        "event_codes": event_codes,
        "same_event_code": event_code,
        "info": info_rows,
        "geocodes": geocodes,
    }


# ------------------------------------------------------------
# GEOGRAPHIC FILTERING
# ------------------------------------------------------------

def geocode_state_and_county(item):
    """
    Decode supported CAP FIPS/SAME geocodes.

    Returns:
        (state FIPS, county FIPS)

    County FIPS is None when a two-digit state-only FIPS code
    is supplied.
    """

    value = re.sub(r"\D", "", item.get("value", ""))
    name = item.get("valueName", "").lower()

    # Six-digit FIPS6:
    # leading 0 + two-digit state + three-digit county.
    if len(value) == 6 and value[0] == "0":
        return value[1:3], value[3:6]

    # Five-digit county FIPS/SAME:
    # two-digit state + three-digit county.
    if len(value) == 5 and (
        "fips" in name or "same" in name
    ):
        return value[:2], value[2:5]

    # Two-digit state FIPS code.
    if len(value) == 2 and "fips" in name:
        return value, None

    return None, None


def alert_state_names(alert):
    """Return distinct recognized U.S. states represented by CAP geocodes."""

    found = set()

    for item in alert["geocodes"]:
        state_fips, _county_fips = geocode_state_and_county(item)

        if state_fips in US_STATE_FIPS:
            found.add(US_STATE_FIPS[state_fips])

    return [
        name for name in US_STATE_FIPS.values()
        if name in found
    ]


def is_us_state_alert(alert):
    """Return True when at least one recognized U.S. state is represented."""

    return bool(alert_state_names(alert))


def is_statewide_us_alert(alert):
    """
    Return True when a CAP geocode explicitly targets an entire
    recognized U.S. state.

    Recognizes:
      - State-only two-digit FIPS geocodes.
      - County FIPS geocodes ending in 000.
      - Six-digit FIPS6 geocodes with county 000.
    """

    for item in alert["geocodes"]:
        state_fips, county_fips = geocode_state_and_county(item)

        if state_fips not in US_STATE_FIPS:
            continue

        if county_fips is None or county_fips == "000":
            return True

    return False


def is_rwt_alert(alert):
    """Identify Required Weekly Tests using SAME event codes."""

    if (
        (alert.get("same_event_code") or "").strip().upper()
        == "RWT"
    ):
        return True

    # Fallback checks for CAP event-code fields.
    for info in alert.get("info", []):
        for code in info.get("eventCodes", []):
            if code.get("value", "").strip().upper() == "RWT":
                return True

    return False


def should_include_alert(alert):
    """
    Include non-RWT alerts affecting any recognized U.S. state.

    Include RWT alerts only when they explicitly cover an entire
    recognized U.S. state.
    """

    if not is_us_state_alert(alert):
        return False

    if is_rwt_alert(alert):
        return is_statewide_us_alert(alert)

    return True


# ------------------------------------------------------------
# FETCH FEED AND CAP DOCUMENTS
# ------------------------------------------------------------

def fetch_alerts():
    raw_feed = http_get(FEED_URL)
    root = ET.fromstring(raw_feed)

    entries = feed_entries(root, FEED_URL)

    log.info(
        "GlobalEAS Atom feed returned %d entries.",
        len(entries)
    )

    alerts = []

    for entry in entries:
        if not entry["url"]:
            log.warning(
                "Feed entry has no linked CAP document: %s",
                entry["id"]
            )
            continue

        try:
            cap = http_get(entry["url"])

            alert = parse_cap(
                cap,
                entry["url"],
                entry["id"]
            )

            alerts.append(alert)

        except Exception:
            log.exception(
                "Could not retrieve/parse CAP entry %s",
                entry["url"]
            )

    return alerts


# ------------------------------------------------------------
# EMAIL FORMATTING
# ------------------------------------------------------------

def alert_lines(alert):
    lines = [
        f"CAP identifier: {alert['id']}",
        f"Sender: {alert['sender']}",
        f"Sent (UTC): {alert['sent']}",
        f"Status: {alert['status']}",
        f"Message type: {alert['msgType']}",
        f"Scope: {alert['scope']}",
        f"SAME event code: {alert['same_event_code'] or '(not present)'}",
        (
            "Other CAP event codes: "
            + json.dumps(alert["event_codes"], ensure_ascii=False)
        ),
        f"Source URL: {alert['url']}",
        "",
    ]

    for i, info in enumerate(alert["info"], 1):
        lines.extend([
            f"INFO BLOCK {i}",
            f"Language: {info['language']}",
            f"Category: {', '.join(info['category'])}",
            f"Event: {info['event']}",
            f"Headline: {info['headline']}",
            f"Urgency: {info['urgency']}",
            f"Severity: {info['severity']}",
            f"Certainty: {info['certainty']}",
            f"Effective: {info['effective']}",
            f"Onset: {info['onset']}",
            f"Expires: {info['expires']}",
            f"Sender name: {info['senderName']}",
            f"Description: {info['description']}",
            f"Instruction: {info['instruction']}",
            f"Web: {info['web']}",
            f"Contact: {info['contact']}",
            (
                "Event codes: "
                + json.dumps(info["eventCodes"], ensure_ascii=False)
            ),
            (
                "Parameters: "
                + json.dumps(info["parameters"], ensure_ascii=False)
            ),
            (
                "Areas/geocodes: "
                + json.dumps(info["areas"], ensure_ascii=False)
            ),
            "",
        ])

    return "\n".join(lines)


def build_email(alert):
    code = alert["same_event_code"] or "Unknown"

    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "State unknown"

    if alert.get("sent_dt"):
        issued = alert["sent_dt"].astimezone(
            ZoneInfo("America/Chicago")
        )

        issued_text = issued.strftime(
            "%b %-d, %Y %-I:%M %p CT"
        )
    else:
        issued_text = "time unavailable"

    msg = EmailMessage()

    msg["Subject"] = (
        f"IPAWS Monitor - {code} - {state_text} - {issued_text}"
    )

    msg["From"] = formataddr(
        ("IPAWS Monitor Project", EMAIL_FROM)
    )

    msg["To"] = EMAIL_TO
    msg["Date"] = formatdate(localtime=True)

    msg.set_content(alert_lines(alert))

    return msg


def send_email(alert):
    msg = build_email(alert)

    with smtplib.SMTP(
        SMTP_HOST,
        SMTP_PORT,
        timeout=30
    ) as server:

        server.ehlo()
        server.starttls()
        server.ehlo()

        server.login(
            SMTP_USERNAME,
            SMTP_PASSWORD
        )

        server.send_message(msg)


# ------------------------------------------------------------
# MONITORING CYCLE
# ------------------------------------------------------------

def check_once():
    now = datetime.now(timezone.utc)

    cutoff = now - timedelta(hours=LOOKBACK_HOURS)

    alerts = fetch_alerts()

    recent = []

    included_rwt = 0
    ignored_rwt_county = 0
    ignored_other_geography = 0
    ignored_old = 0

    for alert in alerts:

        if not is_us_state_alert(alert):
            ignored_other_geography += 1
            continue

        if is_rwt_alert(alert):
            if not is_statewide_us_alert(alert):
                ignored_rwt_county += 1
                continue

            included_rwt += 1

        if (
            not alert["sent_dt"]
            or alert["sent_dt"] < cutoff
        ):
            ignored_old += 1
            continue

        recent.append(alert)

    recent.sort(
        key=lambda a: (
            a["sent_dt"]
            or datetime.min.replace(tzinfo=timezone.utc)
        )
    )

    sent_count = 0

    for alert in recent:

        if was_emailed(alert["id"]):
            continue

        try:
            send_email(alert)

            record_emailed(alert)

            sent_count += 1

            log.info(
                "Emailed %s (%s; SAME=%s; states=%s).",
                alert["id"],
                next(
                    (
                        i["event"]
                        for i in alert["info"]
                        if i["event"]
                    ),
                    "CAP Alert"
                ),
                alert["same_event_code"] or "unknown",
                "/".join(alert_state_names(alert)),
            )

        except Exception:
            log.exception(
                "Email failed for CAP alert %s; "
                "it will retry next cycle.",
                alert["id"]
            )

    log.info(
        "Cycle complete: %d feed entries; "
        "%d recent all-state alerts; "
        "%d emailed; "
        "%d statewide RWTs included; "
        "%d county/local RWTs ignored; "
        "%d other-state/unknown-geography ignored; "
        "%d old/missing-time ignored.",
        len(alerts),
        len(recent),
        sent_count,
        included_rwt,
        ignored_rwt_county,
        ignored_other_geography,
        ignored_old,
    )


# ------------------------------------------------------------
# MAIN
# ------------------------------------------------------------

def main():
    if not EMAIL_TO:
        raise SystemExit(
            "Set EMAIL_TO to the destination email address(es)."
        )

    if not SMTP_USERNAME or not SMTP_PASSWORD:
        raise SystemExit(
            "Set SMTP_USERNAME and SMTP_PASSWORD before running."
        )

    init_db()

    once = os.getenv(
        "RUN_ONCE",
        "false"
    ).lower() in ("1", "true", "yes")

    log.info(
        "Starting GlobalEAS monitor "
        "(all 50 U.S. states; statewide RWTs included; "
        "county/local RWTs excluded). "
        "Feed=%s; lookback=%.2f hours; interval=%d sec; mode=%s",
        FEED_URL,
        LOOKBACK_HOURS,
        CHECK_EVERY_SECONDS,
        "one-shot" if once else "continuous",
    )

    while True:
        started = time.monotonic()

        try:
            check_once()

        except Exception:
            log.exception("Monitoring cycle failed.")

            if once:
                raise

        if once:
            break

        time.sleep(
            max(
                5,
                CHECK_EVERY_SECONDS - (
                    time.monotonic() - started
                )
            )
        )


if __name__ == "__main__":
    main()
