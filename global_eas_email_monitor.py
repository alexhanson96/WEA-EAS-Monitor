#!/usr/bin/env python3
"""GlobalEAS Central Alert Repository (CAR) CAP email monitor.

Polls the public IPAWS-compatible Atom feed, downloads each linked CAP XML
message, and emails new alerts affecting Iowa, Minnesota, Wisconsin, Michigan, North Dakota, or South Dakota, including RWT test alerts.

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
import urllib.error
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from email.message import EmailMessage
from email.utils import formataddr, formatdate
from urllib.parse import urljoin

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

# Only alert areas with county/state FIPS geocodes for these states are included.
# RWTs are included only when issued by a recognizable state-level agency or
# when the CAP geocodes explicitly cover an entire monitored state.
# FIPS state codes: Iowa=19, Minnesota=27, Wisconsin=55, Michigan=26,
# North Dakota=38, South Dakota=46.
TARGET_STATE_FIPS = {
    "19": "Iowa",
    "27": "Minnesota",
    "55": "Wisconsin",
    "26": "Michigan",
    "38": "North Dakota",
    "46": "South Dakota",
}

logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s %(levelname)s: %(message)s",
)
log = logging.getLogger("global-eas-monitor")


def local_name(tag):
    return tag.rsplit("}", 1)[-1].lower()


def children(element, name):
    return [x for x in list(element) if local_name(x.tag) == name.lower()]


def first_text(element, name, default=""):
    found = children(element, name)
    if found:
        return " ".join("".join(found[0].itertext()).split())
    return default


def all_text(element, name):
    return [" ".join("".join(x.itertext()).split()) for x in children(element, name)]


def parse_dt(value):
    if not value:
        return None
    try:
        dt = datetime.fromisoformat(value.strip().replace("Z", "+00:00"))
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
            "Accept": "application/atom+xml, application/xml, text/xml, */*",
        },
    )
    with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as response:
        return response.read()


def init_db():
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute("""CREATE TABLE IF NOT EXISTS sent_alerts (
            alert_id TEXT PRIMARY KEY,
            sent_time TEXT,
            alert_url TEXT,
            emailed_at TEXT NOT NULL
        )""")
        db.commit()


def was_emailed(alert_id):
    with sqlite3.connect(DATABASE_FILE) as db:
        return db.execute(
            "SELECT 1 FROM sent_alerts WHERE alert_id=?", (alert_id,)
        ).fetchone() is not None


def record_emailed(alert):
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            "INSERT OR IGNORE INTO sent_alerts VALUES (?, ?, ?, ?)",
            (alert["id"], alert["sent"], alert["url"], datetime.now(timezone.utc).isoformat()),
        )
        db.commit()


def feed_entries(root, feed_url):
    entries = [e for e in root.iter() if local_name(e.tag) == "entry"]
    output = []
    for entry in entries:
        links = []
        for link in entry.iter():
            if local_name(link.tag) != "link":
                continue
            href = link.attrib.get("href") or (link.text or "").strip()
            if href:
                links.append((link.attrib.get("rel", ""), link.attrib.get("type", ""), urljoin(feed_url, href)))
        # Prefer a CAP/XML or related link. Fall back to any non-self link.
        ordered = sorted(links, key=lambda x: (
            0 if "cap+xml" in x[1].lower() or "xml" in x[1].lower() else
            1 if x[0].lower() in ("related", "alternate", "enclosure") else
            2 if x[0].lower() != "self" else 3
        ))
        link_url = next((u for rel, typ, u in ordered if rel.lower() != "self"), "")
        entry_id = first_text(entry, "id") or link_url
        updated = first_text(entry, "updated") or first_text(entry, "published")
        output.append({"id": entry_id, "url": link_url, "updated": updated})
    return output


def parse_cap(xml_bytes, source_url, entry_id=""):
    root = ET.fromstring(xml_bytes)
    if local_name(root.tag) != "alert":
        # Some feeds wrap the CAP Alert in another XML element.
        root = next((x for x in root.iter() if local_name(x.tag) == "alert"), root)
    sent = first_text(root, "sent")
    sent_dt = parse_dt(sent)
    identifier = first_text(root, "identifier") or entry_id or hashlib.sha256(xml_bytes).hexdigest()
    event_codes = []
    for node in children(root, "code"):
        value_name = node.attrib.get("valueName", "")
        value = " ".join("".join(node.itertext()).split())
        if value:
            event_codes.append((value_name, value))
    # SAME event code is normally carried as a CAP code with valueName= SAME.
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
            a = {
                "areaDesc": first_text(area, "areaDesc"),
                "polygons": all_text(area, "polygon"),
                "circles": all_text(area, "circle"),
                "geocodes": [],
            }
            for geo in children(area, "geocode"):
                item = {"valueName": first_text(geo, "valueName"), "value": first_text(geo, "value")}
                a["geocodes"].append(item)
                geocodes.append(item)
            row["areas"].append(a)
        info_rows.append(row)

    # In CAP v1.2, SAME event codes normally live inside info/eventCode,
    # not in the alert-level <code> elements.
    same_codes = [
        item.get("value", "").upper()
        for info in info_rows for item in info["eventCodes"]
        if "same" in item.get("valueName", "").lower()
    ]
    event_code = next((v for v in same_codes if v), "")
    if not event_code:
        known = {"EAN", "EAT", "NIC", "NPT", "RMT", "RWT", "CEM", "LAE", "TOR", "SVR", "FFW"}
        event_code = next((item.get("value", "").upper()
                           for info in info_rows for item in info["eventCodes"]
                           if item.get("value", "").upper() in known), "")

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


def geocode_state_and_county(item):
    """Decode supported CAP FIPS/SAME geocodes into (state FIPS, county FIPS)."""
    value = re.sub(r"\D", "", item.get("value", ""))
    name = item.get("valueName", "").lower()

    # GlobalEAS commonly uses six-digit FIPS6 values: 0 + state + county.
    if len(value) == 6 and value[0] == "0":
        return value[1:3], value[3:6]

    # Five-digit county FIPS/SAME values: state + county.
    if len(value) == 5 and ("fips" in name or "same" in name):
        return value[:2], value[2:5]

    return None, None


def is_target_state_alert(alert):
    """Return True when at least one CAP geocode belongs to a monitored state."""
    for item in alert["geocodes"]:
        state_fips, _county_fips = geocode_state_and_county(item)
        if state_fips in TARGET_STATE_FIPS:
            return True
    return False


def is_statewide_target_alert(alert):
    """Return True when a CAP geocode explicitly targets a whole monitored state."""
    for item in alert["geocodes"]:
        state_fips, county_fips = geocode_state_and_county(item)
        if state_fips in TARGET_STATE_FIPS and county_fips == "000":
            return True
    return False


def is_state_agency_alert(alert):
    """Heuristically identify alerts issued by a monitored state's government agency."""
    text = " ".join([
        alert.get("sender", ""),
        alert.get("source", ""),
        *(info.get("senderName", "") for info in alert.get("info", [])),
    ]).lower()

    # Require both a monitored-state name/abbreviation and a government or
    # public-safety agency indicator to avoid treating generic 'state' text
    # as proof that the sender is a state agency.
    state_names = (
        "iowa", "minnesota", "wisconsin", "michigan",
        "north dakota", "south dakota",
    )
    agency_terms = (
        "state of", "state emergency", "emergency management",
        "homeland security", "department of public safety",
        "state patrol", "state police", "governor's office",
        "governorâs office", "department of", "division of emergency",
    )
    has_state = any(name in text for name in state_names)
    has_agency = any(term in text for term in agency_terms)
    return has_state and has_agency


def should_include_alert(alert):
    """Apply normal state filtering, with stricter rules for RWT messages."""
    if not is_target_state_alert(alert):
        return False
    if (alert.get("same_event_code") or "").upper() != "RWT":
        return True
    return is_statewide_target_alert(alert) or is_state_agency_alert(alert)


def fetch_alerts():
    raw_feed = http_get(FEED_URL)
    root = ET.fromstring(raw_feed)
    entries = feed_entries(root, FEED_URL)
    log.info("GlobalEAS Atom feed returned %d entries.", len(entries))
    alerts = []
    for entry in entries:
        if not entry["url"]:
            log.warning("Feed entry has no linked CAP document: %s", entry["id"])
            continue
        try:
            cap = http_get(entry["url"])
            alert = parse_cap(cap, entry["url"], entry["id"])
            alerts.append(alert)
        except Exception:
            log.exception("Could not retrieve/parse CAP entry %s", entry["url"])
    return alerts


def alert_lines(alert):
    lines = [
        f"CAP identifier: {alert['id']}",
        f"Sender: {alert['sender']}",
        f"Sent (UTC): {alert['sent']}",
        f"Status: {alert['status']}",
        f"Message type: {alert['msgType']}",
        f"Scope: {alert['scope']}",
        f"SAME event code: {alert['same_event_code'] or '(not present)'}",
        f"Other CAP event codes: {json.dumps(alert['event_codes'], ensure_ascii=False)}",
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
            f"Event codes: {json.dumps(info['eventCodes'], ensure_ascii=False)}",
            f"Parameters: {json.dumps(info['parameters'], ensure_ascii=False)}",
            f"Areas/geocodes: {json.dumps(info['areas'], ensure_ascii=False)}",
            "",
        ])
    return "\n".join(lines)


def alert_state_names(alert):
    """Return the distinct target-state names represented by CAP geocodes."""
    found = set()
    for item in alert["geocodes"]:
        state_fips, _county_fips = geocode_state_and_county(item)
        if state_fips in TARGET_STATE_FIPS:
            found.add(TARGET_STATE_FIPS[state_fips])
    return [name for name in TARGET_STATE_FIPS.values() if name in found]


def build_email(alert):
    code = alert["same_event_code"] or "Unknown"
    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "State unknown"
    if alert.get("sent_dt"):
        issued = alert["sent_dt"].astimezone(ZoneInfo("America/Chicago"))
        issued_text = issued.strftime("%b %-d, %Y %-I:%M %p CT")
    else:
        issued_text = "time unavailable"
    msg = EmailMessage()
    msg["Subject"] = f"IPAWS Monitor - {code} - {state_text} - {issued_text}"
    msg["From"] = formataddr(("IPAWS Monitor Project", EMAIL_FROM))
    msg["To"] = EMAIL_TO
    msg["Date"] = formatdate(localtime=True)
    msg.set_content(alert_lines(alert))
    return msg


def send_email(alert):
    msg = build_email(alert)
    with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=30) as server:
        server.ehlo()
        server.starttls()
        server.ehlo()
        server.login(SMTP_USERNAME, SMTP_PASSWORD)
        server.send_message(msg)


def check_once():
    now = datetime.now(timezone.utc)
    cutoff = now - timedelta(hours=LOOKBACK_HOURS)
    alerts = fetch_alerts()
    recent = []
    included_rwt = ignored_rwt_county = ignored_other_state = ignored_old = 0
    for alert in alerts:
        if not is_target_state_alert(alert):
            ignored_other_state += 1
            continue
        if not should_include_alert(alert):
            ignored_rwt_county += 1
            continue
        if (alert.get("same_event_code") or "").upper() == "RWT":
            included_rwt += 1
        if not alert["sent_dt"] or alert["sent_dt"] < cutoff:
            ignored_old += 1
            continue
        recent.append(alert)

    recent.sort(key=lambda a: a["sent_dt"] or datetime.min.replace(tzinfo=timezone.utc))
    sent_count = 0
    for alert in recent:
        if was_emailed(alert["id"]):
            continue
        try:
            send_email(alert)
            record_emailed(alert)
            sent_count += 1
            log.info("Emailed %s (%s; SAME=%s).", alert["id"],
                     next((i["event"] for i in alert["info"] if i["event"]), "CAP Alert"),
                     alert["same_event_code"] or "unknown")
        except Exception:
            log.exception("Email failed for CAP alert %s; it will retry next cycle.", alert["id"])

    log.info(
        "Cycle complete: %d feed entries; %d recent six-state alerts; %d emailed; "
        "%d statewide/state-agency RWTs included; %d county/local RWTs ignored; "
        "%d other-state/unknown-geography ignored; %d old/missing-time ignored.",
        len(alerts), len(recent), sent_count, included_rwt, ignored_rwt_county,
        ignored_other_state, ignored_old,
    )


def main():
    if not EMAIL_TO:
        raise SystemExit("Set EMAIL_TO to the destination email address(es).")
    if not SMTP_USERNAME or not SMTP_PASSWORD:
        raise SystemExit("Set SMTP_USERNAME and SMTP_PASSWORD before running.")
    init_db()
    once = os.getenv("RUN_ONCE", "false").lower() in ("1", "true", "yes")
    log.info("Starting GlobalEAS monitor (IA/MN/WI/MI/ND/SD; RWT limited to statewide or state-agency tests). Feed=%s; lookback=%.2f hours; interval=%d sec; mode=%s",
             FEED_URL, LOOKBACK_HOURS, CHECK_EVERY_SECONDS, "one-shot" if once else "continuous")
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
        time.sleep(max(5, CHECK_EVERY_SECONDS - (time.monotonic() - started)))


if __name__ == "__main__":
    main()
