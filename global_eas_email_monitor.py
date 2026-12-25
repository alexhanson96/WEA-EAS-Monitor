
#!/usr/bin/env python3
"""
GlobalEAS + FEMA IPAWS EAS + FEMA PublicWEA CAP Email Monitor.

Monitors GlobalEAS CAR, FEMA IPAWS EAS, and FEMA PublicWEA.

Only these seven states are eligible for email delivery:
Minnesota, Wisconsin, Iowa, Illinois, North Dakota, South Dakota,
and Michigan.

Non-RWT alerts require a recognized geocode in one of those states.
RWT alerts are included only when explicitly statewide within one
of the seven monitored states.

Delivery:
  - Every qualifying alert goes to EMAIL_TO (the existing primary address).
  - Qualifying non-RWT alerts affecting Minnesota also go to MN_ALERT_EMAIL_TO.
  - Minnesota RWTs are excluded from the Minnesota-only copy.
  - Primary and Minnesota deliveries are tracked independently in SQLite.

Duplicate handling:
  - CAP identifier is the cross-feed deduplication key.
  - FEMA CAP details are preferred when the same identifier appears in FEMA
    and GlobalEAS; all matching source names remain in the email body.

Logging:
  - One concise INFO log line is written for every unique alert discovered,
    including alerts ignored by geography, RWT, age, or duplicate filters.
  - Log lines include event code, state, CAP area descriptions, issued time,
    sources, and the processing decision.

The FEMA channel feeds do not prove that an EAS participant aired an alert
or that a WEA carrier delivered it to a handset.
"""

import os
import re
import time
import hashlib
import json
import sqlite3
import smtplib
import logging
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET

from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from email.message import EmailMessage
from email.utils import formataddr, formatdate
from urllib.parse import urljoin


# ------------------------------------------------------------
# CONFIGURATION
# ------------------------------------------------------------

GLOBALEAS_FEED_URL = os.getenv(
    "GLOBALEAS_FEED_URL",
    "https://alerts.globaleas.org/IPAWSOPEN_EAS_SERVICE/rest/feed",
)

FEMA_EAS_ENABLED = os.getenv("FEMA_EAS_ENABLED", "true").lower() in (
    "1", "true", "yes"
)
FEMA_EAS_BASE_URL = os.getenv(
    "FEMA_EAS_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/eas/recent/",
)
FEMA_EAS_LOOKBACK_MINUTES = int(
    os.getenv("FEMA_EAS_LOOKBACK_MINUTES", "25")
)

FEMA_WEA_ENABLED = os.getenv("FEMA_WEA_ENABLED", "true").lower() in (
    "1", "true", "yes"
)
FEMA_WEA_BASE_URL = os.getenv(
    "FEMA_WEA_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/PublicWEA/recent/",
)
FEMA_WEA_LOOKBACK_MINUTES = int(
    os.getenv("FEMA_WEA_LOOKBACK_MINUTES", "25")
)

CHECK_EVERY_SECONDS = int(os.getenv("CHECK_EVERY_SECONDS", "120"))
LOOKBACK_HOURS = float(os.getenv("LOOKBACK_HOURS", "2"))
DATABASE_FILE = os.getenv("DATABASE_FILE", "global_eas_alerts.sqlite3")
REQUEST_TIMEOUT = int(os.getenv("REQUEST_TIMEOUT", "30"))
USER_AGENT = os.getenv(
    "USER_AGENT", "GlobalEAS-FEMA-EAS-WEA-CAP-Email-Monitor/4.0"
)

# Reverse-geocode CAP polygon centers for a readable approximate locality.
# Results are cached during each run; the original CAP coordinates are retained.
REVERSE_GEOCODE_ENABLED = os.getenv("REVERSE_GEOCODE_ENABLED", "true").lower() in (
    "1", "true", "yes"
)
REVERSE_GEOCODE_TIMEOUT = int(os.getenv("REVERSE_GEOCODE_TIMEOUT", "5"))
REVERSE_GEOCODE_CACHE = {}

SMTP_HOST = os.getenv("SMTP_HOST", "smtp.gmail.com")
SMTP_PORT = int(os.getenv("SMTP_PORT") or "587")
SMTP_USERNAME = os.getenv("SMTP_USERNAME", "")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", SMTP_USERNAME)
EMAIL_TO = os.getenv("EMAIL_TO", "").strip()

# Optional additional recipient for Minnesota alerts only.
# Configure MN_ALERT_EMAIL_TO as a GitHub Actions repository variable
# (or secret, if preferred). This does not replace EMAIL_TO.
MN_ALERT_EMAIL_TO = os.getenv("MN_ALERT_EMAIL_TO", "").strip()

GITHUB_RUN_NUMBER = os.getenv("GITHUB_RUN_NUMBER", "Unavailable")
GITHUB_RUN_ATTEMPT = os.getenv("GITHUB_RUN_ATTEMPT", "Unavailable")
LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()

US_STATE_FIPS = {
    "01": "Alabama", "02": "Alaska", "04": "Arizona",
    "05": "Arkansas", "06": "California", "08": "Colorado",
    "09": "Connecticut", "10": "Delaware", "12": "Florida",
    "13": "Georgia", "15": "Hawaii", "16": "Idaho",
    "17": "Illinois", "18": "Indiana", "19": "Iowa",
    "20": "Kansas", "21": "Kentucky", "22": "Louisiana",
    "23": "Maine", "24": "Maryland", "25": "Massachusetts",
    "26": "Michigan", "27": "Minnesota", "28": "Mississippi",
    "29": "Missouri", "30": "Montana", "31": "Nebraska",
    "32": "Nevada", "33": "New Hampshire", "34": "New Jersey",
    "35": "New Mexico", "36": "New York", "37": "North Carolina",
    "38": "North Dakota", "39": "Ohio", "40": "Oklahoma",
    "41": "Oregon", "42": "Pennsylvania", "44": "Rhode Island",
    "45": "South Carolina", "46": "South Dakota", "47": "Tennessee",
    "48": "Texas", "49": "Utah", "50": "Vermont",
    "51": "Virginia", "53": "Washington", "54": "West Virginia",
    "55": "Wisconsin", "56": "Wyoming",
}

# Only alerts affecting these seven states qualify for email delivery.
# FIPS codes:
# Illinois 17, Iowa 19, Michigan 26, Minnesota 27,
# North Dakota 38, South Dakota 46, Wisconsin 55.
ALLOWED_STATE_FIPS = {
    "17", "19", "26", "27", "38", "46", "55"
}

# Additional county-only coverage for MN_ALERT_EMAIL_TO.
# Values are (state FIPS, county FIPS); statewide state codes alone do not match.
MN_RECIPIENT_EXTRA_COUNTIES = {
    ("55", "109"): "St. Croix County, Wisconsin",
    ("55", "093"): "Pierce County, Wisconsin",
    ("55", "063"): "La Crosse County, Wisconsin",
    ("55", "031"): "Douglas County, Wisconsin",
    ("38", "017"): "Cass County, North Dakota",
    ("38", "035"): "Grand Forks County, North Dakota",
}

logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s %(levelname)s: %(message)s",
)
log = logging.getLogger("global-eas-monitor")


# ------------------------------------------------------------
# XML / TIME HELPERS
# ------------------------------------------------------------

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
    return [" ".join("".join(x.itertext()).split())
            for x in children(element, name)]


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


def format_local_time(value):
    dt = value if isinstance(value, datetime) else parse_dt(value)
    if not dt:
        return "time unavailable"
    return dt.astimezone(ZoneInfo("America/Chicago")).strftime(
        "%b %d, %Y %I:%M:%S %p CT"
    )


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


# ------------------------------------------------------------
# SQLITE TRACKING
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
        # Separate delivery ledger allows Minnesota delivery to be retried
        # without resending an alert already delivered to the primary address.
        db.execute("""
            CREATE TABLE IF NOT EXISTS sent_deliveries (
                alert_id TEXT NOT NULL,
                recipient_key TEXT NOT NULL,
                emailed_at TEXT NOT NULL,
                PRIMARY KEY (alert_id, recipient_key)
            )
        """)
        # Retain parsed CAP content so later Update and Cancel messages can
        # include the full text of the alerts they reference.
        db.execute("""
            CREATE TABLE IF NOT EXISTS alert_archive (
                alert_id TEXT PRIMARY KEY,
                payload_json TEXT NOT NULL,
                archived_at TEXT NOT NULL
            )
        """)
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
            (
                alert["id"], alert["sent"], alert["url"],
                datetime.now(timezone.utc).isoformat(),
            ),
        )
        db.commit()


def was_delivered(alert_id, recipient_key):
    with sqlite3.connect(DATABASE_FILE) as db:
        return db.execute(
            "SELECT 1 FROM sent_deliveries WHERE alert_id=? AND recipient_key=?",
            (alert_id, recipient_key),
        ).fetchone() is not None


def record_delivery(alert_id, recipient_key):
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            "INSERT OR IGNORE INTO sent_deliveries VALUES (?, ?, ?)",
            (alert_id, recipient_key, datetime.now(timezone.utc).isoformat()),
        )
        db.commit()


def archive_alert(alert):
    """Persist the parsed CAP alert for future Update/Cancel reference lookups."""
    payload = dict(alert)
    payload.pop("cancelled_originals", None)
    payload.pop("referenced_originals", None)
    payload["sent_dt"] = (
        payload["sent_dt"].isoformat() if payload.get("sent_dt") else None
    )
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            """
            INSERT INTO alert_archive (alert_id, payload_json, archived_at)
            VALUES (?, ?, ?)
            ON CONFLICT(alert_id) DO UPDATE SET
                payload_json=excluded.payload_json
            """,
            (
                alert["id"],
                json.dumps(payload, ensure_ascii=False),
                datetime.now(timezone.utc).isoformat(),
            ),
        )
        db.commit()


def get_archived_alert(alert_id):
    with sqlite3.connect(DATABASE_FILE) as db:
        row = db.execute(
            "SELECT payload_json FROM alert_archive WHERE alert_id=?",
            (alert_id,),
        ).fetchone()
    if not row:
        return None
    try:
        alert = json.loads(row[0])
        alert["sent_dt"] = parse_dt(alert.get("sent_dt"))
        return alert
    except (TypeError, ValueError, json.JSONDecodeError):
        log.exception("Could not read archived CAP alert %s.", alert_id)
        return None


def referenced_alert_ids(alert):
    """Extract CAP identifiers referenced by an Update or Cancel message."""
    msg_type = (alert.get("msgType") or "").strip().lower()
    if msg_type not in ("update", "cancel"):
        return []

    identifiers = []
    for reference in (alert.get("references") or "").split():
        parts = reference.split(",", 2)
        if len(parts) == 3 and parts[1] and parts[1] not in identifiers:
            identifiers.append(parts[1])
    return identifiers


def attach_referenced_originals(alert, current_alerts_by_id=None):
    """
    Attach referenced CAP alerts, preferring records from this poll.

    Both CAP Update and Cancel messages can reference earlier alerts.
    """
    originals = []
    current_alerts_by_id = current_alerts_by_id or {}

    for referenced_id in referenced_alert_ids(alert):
        original = current_alerts_by_id.get(referenced_id)

        if original is None:
            original = get_archived_alert(referenced_id)

        if original is not None:
            originals.append(original)
        else:
            log.warning(
                "%s message %s references %s, but the original CAP content "
                "is not in the local archive.",
                alert.get("msgType"), alert.get("id"), referenced_id,
            )

    alert["referenced_originals"] = originals


# ------------------------------------------------------------
# ATOM FEED PARSING
# ------------------------------------------------------------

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
                links.append((
                    link.attrib.get("rel", ""),
                    link.attrib.get("type", ""),
                    urljoin(feed_url, href),
                ))
        ordered = sorted(
            links,
            key=lambda x: (
                0 if ("cap+xml" in x[1].lower() or "xml" in x[1].lower())
                else 1 if x[0].lower() in ("related", "alternate", "enclosure")
                else 2 if x[0].lower() != "self" else 3
            ),
        )
        link_url = next(
            (u for rel, typ, u in ordered if rel.lower() != "self"), ""
        )
        entry_id = first_text(entry, "id") or link_url
        updated = first_text(entry, "updated") or first_text(entry, "published")
        output.append({"id": entry_id, "url": link_url, "updated": updated})
    return output


# ------------------------------------------------------------
# CAP MESSAGE PARSING
# ------------------------------------------------------------

def parse_cap(xml_bytes, source_url, entry_id=""):
    root = ET.fromstring(xml_bytes)
    if local_name(root.tag) != "alert":
        root = next(
            (x for x in root.iter() if local_name(x.tag) == "alert"), root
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

    info_rows = []
    geocodes = []
    for info in children(root, "info"):
        row = {
            "language": first_text(info, "language"),
            "category": all_text(info, "category"),
            "event": first_text(info, "event"),
            "responseType": all_text(info, "responseType"),
            "audience": first_text(info, "audience"),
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
            "resources": [],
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

        # Keep useful resource metadata, but omit embedded dereference payloads.
        for resource in children(info, "resource"):
            resource_row = {
                "resourceDesc": first_text(resource, "resourceDesc"),
                "mimeType": first_text(resource, "mimeType"),
                "size": first_text(resource, "size"),
                "uri": first_text(resource, "uri"),
                "digest": first_text(resource, "digest"),
            }
            if any(resource_row.values()):
                row["resources"].append(resource_row)
        info_rows.append(row)

    same_codes = [
        item.get("value", "").upper()
        for info in info_rows
        for item in info["eventCodes"]
        if "same" in item.get("valueName", "").lower()
    ]
    event_code = next((v for v in same_codes if v), "")
    if not event_code:
        known = {
            "EAN", "EAT", "NIC", "NPT", "RMT", "RWT",
            "CEM", "LAE", "TOR", "SVR", "FFW",
        }
        event_code = next(
            (
                item.get("value", "").upper()
                for info in info_rows
                for item in info["eventCodes"]
                if item.get("value", "").upper() in known
            ),
            "",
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
        "note": first_text(root, "note"),
        "references": first_text(root, "references"),
        "incidents": first_text(root, "incidents"),
        "event_codes": event_codes,
        "same_event_code": event_code,
        "info": info_rows,
        "geocodes": geocodes,
        "sources": [],
    }


# ------------------------------------------------------------
# GEOGRAPHIC FILTERING
# ------------------------------------------------------------

def geocode_state_and_county(item):
    value = re.sub(r"\D", "", item.get("value", ""))
    name = item.get("valueName", "").lower()
    if len(value) == 6 and value[0] == "0":
        return value[1:3], value[3:6]
    if len(value) == 5 and ("fips" in name or "same" in name):
        return value[:2], value[2:5]
    if len(value) == 2 and ("fips" in name or "same" in name):
        return value, None
    return None, None


def alert_state_names(alert):
    found = set()
    for item in alert["geocodes"]:
        state_fips, _county_fips = geocode_state_and_county(item)
        if state_fips in US_STATE_FIPS:
            found.add(US_STATE_FIPS[state_fips])
    return [name for name in US_STATE_FIPS.values() if name in found]


def is_us_state_alert(alert):
    """Return True only if the alert affects one of the seven monitored states."""
    for item in alert.get("geocodes", []):
        state_fips, _county_fips = geocode_state_and_county(item)
        if state_fips in ALLOWED_STATE_FIPS:
            return True
    return False


def is_statewide_us_alert(alert):
    for item in alert["geocodes"]:
        state_fips, county_fips = geocode_state_and_county(item)
        if state_fips in US_STATE_FIPS and (
            county_fips is None or county_fips == "000"
        ):
            return True
    return False


def is_rwt_alert(alert):
    if (alert.get("same_event_code") or "").strip().upper() == "RWT":
        return True
    for info in alert.get("info", []):
        for code in info.get("eventCodes", []):
            if code.get("value", "").strip().upper() == "RWT":
                return True
    return False


def is_nws_weather_alert(alert):
    """
    Identify NWS-originated weather alerts, regardless of which feed relayed
    the CAP message.

    EAS-ORG=WXR is the primary signal. When that parameter is absent, use
    explicit NWS sender/issuer identification as a conservative fallback.
    Event codes such as SVR or TOR alone are not sufficient to classify an
    alert as NWS-originated.
    """
    if alert.get("_nws_weather_origin"):
        return True

    for info in alert.get("info", []):
        for parameter in info.get("parameters", []):
            name = str(parameter.get("valueName", "")).strip().upper()
            value = str(parameter.get("value", "")).strip().upper()
            if name == "EAS-ORG" and value == "WXR":
                return True

    # Fallback for CAP messages that omit EAS-ORG. Do not infer NWS origin
    # from a weather event code alone.
    sender = str(alert.get("sender") or "").strip().lower()
    if (
        sender.endswith("@noaa.gov")
        or sender.endswith(".weather.gov")
        or "nws.noaa.gov" in sender
        or "weather.gov" in sender
    ):
        return True

    explicit_nws_fields = []
    for info in alert.get("info", []):
        explicit_nws_fields.extend([
            info.get("senderName", ""),
            info.get("headline", ""),
            info.get("description", ""),
            info.get("instruction", ""),
        ])

    for value in explicit_nws_fields:
        text = " ".join(str(value or "").lower().split())
        if (
            text == "national weather service"
            or text.startswith("national weather service ")
            or "the national weather service has issued" in text
            or "national weather service has issued" in text
        ):
            return True

    # An Update or Cancel may not repeat the original alert's issuer
    # parameters. Use explicitly referenced originals when available.
    for original in alert.get("referenced_originals", []):
        if is_nws_weather_alert(original):
            return True

    return False


def should_include_alert(alert):
    if not is_us_state_alert(alert):
        return False
    if is_rwt_alert(alert):
        return is_statewide_us_alert(alert)
    return True


def alert_area_descriptions(alert):
    descriptions = []
    for info in alert.get("info", []):
        for area in info.get("areas", []):
            desc = " ".join((area.get("areaDesc") or "").split())
            # Some CAP messages put only SAME/FIPS codes in areaDesc while
            # listing county names in the narrative description. Prefer that
            # narrative as the readable location in the GitHub log.
            if (
                not desc
                or "location codes:" in desc.lower()
                or re.fullmatch(r"[0-9,\\s]+", desc)
            ):
                desc = " ".join((info.get("description") or "").split())
            if desc and desc not in descriptions:
                descriptions.append(desc)
    return descriptions


def alert_log_location(alert):
    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "state unknown"
    areas = alert_area_descriptions(alert)
    if areas:
        area_text = " | ".join(areas)
        if len(area_text) > 260:
            area_text = area_text[:257] + "..."
    else:
        area_text = "county/area unavailable"
    return f"{state_text}; area={area_text}"


def is_minnesota_alert(alert):
    return "Minnesota" in alert_state_names(alert)


def alert_county_fips(alert):
    """Return explicitly targeted (state FIPS, county FIPS) pairs."""
    matches = set()
    for item in alert.get("geocodes", []):
        state_fips, county_fips = geocode_state_and_county(item)
        if state_fips and county_fips and county_fips != "000":
            matches.add((state_fips, county_fips))
    return matches


def is_extra_mn_recipient_county_alert(alert):
    """True only when CAP targeting explicitly includes a selected county."""
    return bool(alert_county_fips(alert) & set(MN_RECIPIENT_EXTRA_COUNTIES))


def is_mn_recipient_alert(alert):
    """Minnesota plus the six explicitly selected neighboring counties."""
    return is_minnesota_alert(alert) or is_extra_mn_recipient_county_alert(alert)


def is_rmt_or_dmo_alert(alert):
    """Detect RMT/DMO test messages from parsed SAME/event-code fields."""
    codes = {str(alert.get("same_event_code") or "").strip().upper()}
    for info in alert.get("info", []):
        for code in info.get("eventCodes", []):
            codes.add(str(code.get("value") or "").strip().upper())
    return bool(codes & {"RMT", "DMO"})


def is_carcap_test_alert(alert):
    """Identify CARCAP-originated DMO, RWT, or RMT test records only."""
    if str(alert.get("source") or "").strip().upper() != "CARCAP":
        return False

    codes = {str(alert.get("same_event_code") or "").strip().upper()}
    for info in alert.get("info", []):
        for code in info.get("eventCodes", []):
            codes.add(str(code.get("value") or "").strip().upper())
    for _name, value in alert.get("event_codes", []):
        codes.add(str(value or "").strip().upper())

    return bool(codes & {"DMO", "RWT", "RMT"})


def is_test_alert_for_extra_counties(alert):
    return is_rwt_alert(alert) or is_rmt_or_dmo_alert(alert)


# ------------------------------------------------------------
# FEED RETRIEVAL
# ------------------------------------------------------------

def fetch_global_eas_alerts():
    raw_feed = http_get(GLOBALEAS_FEED_URL)
    root = ET.fromstring(raw_feed)
    entries = feed_entries(root, GLOBALEAS_FEED_URL)
    log.info("GlobalEAS Atom feed returned %d entries.", len(entries))
    alerts = []
    for entry in entries:
        if not entry["url"]:
            log.warning(
                "GlobalEAS entry has no linked CAP document: %s", entry["id"]
            )
            continue
        try:
            cap = http_get(entry["url"])
            alert = parse_cap(cap, entry["url"], entry["id"])
            alert["sources"] = ["GlobalEAS"]
            alerts.append(alert)
        except Exception:
            log.exception(
                "Could not retrieve/parse GlobalEAS CAP entry %s", entry["url"]
            )
    return alerts


def fetch_fema_cap_feed(feed_name, base_url, lookback_minutes):
    now = datetime.now(timezone.utc)
    since = now - timedelta(minutes=lookback_minutes)
    timestamp = since.strftime("%Y-%m-%dT%H:%M:%SZ")
    feed_url = base_url.rstrip("/") + "/" + timestamp
    log.info("Requesting FEMA %s alerts since %s.", feed_name, timestamp)

    raw = http_get(feed_url)
    root = ET.fromstring(raw)
    if local_name(root.tag) == "alert":
        alert_nodes = [root]
    else:
        alert_nodes = [
            node for node in root.iter() if local_name(node.tag) == "alert"
        ]

    alerts = []
    for node in alert_nodes:
        try:
            xml_bytes = ET.tostring(
                node, encoding="utf-8", xml_declaration=True
            )
            alert = parse_cap(xml_bytes, feed_url)
            alert["sources"] = [f"FEMA {feed_name}"]
            alerts.append(alert)
        except Exception:
            log.exception("Could not parse a CAP alert returned by FEMA %s.", feed_name)

    log.info("FEMA %s returned %d CAP alert(s).", feed_name, len(alerts))
    return alerts


def fetch_fema_eas_alerts():
    if not FEMA_EAS_ENABLED:
        log.info("FEMA EAS feed is disabled.")
        return []
    return fetch_fema_cap_feed(
        "EAS", FEMA_EAS_BASE_URL, FEMA_EAS_LOOKBACK_MINUTES
    )


def fetch_fema_wea_alerts():
    if not FEMA_WEA_ENABLED:
        log.info("FEMA WEA feed is disabled.")
        return []
    return fetch_fema_cap_feed(
        "WEA", FEMA_WEA_BASE_URL, FEMA_WEA_LOOKBACK_MINUTES
    )


# ------------------------------------------------------------
# COMBINE / DEDUPLICATE
# ------------------------------------------------------------

def fetch_all_alerts():
    collected = []
    source_successes = 0
    source_failures = 0
    sources_to_fetch = []

    if FEMA_EAS_ENABLED:
        sources_to_fetch.append(("FEMA EAS", fetch_fema_eas_alerts))
    if FEMA_WEA_ENABLED:
        sources_to_fetch.append(("FEMA WEA", fetch_fema_wea_alerts))
    sources_to_fetch.append(("GlobalEAS", fetch_global_eas_alerts))

    for source_name, fetch_function in sources_to_fetch:
        try:
            collected.extend(fetch_function())
            source_successes += 1
        except Exception:
            source_failures += 1
            log.exception("%s feed retrieval failed.", source_name)

    if source_successes == 0:
        raise RuntimeError(
            "All enabled alert sources failed. No feeds could be retrieved."
        )

    combined = {}

    def is_fema_record(alert):
        return any(
            source.startswith("FEMA ")
            for source in alert.get("sources", [])
        )

    for alert in collected:
        alert_id = alert["id"]
        if alert_id not in combined:
            combined[alert_id] = alert
            continue

        existing = combined[alert_id]
        # Preserve NWS-origin classification across duplicate feed copies.
        # FEMA details may be preferred for the email, but a GlobalEAS copy
        # can contain the EAS-ORG=WXR marker missing from the FEMA copy.
        nws_origin = (
            is_nws_weather_alert(existing)
            or is_nws_weather_alert(alert)
        )
        all_sources = list(existing.get("sources", []))
        for source in alert.get("sources", []):
            if source not in all_sources:
                all_sources.append(source)

        if is_fema_record(alert) and not is_fema_record(existing):
            preferred = dict(alert)
            preferred["sources"] = all_sources
            if nws_origin:
                preferred["_nws_weather_origin"] = True
            combined[alert_id] = preferred
        else:
            existing["sources"] = all_sources
            if nws_origin:
                existing["_nws_weather_origin"] = True
            if not existing.get("url") and alert.get("url"):
                existing["url"] = alert["url"]

    log.info(
        "Combined feed results: %d retrieved records; %d unique CAP "
        "identifiers; %d source failures.",
        len(collected), len(combined), source_failures,
    )
    return list(combined.values())


# ------------------------------------------------------------
# EMAIL FORMATTING / DELIVERY
# ------------------------------------------------------------

def _add_email_field(lines, label, value):
    if value is None:
        return
    if isinstance(value, (list, tuple, set)):
        value = ", ".join(
            str(item).strip()
            for item in value
            if item is not None and str(item).strip()
        )
    value = str(value).strip()
    if value:
        lines.append(f"{label}: {value}")


def _format_code_items(items):
    rendered = []
    for item in items or []:
        if isinstance(item, dict):
            name = str(item.get("valueName", "")).strip()
            value = str(item.get("value", "")).strip()
        else:
            try:
                name, value = item
                name, value = str(name).strip(), str(value).strip()
            except (TypeError, ValueError):
                continue
        if name or value:
            rendered.append(f"{name}: {value}" if name else value)
    return "; ".join(rendered)


def _add_parameter_fields(lines, parameters):
    """Render each CAP parameter on its own line for easier reading."""
    rendered = []

    for item in parameters or []:
        if isinstance(item, dict):
            name = str(item.get("valueName", "")).strip()
            value = str(item.get("value", "")).strip()
        else:
            try:
                name, value = item
                name = str(name).strip()
                value = str(value).strip()
            except (TypeError, ValueError):
                continue

        if name and value:
            rendered.append(f"  {name}: {value}")
        elif name:
            rendered.append(f"  {name}")
        elif value:
            rendered.append(f"  {value}")

    if rendered:
        lines.append("Parameters:")
        lines.extend(rendered)


def _parameter_values(parameters):
    """Return CAP parameters as ordered (name, value) pairs."""
    output = []
    for item in parameters or []:
        if isinstance(item, dict):
            name = str(item.get("valueName", "")).strip()
            value = str(item.get("value", "")).strip()
        else:
            try:
                name, value = item
                name, value = str(name).strip(), str(value).strip()
            except (TypeError, ValueError):
                continue
        if name or value:
            output.append((name, value))
    return output


def _format_cap_local_time(value):
    """Format CAP timestamps in Central Time, retaining the supplied precision."""
    dt = parse_dt(value)
    if not dt:
        return value or ""
    return dt.astimezone(ZoneInfo("America/Chicago")).strftime("%Y-%m-%dT%H:%M:%S CT")


def _blockchannel_description(channel):
    descriptions = {
        "NWEM": "not sent to NOAA Weather Radio",
        "EAS": "not sent to the Emergency Alert System",
        "CMAS": "not sent to Wireless Emergency Alerts",
        "PUBLIC": "not distributed through the IPAWS public channel",
    }
    code = str(channel or "").strip().upper()
    return f"{code} - {descriptions[code]}" if code in descriptions else code


def _event_code_summary(alert, info):
    event = info.get("event") or "Unspecified event"
    codes = _format_code_items(info.get("eventCodes", []))
    if not codes and alert.get("same_event_code"):
        codes = f"SAME: {alert['same_event_code']}"
    return f"{event} / {codes}" if codes else event


def polygon_centroid(polygon_text):
    """Return a simple centroid for a CAP polygon coordinate sequence."""
    points = []
    for pair in re.split(r"\\s+", str(polygon_text or "").strip()):
        if not pair:
            continue
        parts = pair.split(",")
        if len(parts) != 2:
            continue
        try:
            lat, lon = float(parts[0]), float(parts[1])
        except (TypeError, ValueError):
            continue
        if -90 <= lat <= 90 and -180 <= lon <= 180:
            points.append((lat, lon))
    if len(points) < 3:
        return None
    return (
        sum(point[0] for point in points) / len(points),
        sum(point[1] for point in points) / len(points),
    )


def reverse_geocode_locality(latitude, longitude):
    """Resolve a polygon center to an approximate city/locality when possible."""
    if not REVERSE_GEOCODE_ENABLED:
        return ""
    cache_key = (round(latitude, 3), round(longitude, 3))
    if cache_key in REVERSE_GEOCODE_CACHE:
        return REVERSE_GEOCODE_CACHE[cache_key]
    result = ""
    try:
        query = urllib.parse.urlencode({
            "format": "jsonv2",
            "lat": latitude,
            "lon": longitude,
            "zoom": 14,
            "addressdetails": 1,
        })
        request = urllib.request.Request(
            "https://nominatim.openstreetmap.org/reverse?" + query,
            headers={"User-Agent": USER_AGENT + " (CAP polygon locality lookup)"},
        )
        with urllib.request.urlopen(request, timeout=REVERSE_GEOCODE_TIMEOUT) as response:
            payload = json.loads(response.read().decode("utf-8"))
        address = payload.get("address", {})
        locality = (
            address.get("city") or address.get("town") or address.get("village")
            or address.get("municipality") or address.get("suburb")
            or address.get("neighbourhood") or address.get("hamlet")
        )
        state = address.get("state", "")
        if locality and state:
            state_abbreviations = {
                "Wisconsin": "WI", "Minnesota": "MN", "Iowa": "IA",
                "Illinois": "IL", "North Dakota": "ND",
                "South Dakota": "SD", "Michigan": "MI",
            }
            state_code = state_abbreviations.get(state, state)
            result = f"{locality}, {state_code}"
        elif locality:
            result = locality
    except Exception as exc:
        log.debug("Polygon reverse-geocoding unavailable: %s", exc)
    REVERSE_GEOCODE_CACHE[cache_key] = result
    return result


def same_code_geographic_interpretation(area):
    """Explain SAME/FIPS codes that identify an entire state."""
    interpretations = []
    for item in area.get("geocodes", []):
        value = re.sub(r"\\D", "", str(item.get("value", "")))
        name = str(item.get("valueName", "")).upper()
        state_fips = county_fips = None
        if len(value) == 6 and value[0] == "0" and ("SAME" in name or "FIPS" in name):
            state_fips, county_fips = value[1:3], value[3:6]
        elif len(value) == 5 and ("SAME" in name or "FIPS" in name):
            state_fips, county_fips = value[:2], value[2:5]
        if state_fips in US_STATE_FIPS and county_fips == "000":
            label = f"{name or 'SAME/FIPS'} code {item.get('value', '').strip()} identifies {US_STATE_FIPS[state_fips]} statewide"
            if label not in interpretations:
                interpretations.append(label)
    return interpretations


def area_geographic_interpretation(area):
    """Create readable polygon and SAME-code context without replacing raw CAP data."""
    lines = []
    locations = []
    for polygon in area.get("polygons", []) or []:
        center = polygon_centroid(polygon)
        if center:
            locality = reverse_geocode_locality(*center)
            if locality and locality not in locations:
                locations.append(locality)
    if locations:
        lines.append("Approximate polygon location: " + "; ".join(locations))
    for interpretation in same_code_geographic_interpretation(area):
        lines.append("Geographic code interpretation: " + interpretation)
    return lines


def _alert_information_lines(alert, info, index, total):
    heading = "ALERT INFORMATION" if total == 1 else f"ALERT INFORMATION {index}"
    lines = ["", heading, "--------------------"]
    _add_email_field(lines, "Event / Event codes", _event_code_summary(alert, info))
    for label, key in (
        ("Effective", "effective"),
        ("Onset", "onset"),
        ("Expires", "expires"),
        ("Sender name", "senderName"),
    ):
        value = info.get(key)
        if key in ("effective", "onset", "expires") and value:
            value = _format_cap_local_time(value)
        _add_email_field(lines, label, value)

    parameters = _parameter_values(info.get("parameters", []))
    parameter_map = {}
    for name, value in parameters:
        parameter_map.setdefault(name.upper(), []).append(value)

    cmam_text = next(iter(parameter_map.get("CMAMTEXT", [])), "")
    cmam_long_text = next(iter(parameter_map.get("CMAMLONGTEXT", [])), "")
    # For alerts without WEA-specific CMAM fields (for example, some EAS
    # messages), preserve the CAP description/instruction as readable text.
    text_value = cmam_text or info.get("description", "")
    more_value = cmam_long_text or info.get("instruction", "")
    _add_email_field(lines, "Text", text_value)
    _add_email_field(lines, "More", more_value)

    # Keep other CAP parameters, but give BLOCKCHANNEL the same plain-language
    # explanation used by the public dashboard.
    rendered_parameters = []
    for name, value in parameters:
        if name.upper() in ("CMAMTEXT", "CMAMLONGTEXT"):
            continue
        if name.upper() == "BLOCKCHANNEL":
            rendered_parameters.append("BLOCKCHANNEL: " + _blockchannel_description(value))
        elif name and value:
            rendered_parameters.append(f"{name}: {value}")
        elif name:
            rendered_parameters.append(name)
        elif value:
            rendered_parameters.append(value)
    if rendered_parameters:
        lines.append("Parameters:")
        lines.extend(rendered_parameters)

    areas = info.get("areas", [])
    for area_index, area in enumerate(areas, 1):
        area_label = "Area" if len(areas) == 1 else f"Area {area_index}"
        area_desc = str(area.get("areaDesc") or "").strip()
        if area_desc and area_desc == area_desc.lower():
            area_desc = re.sub(r"\b[a-z]", lambda match: match.group(0).upper(), area_desc)
        _add_email_field(lines, area_label, area_desc)
        lines.extend(area_geographic_interpretation(area))
        _add_email_field(lines, "Geocodes", _format_code_items(area.get("geocodes", [])))
        _add_email_field(lines, "Polygons", "; ".join(area.get("polygons", []) or []))
        _add_email_field(lines, "Circles", "; ".join(area.get("circles", []) or []))

    for label, key in (
        ("Language", "language"),
        ("Category", "category"),
        ("Response type", "responseType"),
        ("Urgency", "urgency"),
        ("Severity", "severity"),
        ("Certainty", "certainty"),
    ):
        _add_email_field(lines, label, info.get(key))
    return lines


def referenced_original_lines(original, message_type):
    """Format the human-readable portion of a referenced earlier alert."""
    if message_type == "update":
        heading = [
            "",
            "PREVIOUS ALERT SUPERSEDED BY THIS UPDATE",
            "----------------------------------------",
        ]
        prefix = "Previous"
    else:
        heading = [
            "",
            "FOR REFERENCE - ORIGINAL MESSAGE THAT IS NOW CANCELLED",
            "------------------------------------------------------",
        ]
        prefix = "Original"

    lines = heading

    _add_email_field(lines, f"{prefix} CAP identifier", original.get("id"))
    _add_email_field(lines, f"{prefix} sender", original.get("sender"))
    _add_email_field(
        lines,
        f"{prefix} issued",
        _format_cap_local_time(original.get("sent")),
    )
    _add_email_field(
        lines, f"{prefix} event code", original.get("same_event_code")
    )

    infos = original.get("info", [])
    for index, info in enumerate(infos, 1):
        lines.extend(_alert_information_lines(
            original, info, index, len(infos)
        ))
        _add_email_field(lines, f"{prefix} headline", info.get("headline"))
        _add_email_field(lines, f"{prefix} description", info.get("description"))
        _add_email_field(lines, f"{prefix} instructions", info.get("instruction"))

    return lines


def cancellation_email_lines(original, cancellation):
    """Build a concise cancellation notice using the original alert details."""
    lines = [
        "ALERT CANCELLED", "===============", "",
        "THIS ALERT WAS CANCELLED BEFORE ITS SCHEDULED EXPIRATION.",
        "The issuing agency cancelled this alert. It is no longer in effect.",
        "", "CANCELLATION DETAILS", "--------------------",
    ]
    _add_email_field(lines, "Cancelled at", _format_cap_local_time(cancellation.get("sent")))
    _add_email_field(lines, "Cancellation CAP identifier", cancellation.get("id"))
    _add_email_field(lines, "Cancellation source(s)", ", ".join(cancellation.get("sources", [])))
    lines.extend(["", "ORIGINAL ALERT DETAILS", "----------------------"])
    _add_email_field(lines, "Event code", original.get("same_event_code"))
    _add_email_field(lines, "Sender", original.get("sender"))
    _add_email_field(lines, "Originally issued", _format_cap_local_time(original.get("sent")))
    for index, info in enumerate(original.get("info", []), 1):
        lines.extend(_alert_information_lines(original, info, index, len(original.get("info", []))))
        _add_email_field(lines, "Headline", info.get("headline"))
        _add_email_field(lines, "Description", info.get("description"))
        _add_email_field(lines, "Instructions", info.get("instruction"))
    _add_email_field(lines, "Original CAP identifier", original.get("id"))
    _add_email_field(lines, "Original CAP document", original.get("url"))
    return "\n".join(lines)


def alert_lines(alert):
    source_text = ", ".join(alert.get("sources", [])) or "Unknown"
    msg_type = (alert.get("msgType") or "").strip().lower()
    has_references = bool(referenced_alert_ids(alert))

    lines = ["NEW IPAWS ALERT", "==============="]
    if msg_type in ("update", "cancel") and has_references:
        lines.extend([
            "",
            "NEW MESSAGE UPDATES/CANCELS EARLIER ALERT - PLEASE SCROLL DOWN "
            "TO SEE THE ORIGINAL MESSAGE.",
        ])
    lines.append("")
    _add_email_field(lines, "Monitoring source(s)", source_text)

    infos = alert.get("info", [])
    for index, info in enumerate(infos, 1):
        lines.extend(_alert_information_lines(alert, info, index, len(infos)))

    lines.extend(["", "CAP ALERT DETAILS", "-----------------"])
    for label, key in (
        ("CAP identifier", "id"),
        ("Sender", "sender"),
        ("Sent", "sent"),
        ("Status", "status"),
        ("Message type", "msgType"),
        ("Scope", "scope"),
        ("Source", "source"),
        ("Restriction", "restriction"),
        ("Addresses", "addresses"),
        ("Note", "note"),
        ("References", "references"),
        ("Incidents", "incidents"),
        ("SAME event code", "same_event_code"),
    ):
        value = alert.get(key)
        if key == "sent" and value:
            value = _format_cap_local_time(value)
        _add_email_field(lines, label, value)

    _add_email_field(
        lines, "Other CAP codes", _format_code_items(alert.get("event_codes", []))
    )
    _add_email_field(lines, "CAP document", alert.get("url"))

    lines.extend(["", "MONITOR DIAGNOSTICS", "-------------------"])
    _add_email_field(lines, "GitHub Actions run", f"#{GITHUB_RUN_NUMBER}")
    _add_email_field(lines, "Run attempt", GITHUB_RUN_ATTEMPT)

    msg_type = (alert.get("msgType") or "").strip().lower()
    referenced_originals = alert.get("referenced_originals", [])

    if msg_type in ("update", "cancel"):
        if referenced_originals:
            for original in referenced_originals:
                lines.extend(referenced_original_lines(original, msg_type))

        else:
            if msg_type == "update":
                lines.extend([
                    "",
                    "PREVIOUS ALERT INFORMATION NOT AVAILABLE",
                    "This update references an earlier CAP message, but its "
                    "content was not available in this monitor's local archive.",
                ])
            else:
                lines.extend([
                    "",
                    "ORIGINAL MESSAGE NOT AVAILABLE",
                    "The cancellation references an earlier CAP message, but its "
                    "content was not available in this monitor's local archive.",
                ])

    return "\n".join(lines)


def build_email(alert, recipient):
    code = alert.get("same_event_code") or "Unknown"
    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "State unknown"
    issued_text = (
        alert["sent_dt"].astimezone(ZoneInfo("America/Chicago")).strftime(
            "%b %d, %Y %I:%M %p CT"
        )
        if alert.get("sent_dt") else "time unavailable"
    )

    msg = EmailMessage()
    # Source is intentionally omitted from the subject; it remains in the body.
    cancellation = alert.get("_cancellation_notice")
    if cancellation:
        msg["Subject"] = f"CANCELLED: {code} - {state_text} - {issued_text}"
        msg.set_content(cancellation_email_lines(alert, cancellation))
    else:
        msg["Subject"] = f"IPAWS Monitor - {code} - {state_text} - {issued_text}"
        msg.set_content(alert_lines(alert))
    msg["From"] = formataddr(("IPAWS Monitor Project", EMAIL_FROM))
    msg["To"] = recipient
    msg["Date"] = formatdate(localtime=True)
    return msg


def send_email(alert, recipient):
    msg = build_email(alert, recipient)
    with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=30) as server:
        server.ehlo()
        server.starttls()
        server.ehlo()
        server.login(SMTP_USERNAME, SMTP_PASSWORD)
        server.send_message(msg)


# ------------------------------------------------------------
# PER-ALERT LOGGING
# ------------------------------------------------------------

def log_alert_discovery(alert, decision):
    sources = "+".join(alert.get("sources", [])) or "unknown"
    event = alert.get("same_event_code") or "unknown"
    location = alert_log_location(alert)
    issued = format_local_time(alert.get("sent_dt") or alert.get("sent"))
    log.info(
        "ALERT FOUND | type=%s | %s | issued=%s | source=%s | "
        "CAP=%s | decision=%s",
        event, location, issued, sources, alert.get("id", "unknown"), decision,
    )


# ------------------------------------------------------------
# MONITORING CYCLE
# ------------------------------------------------------------

def check_once():
    now = datetime.now(timezone.utc)
    cutoff = now - timedelta(hours=LOOKBACK_HOURS)
    alerts = fetch_all_alerts()

    # Save every retrieved CAP record before applying delivery filters. An
    # Update or Cancel can then look up its referenced original even if that
    # original is not itself eligible for delivery in the current cycle.
    current_alerts_by_id = {item["id"]: item for item in alerts}
    for item in alerts:
        archive_alert(item)
    for item in alerts:
        attach_referenced_originals(item, current_alerts_by_id)

    recent = []
    included_rwt = 0
    ignored_rwt_county = 0
    ignored_nws_weather = 0
    ignored_carcap_tests = 0
    ignored_other_geography = 0
    ignored_old = 0
    already_primary = 0
    emailed_primary = 0
    emailed_mn = 0
    mn_pending = 0

    global_eas_count = sum(
        1 for a in alerts if "GlobalEAS" in a.get("sources", [])
    )
    fema_eas_count = sum(
        1 for a in alerts if "FEMA EAS" in a.get("sources", [])
    )
    fema_wea_count = sum(
        1 for a in alerts if "FEMA WEA" in a.get("sources", [])
    )
    combined_source_count = sum(
        1 for a in alerts if len(a.get("sources", [])) > 1
    )

    # CAP Cancel messages are routed using the referenced original alert.
    # A cancellation may not repeat the original alert's geographic codes.
    for cancellation in alerts:
        if (cancellation.get("msgType") or "").strip().lower() != "cancel":
            continue
        if not referenced_alert_ids(cancellation):
            continue
        originals = cancellation.get("referenced_originals", [])
        if not originals:
            log_alert_discovery(cancellation, "CANCELLATION NOT SENT - original alert unavailable")
            continue
        if not cancellation.get("sent_dt") or cancellation["sent_dt"] < cutoff:
            log_alert_discovery(cancellation, "CANCELLATION IGNORED - outside lookback")
            continue

        for original in originals:
            if (is_carcap_test_alert(original) or is_nws_weather_alert(original)
                    or not is_us_state_alert(original)):
                log_alert_discovery(cancellation, "CANCELLATION IGNORED - original not eligible")
                continue
            notice = dict(original)
            notice["_cancellation_notice"] = cancellation
            cancellation_id = cancellation["id"]
            primary_key = EMAIL_TO.casefold()
            if not was_delivered(cancellation_id, primary_key):
                try:
                    send_email(notice, EMAIL_TO)
                    record_delivery(cancellation_id, primary_key)
                    log_alert_discovery(cancellation, "CANCELLATION emailed to primary recipient")
                except Exception:
                    log.exception("Primary cancellation email failed for CAP alert %s", cancellation_id)

            mn_match = is_mn_recipient_alert(original)
            extra_county = is_extra_mn_recipient_county_alert(original)
            if extra_county and not is_minnesota_alert(original) and is_test_alert_for_extra_counties(original):
                continue
            if is_minnesota_alert(original) and is_rwt_alert(original):
                continue
            if mn_match and MN_ALERT_EMAIL_TO:
                mn_key = MN_ALERT_EMAIL_TO.casefold()
                if mn_key != primary_key and not was_delivered(cancellation_id, mn_key):
                    try:
                        send_email(notice, MN_ALERT_EMAIL_TO)
                        record_delivery(cancellation_id, mn_key)
                        log_alert_discovery(cancellation, "CANCELLATION emailed to Minnesota recipient")
                    except Exception:
                        log.exception("Minnesota cancellation email failed for CAP alert %s", cancellation_id)

    # Log every unique CAP record, including ones excluded by filters.
    # CARCAP test records are suppressed independently of geography. This
    # applies only when the CAP source is CARCAP and the event is DMO, RWT,
    # or RMT; it does not suppress FEMA-feed tests or CARCAP emergency alerts.
    for alert in alerts:
        if is_carcap_test_alert(alert):
            ignored_carcap_tests += 1
            log_alert_discovery(
                alert,
                "IGNORED - CARCAP test message (source=CARCAP; DMO/RWT/RMT)",
            )
            continue

        if is_nws_weather_alert(alert):
            ignored_nws_weather += 1
            log_alert_discovery(
                alert,
                "IGNORED - NWS-originated weather alert (EAS-ORG=WXR or explicit NWS issuer)"
            )
            continue

        if not is_us_state_alert(alert):
            ignored_other_geography += 1
            log_alert_discovery(
                alert,
                "IGNORED - no monitored-state geocode"
            )
            continue

        if is_rwt_alert(alert):
            if not is_statewide_us_alert(alert):
                ignored_rwt_county += 1
                log_alert_discovery(alert, "IGNORED - county/local RWT (not statewide)")
                continue
            included_rwt += 1

        if not alert.get("sent_dt") or alert["sent_dt"] < cutoff:
            ignored_old += 1
            log_alert_discovery(alert, "IGNORED - older than LOOKBACK_HOURS or missing issue time")
            continue

        recent.append(alert)

    recent.sort(
        key=lambda a: a.get("sent_dt")
        or datetime.min.replace(tzinfo=timezone.utc)
    )

    for alert in recent:
        if (alert.get("msgType") or "").strip().lower() == "cancel":
            continue  # Cancel messages were handled through the original alert above.
        alert_id = alert["id"]
        is_mn = is_minnesota_alert(alert)
        is_rwt = is_rwt_alert(alert)

        # Preserve the existing primary delivery behavior.
        if was_emailed(alert_id):
            already_primary += 1
            primary_decision = "primary already sent"
        else:
            try:
                send_email(alert, EMAIL_TO)
                record_emailed(alert)
                emailed_primary += 1
                primary_decision = "primary emailed"
            except Exception:
                log.exception(
                    "Primary email failed for CAP alert %s; it will retry.",
                    alert_id,
                )
                primary_decision = "PRIMARY EMAIL FAILED - will retry"

        # MN copy is tracked independently. If primary delivery succeeded
        # previously but MN delivery did not, the MN copy can still be sent.
        mn_recipient_match = is_mn_recipient_alert(alert)
        extra_county_match = is_extra_mn_recipient_county_alert(alert)
        mn_decision = "not Minnesota or selected neighboring county"

        if extra_county_match and not is_mn and is_test_alert_for_extra_counties(alert):
            mn_decision = "selected-county copy excluded (RWT/RMT/DMO test)"
        elif is_mn and is_rwt:
            # Preserve the existing Minnesota rule: RWTs never go to the
            # separate Minnesota-only recipient.
            mn_decision = "Minnesota RWT excluded from MN-only email"
        elif mn_recipient_match and MN_ALERT_EMAIL_TO:
            recipient_key = MN_ALERT_EMAIL_TO.casefold()
            if MN_ALERT_EMAIL_TO.casefold() == EMAIL_TO.casefold():
                mn_decision = "MN address matches primary; no second copy"
            elif was_delivered(alert_id, recipient_key):
                mn_decision = "MN copy already sent"
            else:
                mn_pending += 1
                try:
                    send_email(alert, MN_ALERT_EMAIL_TO)
                    record_delivery(alert_id, recipient_key)
                    emailed_mn += 1
                    mn_decision = "MN copy emailed"
                except Exception:
                    log.exception(
                        "Minnesota email failed for CAP alert %s; it will retry.",
                        alert_id,
                    )
                    mn_decision = "MN EMAIL FAILED - will retry"
        elif mn_recipient_match:
            mn_decision = "MN recipient alert; MN_ALERT_EMAIL_TO not configured"

        if primary_decision == "primary already sent":
            overall = primary_decision
        else:
            overall = primary_decision
        if mn_recipient_match:
            overall += "; " + mn_decision

        log_alert_discovery(alert, overall)

    log.info(
        "Cycle complete: %d unique CAP alerts; %d recent qualifying alerts; "
        "%d primary emails sent; %d Minnesota copies sent; "
        "%d GlobalEAS records; %d FEMA EAS records; %d FEMA WEA records; "
        "%d found in multiple feeds; %d statewide RWTs included; "
        "%d county/local RWTs ignored; %d CARCAP test messages ignored; "
        "%d NWS weather alerts ignored; %d other-state/unknown-geography ignored; "
        "%d old/missing-time ignored; %d already sent to primary; "
        "%d Minnesota copies pending/attempted.",
        len(alerts), len(recent), emailed_primary, emailed_mn,
        global_eas_count, fema_eas_count, fema_wea_count,
        combined_source_count, included_rwt, ignored_rwt_county,
        ignored_carcap_tests, ignored_nws_weather, ignored_other_geography, ignored_old,
        already_primary, mn_pending,
    )


# ------------------------------------------------------------
# MAIN
# ------------------------------------------------------------

def main():
    if not EMAIL_TO:
        raise SystemExit("Set EMAIL_TO to the primary destination email address.")
    if not SMTP_USERNAME or not SMTP_PASSWORD:
        raise SystemExit("Set SMTP_USERNAME and SMTP_PASSWORD before running.")
    if FEMA_EAS_LOOKBACK_MINUTES < 1:
        raise SystemExit("FEMA_EAS_LOOKBACK_MINUTES must be at least 1.")
    if FEMA_WEA_LOOKBACK_MINUTES < 1:
        raise SystemExit("FEMA_WEA_LOOKBACK_MINUTES must be at least 1.")

    init_db()
    once = os.getenv("RUN_ONCE", "false").lower() in ("1", "true", "yes")

    log.info(
        "Starting GlobalEAS + FEMA EAS + FEMA WEA monitor "
        "(MN, WI, IA, IL, ND, SD, MI only; NWS-originated weather alerts "
        "excluded from all recipients; statewide RWTs included for primary "
        "delivery; Minnesota-only copies exclude all RWTs; "
        "county/local RWTs excluded). "
        "GlobalEAS=%s; FEMA_EAS=%s; FEMA_EAS_LOOKBACK_MINUTES=%d; "
        "FEMA_WEA=%s; FEMA_WEA_LOOKBACK_MINUTES=%d; "
        "lookback=%.2f hours; interval=%d sec; mode=%s; "
        "MN recipient=%s (Minnesota + six selected WI/ND counties); GitHub Run=#%s; Attempt=%s",
        GLOBALEAS_FEED_URL,
        "enabled" if FEMA_EAS_ENABLED else "disabled",
        FEMA_EAS_LOOKBACK_MINUTES,
        "enabled" if FEMA_WEA_ENABLED else "disabled",
        FEMA_WEA_LOOKBACK_MINUTES,
        LOOKBACK_HOURS,
        CHECK_EVERY_SECONDS,
        "one-shot" if once else "continuous",
        "configured" if MN_ALERT_EMAIL_TO else "not configured",
        GITHUB_RUN_NUMBER,
        GITHUB_RUN_ATTEMPT,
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
        time.sleep(max(5, CHECK_EVERY_SECONDS - (time.monotonic() - started)))


if __name__ == "__main__":
    main()
