#!/usr/bin/env python3
"""
GlobalEAS + FEMA IPAWS EAS + FEMA PublicWEA CAP Email Monitor.

Monitors:
  1. GlobalEAS Central Alert Repository (CAR)
  2. FEMA IPAWS EAS feed
  3. FEMA IPAWS PublicWEA feed

Geographic coverage:
  - All 50 U.S. states.

Alert filtering:
  - Non-RWT alerts: included when they have a recognized U.S. state geocode.
  - RWT alerts: included only when they explicitly cover an entire state.
  - County/local RWTs: excluded.

Duplicate handling:
  - CAP identifiers are used to deduplicate alerts across all feeds.
  - If an alert appears in multiple feeds during the same cycle, it generates
    one email identifying every source that carried it.
  - When a duplicate appears in FEMA and GlobalEAS, FEMA's CAP record supplies
    the alert details in the email; the body still lists all matching sources.

FEMA endpoints:
  EAS:      https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/eas/recent/
  PublicWEA:https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/PublicWEA/recent/

The FEMA feeds provide channel-qualified CAP messages. Their presence does
not confirm that an EAS participant aired the alert or that a WEA carrier
delivered it to a handset.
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

# Existing GlobalEAS feed.
GLOBALEAS_FEED_URL = os.getenv(
    "GLOBALEAS_FEED_URL",
    "https://alerts.globaleas.org/IPAWSOPEN_EAS_SERVICE/rest/feed",
)

# FEMA IPAWS EAS-only feed.
FEMA_EAS_ENABLED = os.getenv(
    "FEMA_EAS_ENABLED",
    "true"
).lower() in ("1", "true", "yes")

FEMA_EAS_BASE_URL = os.getenv(
    "FEMA_EAS_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/eas/recent/",
)

FEMA_EAS_LOOKBACK_MINUTES = int(
    os.getenv("FEMA_EAS_LOOKBACK_MINUTES", "25")
)

# FEMA WEA-only feed.
FEMA_WEA_ENABLED = os.getenv(
    "FEMA_WEA_ENABLED",
    "true"
).lower() in ("1", "true", "yes")

FEMA_WEA_BASE_URL = os.getenv(
    "FEMA_WEA_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/PublicWEA/recent/",
)

FEMA_WEA_LOOKBACK_MINUTES = int(
    os.getenv("FEMA_WEA_LOOKBACK_MINUTES", "25")
)

CHECK_EVERY_SECONDS = int(
    os.getenv("CHECK_EVERY_SECONDS", "120")
)

LOOKBACK_HOURS = float(
    os.getenv("LOOKBACK_HOURS", "2")
)

DATABASE_FILE = os.getenv(
    "DATABASE_FILE",
    "global_eas_alerts.sqlite3"
)

REQUEST_TIMEOUT = int(
    os.getenv("REQUEST_TIMEOUT", "30")
)

USER_AGENT = os.getenv(
    "USER_AGENT",
    "GlobalEAS-FEMA-EAS-WEA-CAP-Email-Monitor/3.0"
)

SMTP_HOST = os.getenv("SMTP_HOST", "smtp.gmail.com")
SMTP_PORT = int(os.getenv("SMTP_PORT") or "587")
SMTP_USERNAME = os.getenv("SMTP_USERNAME", "")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", SMTP_USERNAME)
EMAIL_TO = os.getenv("EMAIL_TO", "")

# GitHub Actions run identification.
GITHUB_RUN_NUMBER = os.getenv("GITHUB_RUN_NUMBER", "Unavailable")
GITHUB_RUN_ATTEMPT = os.getenv("GITHUB_RUN_ATTEMPT", "Unavailable")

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
        return " ".join(
            "".join(found[0].itertext()).split()
        )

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

        # Preserve descriptive CAP resource metadata without embedding
        # potentially large derefUri payloads in the email.
        row["resources"] = []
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
    """
    Decode supported CAP FIPS/SAME geocodes.

    Returns:
        (state FIPS, county FIPS)

    County FIPS is None when a two-digit state-only code
    is supplied.
    """

    value = re.sub(
        r"\D",
        "",
        item.get("value", "")
    )

    name = item.get("valueName", "").lower()

    if len(value) == 6 and value[0] == "0":
        return value[1:3], value[3:6]

    if len(value) == 5 and (
        "fips" in name or "same" in name
    ):
        return value[:2], value[2:5]

    if len(value) == 2 and (
        "fips" in name or "same" in name
    ):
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
# GLOBAL EAS FEED
# ------------------------------------------------------------

def fetch_global_eas_alerts():
    raw_feed = http_get(GLOBALEAS_FEED_URL)
    root = ET.fromstring(raw_feed)

    entries = feed_entries(
        root,
        GLOBALEAS_FEED_URL
    )

    log.info(
        "GlobalEAS Atom feed returned %d entries.",
        len(entries)
    )

    alerts = []

    for entry in entries:
        if not entry["url"]:
            log.warning(
                "GlobalEAS entry has no linked CAP document: %s",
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

            alert["sources"] = ["GlobalEAS"]

            alerts.append(alert)

        except Exception:
            log.exception(
                "Could not retrieve/parse GlobalEAS CAP entry %s",
                entry["url"]
            )

    return alerts


# ------------------------------------------------------------
# FEMA EAS AND PUBLIC WEA FEEDS
# ------------------------------------------------------------

def fetch_fema_cap_feed(feed_name, base_url, lookback_minutes):
    """
    Retrieve CAP messages from one FEMA channel-specific recent feed.

    The timestamp is UTC and is overlapped between monitoring cycles.
    """

    now = datetime.now(timezone.utc)
    since = now - timedelta(minutes=lookback_minutes)

    timestamp = since.strftime("%Y-%m-%dT%H:%M:%SZ")
    feed_url = base_url.rstrip("/") + "/" + timestamp

    log.info(
        "Requesting FEMA %s alerts since %s.",
        feed_name,
        timestamp
    )

    raw = http_get(feed_url)
    root = ET.fromstring(raw)

    if local_name(root.tag) == "alert":
        alert_nodes = [root]
    else:
        alert_nodes = [
            node for node in root.iter()
            if local_name(node.tag) == "alert"
        ]

    alerts = []

    for node in alert_nodes:
        try:
            xml_bytes = ET.tostring(
                node,
                encoding="utf-8",
                xml_declaration=True
            )

            alert = parse_cap(
                xml_bytes,
                feed_url
            )

            alert["sources"] = [f"FEMA {feed_name}"]
            alerts.append(alert)

        except Exception:
            log.exception(
                "Could not parse a CAP alert returned by FEMA %s.",
                feed_name
            )

    log.info(
        "FEMA %s returned %d CAP alert(s).",
        feed_name,
        len(alerts)
    )

    return alerts


def fetch_fema_eas_alerts():
    if not FEMA_EAS_ENABLED:
        log.info("FEMA EAS feed is disabled.")
        return []

    return fetch_fema_cap_feed(
        "EAS",
        FEMA_EAS_BASE_URL,
        FEMA_EAS_LOOKBACK_MINUTES
    )


def fetch_fema_wea_alerts():
    if not FEMA_WEA_ENABLED:
        log.info("FEMA WEA feed is disabled.")
        return []

    return fetch_fema_cap_feed(
        "WEA",
        FEMA_WEA_BASE_URL,
        FEMA_WEA_LOOKBACK_MINUTES
    )


# ------------------------------------------------------------
# COMBINE AND DEDUPLICATE FEEDS
# ------------------------------------------------------------

def fetch_all_alerts():
    """
    Fetch all enabled sources independently.

    A failure of one source does not prevent the others from being
    processed. Alerts sharing a CAP identifier are combined.
    """

    collected = []
    source_successes = 0
    source_failures = 0

    # FEMA feeds first, then GlobalEAS. This order is also reflected
    # in the source list and the email subject.
    sources_to_fetch = []

    if FEMA_EAS_ENABLED:
        sources_to_fetch.append(
            ("FEMA EAS", fetch_fema_eas_alerts)
        )

    if FEMA_WEA_ENABLED:
        sources_to_fetch.append(
            ("FEMA WEA", fetch_fema_wea_alerts)
        )

    sources_to_fetch.append(
        ("GlobalEAS", fetch_global_eas_alerts)
    )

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

        # Preserve every feed that carried this CAP identifier.
        all_sources = list(existing.get("sources", []))
        for source in alert.get("sources", []):
            if source not in all_sources:
                all_sources.append(source)

        # Prefer FEMA's channel-specific CAP record over GlobalEAS when
        # both feeds carry the same identifier. This ensures the email's
        # alert details come from FEMA while retaining all source labels.
        if is_fema_record(alert) and not is_fema_record(existing):
            preferred_record = dict(alert)
            preferred_record["sources"] = all_sources
            combined[alert_id] = preferred_record
        else:
            existing["sources"] = all_sources

            # When multiple FEMA feeds match, keep the first FEMA record
            # (FEMA EAS is fetched before FEMA WEA).
            if not existing.get("url") and alert.get("url"):
                existing["url"] = alert["url"]

    log.info(
        "Combined feed results: %d retrieved records; "
        "%d unique CAP identifiers; %d source failures.",
        len(collected),
        len(combined),
        source_failures,
    )

    return list(combined.values())


# ------------------------------------------------------------
# EMAIL FORMATTING
# ------------------------------------------------------------

def _add_email_field(lines, label, value):
    """Append a readable field only when it contains useful content."""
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
    """Render CAP name/value pairs without raw JSON."""
    rendered = []
    for item in items or []:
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
        if not name and not value:
            continue
        rendered.append(f"{name}: {value}" if name else value)
    return "; ".join(rendered)


def alert_lines(alert):
    """Build a readable email and omit all empty CAP fields."""
    source_text = ", ".join(alert.get("sources", [])) or "Unknown"
    lines = ["IPAWS ALERT", "===========", ""]
    _add_email_field(lines, "Monitoring source(s)", source_text)

    lines.extend(["", "ALERT DETAILS", "-------------"])
    _add_email_field(lines, "CAP identifier", alert.get("id"))
    _add_email_field(lines, "Sender", alert.get("sender"))
    _add_email_field(lines, "Sent (UTC)", alert.get("sent"))
    _add_email_field(lines, "Status", alert.get("status"))
    _add_email_field(lines, "Message type", alert.get("msgType"))
    _add_email_field(lines, "Scope", alert.get("scope"))
    _add_email_field(lines, "Source", alert.get("source"))
    _add_email_field(lines, "Restriction", alert.get("restriction"))
    _add_email_field(lines, "Addresses", alert.get("addresses"))
    _add_email_field(lines, "Note", alert.get("note"))
    _add_email_field(lines, "References", alert.get("references"))
    _add_email_field(lines, "Incidents", alert.get("incidents"))
    _add_email_field(lines, "SAME event code", alert.get("same_event_code"))
    _add_email_field(
        lines, "Other CAP codes",
        _format_code_items(alert.get("event_codes", []))
    )
    _add_email_field(lines, "CAP document", alert.get("url"))

    for i, info in enumerate(alert.get("info", []), 1):
        lines.extend(["", f"ALERT INFORMATION {i}", "--------------------"])
        _add_email_field(lines, "Language", info.get("language"))
        _add_email_field(lines, "Category", info.get("category"))
        _add_email_field(lines, "Event", info.get("event"))
        _add_email_field(lines, "Response type", info.get("responseType"))
        _add_email_field(lines, "Audience", info.get("audience"))
        _add_email_field(lines, "Headline", info.get("headline"))
        _add_email_field(lines, "Urgency", info.get("urgency"))
        _add_email_field(lines, "Severity", info.get("severity"))
        _add_email_field(lines, "Certainty", info.get("certainty"))
        _add_email_field(lines, "Effective", info.get("effective"))
        _add_email_field(lines, "Onset", info.get("onset"))
        _add_email_field(lines, "Expires", info.get("expires"))
        _add_email_field(lines, "Sender name", info.get("senderName"))
        _add_email_field(lines, "Description", info.get("description"))
        _add_email_field(lines, "Instruction", info.get("instruction"))
        _add_email_field(lines, "Web", info.get("web"))
        _add_email_field(lines, "Contact", info.get("contact"))
        _add_email_field(
            lines, "Event codes",
            _format_code_items(info.get("eventCodes", []))
        )
        _add_email_field(
            lines, "Parameters",
            _format_code_items(info.get("parameters", []))
        )

        areas = info.get("areas", [])
        for area_index, area in enumerate(areas, 1):
            area_label = "Area" if len(areas) == 1 else f"Area {area_index}"
            _add_email_field(lines, area_label, area.get("areaDesc"))
            _add_email_field(
                lines, "Geocodes",
                _format_code_items(area.get("geocodes", []))
            )
            _add_email_field(
                lines, "Polygons", "; ".join(area.get("polygons", []) or [])
            )
            _add_email_field(
                lines, "Circles", "; ".join(area.get("circles", []) or [])
            )

        for resource_index, resource in enumerate(info.get("resources", []), 1):
            lines.extend(["", f"RESOURCE {resource_index}"])
            _add_email_field(lines, "Description", resource.get("resourceDesc"))
            _add_email_field(lines, "MIME type", resource.get("mimeType"))
            _add_email_field(lines, "Size (bytes)", resource.get("size"))
            _add_email_field(lines, "URI", resource.get("uri"))
            _add_email_field(lines, "Digest", resource.get("digest"))

    lines.extend(["", "MONITOR DIAGNOSTICS", "-------------------"])
    _add_email_field(lines, "GitHub Actions run", f"#{GITHUB_RUN_NUMBER}")
    _add_email_field(lines, "Run attempt", GITHUB_RUN_ATTEMPT)
    return "\n".join(lines)


def build_email(alert):
    code = alert["same_event_code"] or "Unknown"

    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "State unknown"

    sources = alert.get("sources", [])
    source_order = ["FEMA EAS", "FEMA WEA", "GlobalEAS"]
    ordered_sources = [
        source for source in source_order
        if source in sources
    ]
    source_label = " + ".join(ordered_sources) or "Unknown source"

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

    alerts = fetch_all_alerts()

    recent = []

    included_rwt = 0
    ignored_rwt_county = 0
    ignored_other_geography = 0
    ignored_old = 0

    global_eas_count = 0
    fema_eas_count = 0
    fema_wea_count = 0
    combined_source_count = 0

    for alert in alerts:
        sources = alert.get("sources", [])

        if "GlobalEAS" in sources:
            global_eas_count += 1

        if "FEMA EAS" in sources:
            fema_eas_count += 1

        if "FEMA WEA" in sources:
            fema_wea_count += 1

        if len(sources) > 1:
            combined_source_count += 1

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
                "Emailed %s (sources=%s; SAME=%s; states=%s).",
                alert["id"],
                ",".join(alert.get("sources", [])),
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
        "Cycle complete: %d unique CAP alerts; "
        "%d recent qualifying alerts; "
        "%d emailed; "
        "%d GlobalEAS records; "
        "%d FEMA EAS records; "
        "%d FEMA WEA records; "
        "%d found in multiple feeds; "
        "%d statewide RWTs included; "
        "%d county/local RWTs ignored; "
        "%d other-state/unknown-geography ignored; "
        "%d old/missing-time ignored.",
        len(alerts),
        len(recent),
        sent_count,
        global_eas_count,
        fema_eas_count,
        fema_wea_count,
        combined_source_count,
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

    if FEMA_EAS_LOOKBACK_MINUTES < 1:
        raise SystemExit(
            "FEMA_EAS_LOOKBACK_MINUTES must be at least 1."
        )

    if FEMA_WEA_LOOKBACK_MINUTES < 1:
        raise SystemExit(
            "FEMA_WEA_LOOKBACK_MINUTES must be at least 1."
        )

    init_db()

    once = os.getenv(
        "RUN_ONCE",
        "false"
    ).lower() in ("1", "true", "yes")

    log.info(
        "Starting GlobalEAS + FEMA EAS + FEMA WEA monitor "
        "(all 50 U.S. states; statewide RWTs included; "
        "county/local RWTs excluded). "
        "GlobalEAS=%s; FEMA_EAS=%s; FEMA_EAS_LOOKBACK_MINUTES=%d; "
        "FEMA_WEA=%s; FEMA_WEA_LOOKBACK_MINUTES=%d; "
        "lookback=%.2f hours; interval=%d sec; mode=%s; "
        "GitHub Run=#%s; Attempt=%s",
        GLOBALEAS_FEED_URL,
        "enabled" if FEMA_EAS_ENABLED else "disabled",
        FEMA_EAS_LOOKBACK_MINUTES,
        "enabled" if FEMA_WEA_ENABLED else "disabled",
        FEMA_WEA_LOOKBACK_MINUTES,
        LOOKBACK_HOURS,
        CHECK_EVERY_SECONDS,
        "one-shot" if once else "continuous",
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