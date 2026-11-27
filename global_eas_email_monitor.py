#!/usr/bin/env python3
"""GlobalEAS + FEMA IPAWS + NWS non-weather text-product email monitor.

Monitors GlobalEAS CAR, FEMA IPAWS EAS, FEMA PublicWEA, and selected NWS
Non-Weather Emergency Message (NWEM) text products. Qualifying geography is
limited to MN, WI, IA, IL, ND, SD, and MI.

CAP deduplication uses the CAP identifier. NWS text products use a separate
NWS-prefixed identifier in the existing delivery ledger. Primary delivery and
Minnesota-only secondary delivery are tracked independently.

Important: NWS text products are not proof that a particular NOAA Weather
Radio transmitter broadcast a message. The NWS does not disseminate every
NWEM through every text-product channel.
"""

import os
import re
import time
import hashlib
import sqlite3
import smtplib
import logging
import json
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

GLOBALEAS_FEED_URL = os.getenv(
    "GLOBALEAS_FEED_URL",
    "https://alerts.globaleas.org/IPAWSOPEN_EAS_SERVICE/rest/feed",
)

FEMA_EAS_ENABLED = os.getenv("FEMA_EAS_ENABLED", "true").lower() in ("1", "true", "yes")
FEMA_EAS_BASE_URL = os.getenv(
    "FEMA_EAS_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/eas/recent/",
)
FEMA_EAS_LOOKBACK_MINUTES = int(os.getenv("FEMA_EAS_LOOKBACK_MINUTES", "25"))

FEMA_WEA_ENABLED = os.getenv("FEMA_WEA_ENABLED", "true").lower() in ("1", "true", "yes")
FEMA_WEA_BASE_URL = os.getenv(
    "FEMA_WEA_BASE_URL",
    "https://apps.fema.gov/IPAWSOPEN_EAS_SERVICE/rest/PublicWEA/recent/",
)
FEMA_WEA_LOOKBACK_MINUTES = int(os.getenv("FEMA_WEA_LOOKBACK_MINUTES", "25"))

# NWS public API text products. These are NWEM product types, not forecasts.
NWS_ENABLED = os.getenv("NWS_ENABLED", "true").lower() in ("1", "true", "yes")
NWS_API_BASE = os.getenv("NWS_API_BASE", "https://api.weather.gov")
NWS_PRODUCT_LOOKBACK_MINUTES = int(os.getenv("NWS_PRODUCT_LOOKBACK_MINUTES", "180"))
NWS_PRODUCT_LIMIT = int(os.getenv("NWS_PRODUCT_LIMIT", "20"))
# Routine/demo tests are intentionally excluded; CAP RWT handling remains unchanged.
NWS_PRODUCT_TYPES = tuple(
    x.strip().upper()
    for x in os.getenv(
        "NWS_PRODUCT_TYPES",
        "ADR,AVA,AVW,BLU,CAE,CDW,CEM,EQW,EVI,FRW,HMW,LAE,LEW,NUW,RHW,SPW,TOE,VOW",
    ).split(",") if x.strip()
)

CHECK_EVERY_SECONDS = int(os.getenv("CHECK_EVERY_SECONDS", "120"))
LOOKBACK_HOURS = float(os.getenv("LOOKBACK_HOURS", "2"))
DATABASE_FILE = os.getenv("DATABASE_FILE", "global_eas_alerts.sqlite3")
REQUEST_TIMEOUT = int(os.getenv("REQUEST_TIMEOUT", "30"))
USER_AGENT = os.getenv(
    "USER_AGENT",
    "GlobalEAS-FEMA-NWS-NonWeather-CAP-Email-Monitor/5.0 (contact: configure USER_AGENT)",
)

SMTP_HOST = os.getenv("SMTP_HOST", "smtp.gmail.com")
SMTP_PORT = int(os.getenv("SMTP_PORT") or "587")
SMTP_USERNAME = os.getenv("SMTP_USERNAME", "")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", SMTP_USERNAME)
EMAIL_TO = os.getenv("EMAIL_TO", "").strip()
MN_ALERT_EMAIL_TO = os.getenv("MN_ALERT_EMAIL_TO", "").strip()

GITHUB_RUN_NUMBER = os.getenv("GITHUB_RUN_NUMBER", "Unavailable")
GITHUB_RUN_ATTEMPT = os.getenv("GITHUB_RUN_ATTEMPT", "Unavailable")
LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()

US_STATE_FIPS = {
    "01": "Alabama", "02": "Alaska", "04": "Arizona", "05": "Arkansas",
    "06": "California", "08": "Colorado", "09": "Connecticut", "10": "Delaware",
    "12": "Florida", "13": "Georgia", "15": "Hawaii", "16": "Idaho",
    "17": "Illinois", "18": "Indiana", "19": "Iowa", "20": "Kansas",
    "21": "Kentucky", "22": "Louisiana", "23": "Maine", "24": "Maryland",
    "25": "Massachusetts", "26": "Michigan", "27": "Minnesota", "28": "Mississippi",
    "29": "Missouri", "30": "Montana", "31": "Nebraska", "32": "Nevada",
    "33": "New Hampshire", "34": "New Jersey", "35": "New Mexico", "36": "New York",
    "37": "North Carolina", "38": "North Dakota", "39": "Ohio", "40": "Oklahoma",
    "41": "Oregon", "42": "Pennsylvania", "44": "Rhode Island", "45": "South Carolina",
    "46": "South Dakota", "47": "Tennessee", "48": "Texas", "49": "Utah",
    "50": "Vermont", "51": "Virginia", "53": "Washington", "54": "West Virginia",
    "55": "Wisconsin", "56": "Wyoming",
}

# State abbreviation/FIPS allowlist. All other states are ignored.
ALLOWED_STATES = {
    "MN": "Minnesota", "WI": "Wisconsin", "IA": "Iowa", "IL": "Illinois",
    "ND": "North Dakota", "SD": "South Dakota", "MI": "Michigan",
}
ALLOWED_FIPS = {"17", "19", "26", "27", "38", "46", "55"}
FIPS_TO_ABBR = {
    "17": "IL", "19": "IA", "26": "MI", "27": "MN",
    "38": "ND", "46": "SD", "55": "WI",
}

logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s %(levelname)s: %(message)s",
)
log = logging.getLogger("global-eas-monitor")


# ------------------------------------------------------------
# XML / TIME / HTTP HELPERS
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
    return [" ".join("".join(x.itertext()).split()) for x in children(element, name)]


def parse_dt(value):
    if not value:
        return None
    try:
        dt = datetime.fromisoformat(str(value).strip().replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except (ValueError, TypeError):
        return None


def format_local_time(value):
    dt = value if isinstance(value, datetime) else parse_dt(value)
    if not dt:
        return "time unavailable"
    return dt.astimezone(ZoneInfo("America/Chicago")).strftime("%b %d, %Y %I:%M:%S %p CT")


def http_get(url, accept="application/atom+xml, application/xml, text/xml, */*"):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": accept})
    with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as response:
        return response.read()


def http_get_json(url):
    raw = http_get(url, "application/ld+json, application/geo+json, application/json")
    return json.loads(raw.decode("utf-8"))


# ------------------------------------------------------------
# SQLITE TRACKING
# ------------------------------------------------------------

def init_db():
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute("""CREATE TABLE IF NOT EXISTS sent_alerts (
            alert_id TEXT PRIMARY KEY, sent_time TEXT, alert_url TEXT, emailed_at TEXT NOT NULL
        )""")
        db.execute("""CREATE TABLE IF NOT EXISTS sent_deliveries (
            alert_id TEXT NOT NULL, recipient_key TEXT NOT NULL, emailed_at TEXT NOT NULL,
            PRIMARY KEY (alert_id, recipient_key)
        )""")
        db.commit()


def was_emailed(alert_id):
    with sqlite3.connect(DATABASE_FILE) as db:
        return db.execute("SELECT 1 FROM sent_alerts WHERE alert_id=?", (alert_id,)).fetchone() is not None


def record_emailed(alert):
    with sqlite3.connect(DATABASE_FILE) as db:
        db.execute(
            "INSERT OR IGNORE INTO sent_alerts VALUES (?, ?, ?, ?)",
            (alert["id"], alert.get("sent", ""), alert.get("url", ""), datetime.now(timezone.utc).isoformat()),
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
                links.append((link.attrib.get("rel", ""), link.attrib.get("type", ""), urljoin(feed_url, href)))
        ordered = sorted(links, key=lambda x: (
            0 if ("cap+xml" in x[1].lower() or "xml" in x[1].lower())
            else 1 if x[0].lower() in ("related", "alternate", "enclosure")
            else 2 if x[0].lower() != "self" else 3
        ))
        link_url = next((u for rel, typ, u in ordered if rel.lower() != "self"), "")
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
        root = next((x for x in root.iter() if local_name(x.tag) == "alert"), root)
    sent = first_text(root, "sent")
    sent_dt = parse_dt(sent)
    identifier = first_text(root, "identifier") or entry_id or hashlib.sha256(xml_bytes).hexdigest()
    event_codes = []
    for node in children(root, "code"):
        value = " ".join("".join(node.itertext()).split())
        if value:
            event_codes.append((node.attrib.get("valueName", ""), value))

    info_rows, geocodes = [], []
    for info in children(root, "info"):
        row = {
            "language": first_text(info, "language"), "category": all_text(info, "category"),
            "event": first_text(info, "event"), "responseType": all_text(info, "responseType"),
            "audience": first_text(info, "audience"), "urgency": first_text(info, "urgency"),
            "severity": first_text(info, "severity"), "certainty": first_text(info, "certainty"),
            "effective": first_text(info, "effective"), "onset": first_text(info, "onset"),
            "expires": first_text(info, "expires"), "senderName": first_text(info, "senderName"),
            "headline": first_text(info, "headline"), "description": first_text(info, "description"),
            "instruction": first_text(info, "instruction"), "web": first_text(info, "web"),
            "contact": first_text(info, "contact"), "eventCodes": [], "parameters": [],
            "areas": [], "resources": [],
        }
        for code in children(info, "eventCode"):
            row["eventCodes"].append({"valueName": first_text(code, "valueName"), "value": first_text(code, "value")})
        for param in children(info, "parameter"):
            row["parameters"].append({"valueName": first_text(param, "valueName"), "value": first_text(param, "value")})
        for area in children(info, "area"):
            area_row = {"areaDesc": first_text(area, "areaDesc"), "polygons": all_text(area, "polygon"), "circles": all_text(area, "circle"), "geocodes": []}
            for geo in children(area, "geocode"):
                item = {"valueName": first_text(geo, "valueName"), "value": first_text(geo, "value")}
                area_row["geocodes"].append(item)
                geocodes.append(item)
            row["areas"].append(area_row)
        for resource in children(info, "resource"):
            resource_row = {"resourceDesc": first_text(resource, "resourceDesc"), "mimeType": first_text(resource, "mimeType"),
                            "size": first_text(resource, "size"), "uri": first_text(resource, "uri"), "digest": first_text(resource, "digest")}
            if any(resource_row.values()):
                row["resources"].append(resource_row)
        info_rows.append(row)

    same_codes = [item.get("value", "").upper() for info in info_rows for item in info["eventCodes"] if "same" in item.get("valueName", "").lower()]
    event_code = next((v for v in same_codes if v), "")
    if not event_code:
        known = {"EAN", "EAT", "NIC", "NPT", "RMT", "RWT", "CEM", "LAE", "TOR", "SVR", "FFW", "ADR", "AVA", "AVW", "BLU", "CAE", "CDW", "DMO", "EQW", "EVI", "FRW", "HMW", "LEW", "NUW", "RHW", "SPW", "TOE", "VOW"}
        event_code = next((item.get("value", "").upper() for info in info_rows for item in info["eventCodes"] if item.get("value", "").upper() in known), "")
    return {
        "id": identifier, "url": source_url, "sender": first_text(root, "sender"), "sent": sent,
        "sent_dt": sent_dt, "status": first_text(root, "status"), "msgType": first_text(root, "msgType"),
        "scope": first_text(root, "scope"), "source": first_text(root, "source"),
        "restriction": first_text(root, "restriction"), "addresses": first_text(root, "addresses"),
        "note": first_text(root, "note"), "references": first_text(root, "references"),
        "incidents": first_text(root, "incidents"), "event_codes": event_codes,
        "same_event_code": event_code, "info": info_rows, "geocodes": geocodes,
        "sources": [], "kind": "CAP",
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
    if alert.get("state_codes") is not None:
        found = set(alert["state_codes"]) & set(ALLOWED_STATES)
        return [ALLOWED_STATES[abbr] for abbr in ALLOWED_STATES if abbr in found]
    found = set()
    for item in alert.get("geocodes", []):
        state_fips, _county_fips = geocode_state_and_county(item)
        abbr = FIPS_TO_ABBR.get(state_fips)
        if abbr:
            found.add(abbr)
    return [ALLOWED_STATES[abbr] for abbr in ALLOWED_STATES if abbr in found]


def is_allowed_state_alert(alert):
    return bool(alert_state_names(alert))


def is_statewide_allowed_alert(alert):
    for item in alert.get("geocodes", []):
        state_fips, county_fips = geocode_state_and_county(item)
        if state_fips in ALLOWED_FIPS and (county_fips is None or county_fips == "000"):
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


def should_include_alert(alert):
    if not is_allowed_state_alert(alert):
        return False
    if is_rwt_alert(alert):
        return is_statewide_allowed_alert(alert)
    return True


def alert_area_descriptions(alert):
    descriptions = []
    for info in alert.get("info", []):
        for area in info.get("areas", []):
            desc = " ".join((area.get("areaDesc") or "").split())
            if not desc or "location codes:" in desc.lower() or re.fullmatch(r"[0-9,\s]+", desc):
                desc = " ".join((info.get("description") or "").split())
            if desc and desc not in descriptions:
                descriptions.append(desc)
    if not descriptions and alert.get("kind") == "NWS":
        text = alert.get("nws_product_text", "")
        # Keep a short readable area hint from the product's UGC/header lines.
        for line in text.splitlines():
            if re.search(r"\b(?:MN|WI|IA|IL|ND|SD|MI)[CZ]\d{3}\b", line):
                descriptions.append(line.strip())
                break
    return descriptions


def alert_log_location(alert):
    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "state unknown"
    areas = alert_area_descriptions(alert)
    area_text = " | ".join(areas) if areas else "county/area unavailable"
    if len(area_text) > 260:
        area_text = area_text[:257] + "..."
    return f"{state_text}; area={area_text}"


def is_minnesota_alert(alert):
    return "Minnesota" in alert_state_names(alert)


# ------------------------------------------------------------
# GLOBAL EAS / FEMA FEED RETRIEVAL
# ------------------------------------------------------------

def fetch_global_eas_alerts():
    raw_feed = http_get(GLOBALEAS_FEED_URL)
    root = ET.fromstring(raw_feed)
    entries = feed_entries(root, GLOBALEAS_FEED_URL)
    log.info("GlobalEAS Atom feed returned %d entries.", len(entries))
    alerts = []
    for entry in entries:
        if not entry["url"]:
            log.warning("GlobalEAS entry has no linked CAP document: %s", entry["id"])
            continue
        try:
            alert = parse_cap(http_get(entry["url"]), entry["url"], entry["id"])
            alert["sources"] = ["GlobalEAS"]
            alerts.append(alert)
        except Exception:
            log.exception("Could not retrieve/parse GlobalEAS CAP entry %s", entry["url"])
    return alerts


def fetch_fema_cap_feed(feed_name, base_url, lookback_minutes):
    since = datetime.now(timezone.utc) - timedelta(minutes=lookback_minutes)
    timestamp = since.strftime("%Y-%m-%dT%H:%M:%SZ")
    feed_url = base_url.rstrip("/") + "/" + timestamp
    log.info("Requesting FEMA %s alerts since %s.", feed_name, timestamp)
    root = ET.fromstring(http_get(feed_url))
    alert_nodes = [root] if local_name(root.tag) == "alert" else [n for n in root.iter() if local_name(n.tag) == "alert"]
    alerts = []
    for node in alert_nodes:
        try:
            alert = parse_cap(ET.tostring(node, encoding="utf-8", xml_declaration=True), feed_url)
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
    return fetch_fema_cap_feed("EAS", FEMA_EAS_BASE_URL, FEMA_EAS_LOOKBACK_MINUTES)


def fetch_fema_wea_alerts():
    if not FEMA_WEA_ENABLED:
        log.info("FEMA WEA feed is disabled.")
        return []
    return fetch_fema_cap_feed("WEA", FEMA_WEA_BASE_URL, FEMA_WEA_LOOKBACK_MINUTES)


# ------------------------------------------------------------
# NWS NON-WEATHER TEXT PRODUCTS
# ------------------------------------------------------------

NWS_UGC_STATE_RE = re.compile(r"\b(MN|WI|IA|IL|ND|SD|MI)[CZ]\d{3}\b")


def fetch_nws_nonweather_products():
    """Fetch recent NWS NWEM text products through the public api.weather.gov API.

    Product-type listing calls return product IDs and issuance times. Full text is
    fetched only for recent products not already in the local sent ledger.
    """
    if not NWS_ENABLED:
        log.info("NWS non-weather text-product monitoring is disabled.")
        return []

    cutoff = datetime.now(timezone.utc) - timedelta(minutes=NWS_PRODUCT_LOOKBACK_MINUTES)
    output = []
    listing_count = 0
    detail_count = 0
    for product_type in NWS_PRODUCT_TYPES:
        list_url = f"{NWS_API_BASE.rstrip('/')}/products/types/{product_type}?limit={NWS_PRODUCT_LIMIT}"
        try:
            payload = http_get_json(list_url)
            products = payload.get("@graph", [])
            listing_count += len(products)
        except Exception:
            log.exception("NWS product listing failed for type %s.", product_type)
            continue

        for product in products:
            product_id = str(product.get("id") or "").strip()
            issued = parse_dt(product.get("issuanceTime"))
            if not product_id:
                continue
            if issued and issued < cutoff:
                continue
            tracking_id = "NWS:" + product_id
            if was_emailed(tracking_id):
                continue

            detail_url = f"{NWS_API_BASE.rstrip('/')}/products/{product_id}"
            try:
                detail = http_get_json(detail_url)
                product_text = str(detail.get("productText") or "").strip()
                if not product_text:
                    log.warning("NWS product %s had no productText.", product_id)
                    continue
                # NWS product text normally carries UGC county/zone codes. We
                # require one of the seven requested states; office location
                # alone is not treated as proof of the affected geography.
                state_codes = list(dict.fromkeys(NWS_UGC_STATE_RE.findall(product_text)))
                state_codes = [code for code in state_codes if code in ALLOWED_STATES]
                if not state_codes:
                    log.info(
                        "NWS PRODUCT FOUND | type=%s | issued=%s | id=%s | decision=IGNORED - no allowed-state UGC code",
                        product_type, format_local_time(issued), product_id,
                    )
                    continue

                actual_type = str(detail.get("productCode") or product_type).upper()
                office = str(detail.get("issuingOffice") or product.get("issuingOffice") or "NWS").strip()
                title = f"NWS {actual_type} Non-Weather Emergency Message"
                alert = {
                    "id": tracking_id,
                    "url": detail.get("@id") or detail_url,
                    "sender": office,
                    "sent": issued.isoformat() if issued else str(product.get("issuanceTime") or ""),
                    "sent_dt": issued,
                    "status": "",
                    "msgType": "NWS text product",
                    "scope": "",
                    "source": office,
                    "restriction": "",
                    "addresses": "",
                    "note": "",
                    "references": "",
                    "incidents": "",
                    "event_codes": [],
                    "same_event_code": actual_type,
                    "info": [{
                        "language": "en-US", "category": ["Other"], "event": title,
                        "responseType": [], "audience": "", "urgency": "", "severity": "",
                        "certainty": "", "effective": "", "onset": "", "expires": "",
                        "senderName": office, "headline": title,
                        "description": product_text, "instruction": "", "web": "", "contact": "",
                        "eventCodes": [], "parameters": [], "areas": [], "resources": [],
                    }],
                    "geocodes": [], "sources": ["NWS Text Product"], "kind": "NWS",
                    "state_codes": state_codes, "nws_product_text": product_text,
                    "nws_product_type": actual_type,
                }
                output.append(alert)
                detail_count += 1
            except Exception:
                log.exception("Could not retrieve/parse NWS product %s (%s).", product_id, product_type)

    log.info(
        "NWS non-weather check complete: %d product-list entries examined; %d new in-window product details retrieved; %d product types checked.",
        listing_count, detail_count, len(NWS_PRODUCT_TYPES),
    )
    return output


# ------------------------------------------------------------
# COMBINE / DEDUPLICATE CAP ALERTS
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
        raise RuntimeError("All enabled CAP alert sources failed. No feeds could be retrieved.")

    combined = {}
    def is_fema_record(alert):
        return any(source.startswith("FEMA ") for source in alert.get("sources", []))

    for alert in collected:
        alert_id = alert["id"]
        if alert_id not in combined:
            combined[alert_id] = alert
            continue
        existing = combined[alert_id]
        all_sources = list(existing.get("sources", []))
        for source in alert.get("sources", []):
            if source not in all_sources:
                all_sources.append(source)
        if is_fema_record(alert) and not is_fema_record(existing):
            preferred = dict(alert)
            preferred["sources"] = all_sources
            combined[alert_id] = preferred
        else:
            existing["sources"] = all_sources
            if not existing.get("url") and alert.get("url"):
                existing["url"] = alert["url"]

    cap_alerts = list(combined.values())
    nws_alerts = []
    try:
        nws_alerts = fetch_nws_nonweather_products()
    except Exception:
        # NWS is an additional source. A temporary NWS outage must not prevent
        # otherwise healthy FEMA/GlobalEAS processing.
        log.exception("NWS non-weather product check failed.")

    log.info(
        "Combined results: %d CAP records retrieved; %d unique CAP identifiers; %d source failures; %d NWS text products retrieved.",
        len(collected), len(cap_alerts), source_failures, len(nws_alerts),
    )
    return cap_alerts + nws_alerts


# ------------------------------------------------------------
# EMAIL FORMATTING / DELIVERY
# ------------------------------------------------------------

def _add_email_field(lines, label, value):
    if value is None:
        return
    if isinstance(value, (list, tuple, set)):
        value = ", ".join(str(item).strip() for item in value if item is not None and str(item).strip())
    value = str(value).strip()
    if value:
        lines.append(f"{label}: {value}")


def _format_code_items(items):
    rendered = []
    for item in items or []:
        if isinstance(item, dict):
            name, value = str(item.get("valueName", "")).strip(), str(item.get("value", "")).strip()
        else:
            try:
                name, value = item
                name, value = str(name).strip(), str(value).strip()
            except (TypeError, ValueError):
                continue
        if name or value:
            rendered.append(f"{name}: {value}" if name else value)
    return "; ".join(rendered)


def alert_lines(alert):
    is_nws = alert.get("kind") == "NWS"
    source_text = ", ".join(alert.get("sources", [])) or "Unknown"
    lines = ["NWS NON-WEATHER EMERGENCY MESSAGE" if is_nws else "IPAWS ALERT",
             "=================================" if is_nws else "===========", ""]
    _add_email_field(lines, "Monitoring source(s)", source_text)
    lines.extend(["", "ALERT DETAILS", "-------------"])
    for label, key in (
        ("CAP/NWS identifier", "id"), ("Sender", "sender"), ("Sent (UTC)", "sent"),
        ("Status", "status"), ("Message type", "msgType"), ("Scope", "scope"),
        ("Source", "source"), ("Restriction", "restriction"), ("Addresses", "addresses"),
        ("Note", "note"), ("References", "references"), ("Incidents", "incidents"),
        ("SAME/NWS product code", "same_event_code"),
    ):
        _add_email_field(lines, label, alert.get(key))
    _add_email_field(lines, "Other CAP codes", _format_code_items(alert.get("event_codes", [])))
    _add_email_field(lines, "Document", alert.get("url"))
    if is_nws:
        _add_email_field(lines, "Affected states (from NWS UGC codes)", alert_state_names(alert))
        _add_email_field(lines, "NWS product type", alert.get("nws_product_type"))

    for i, info in enumerate(alert.get("info", []), 1):
        lines.extend(["", f"ALERT INFORMATION {i}", "--------------------"])
        for label, key in (
            ("Language", "language"), ("Category", "category"), ("Event", "event"),
            ("Response type", "responseType"), ("Audience", "audience"), ("Headline", "headline"),
            ("Urgency", "urgency"), ("Severity", "severity"), ("Certainty", "certainty"),
            ("Effective", "effective"), ("Onset", "onset"), ("Expires", "expires"),
            ("Sender name", "senderName"), ("Description", "description"),
            ("Instruction", "instruction"), ("Web", "web"), ("Contact", "contact"),
        ):
            _add_email_field(lines, label, info.get(key))
        _add_email_field(lines, "Event codes", _format_code_items(info.get("eventCodes", [])))
        _add_email_field(lines, "Parameters", _format_code_items(info.get("parameters", [])))
        areas = info.get("areas", [])
        for area_index, area in enumerate(areas, 1):
            area_label = "Area" if len(areas) == 1 else f"Area {area_index}"
            _add_email_field(lines, area_label, area.get("areaDesc"))
            _add_email_field(lines, "Geocodes", _format_code_items(area.get("geocodes", [])))
            _add_email_field(lines, "Polygons", "; ".join(area.get("polygons", []) or []))
            _add_email_field(lines, "Circles", "; ".join(area.get("circles", []) or []))
        for resource_index, resource in enumerate(info.get("resources", []), 1):
            lines.extend(["", f"RESOURCE {resource_index}"])
            for label, key in (("Description", "resourceDesc"), ("MIME type", "mimeType"),
                               ("Size (bytes)", "size"), ("URI", "uri"), ("Digest", "digest")):
                _add_email_field(lines, label, resource.get(key))

    lines.extend(["", "MONITOR DIAGNOSTICS", "-------------------"])
    _add_email_field(lines, "GitHub Actions run", f"#{GITHUB_RUN_NUMBER}")
    _add_email_field(lines, "Run attempt", GITHUB_RUN_ATTEMPT)
    return "\n".join(lines)


def build_email(alert, recipient):
    code = alert.get("same_event_code") or "Unknown"
    states = alert_state_names(alert)
    state_text = "/".join(states) if states else "State unknown"
    issued_text = alert["sent_dt"].astimezone(ZoneInfo("America/Chicago")).strftime("%b %d, %Y %I:%M %p CT") if alert.get("sent_dt") else "time unavailable"
    prefix = "NWS Monitor" if alert.get("kind") == "NWS" else "IPAWS Monitor"
    msg = EmailMessage()
    msg["Subject"] = f"{prefix} - {code} - {state_text} - {issued_text}"
    msg["From"] = formataddr(("IPAWS Monitor Project", EMAIL_FROM))
    msg["To"] = recipient
    msg["Date"] = formatdate(localtime=True)
    msg.set_content(alert_lines(alert))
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
    log.info("ALERT FOUND | type=%s | %s | issued=%s | source=%s | ID=%s | decision=%s",
             event, location, issued, sources, alert.get("id", "unknown"), decision)


# ------------------------------------------------------------
# MONITORING CYCLE
# ------------------------------------------------------------

def check_once():
    cutoff = datetime.now(timezone.utc) - timedelta(hours=LOOKBACK_HOURS)
    alerts = fetch_all_alerts()
    recent = []
    included_rwt = ignored_rwt_county = ignored_other_geography = ignored_old = 0
    already_primary = emailed_primary = emailed_mn = mn_pending = 0
    nws_count = sum(1 for a in alerts if a.get("kind") == "NWS")
    cap_alerts = [a for a in alerts if a.get("kind") != "NWS"]
    global_eas_count = sum(1 for a in cap_alerts if "GlobalEAS" in a.get("sources", []))
    fema_eas_count = sum(1 for a in cap_alerts if "FEMA EAS" in a.get("sources", []))
    fema_wea_count = sum(1 for a in cap_alerts if "FEMA WEA" in a.get("sources", []))
    combined_source_count = sum(1 for a in cap_alerts if len(a.get("sources", [])) > 1)

    for alert in alerts:
        if not is_allowed_state_alert(alert):
            ignored_other_geography += 1
            decision = "IGNORED - outside seven-state region or no recognized regional geocode"
            if alert.get("kind") == "NWS":
                decision = "IGNORED - NWS product has no allowed-state UGC code"
            log_alert_discovery(alert, decision)
            continue
        if is_rwt_alert(alert):
            if not is_statewide_allowed_alert(alert):
                ignored_rwt_county += 1
                log_alert_discovery(alert, "IGNORED - county/local RWT (not statewide)")
                continue
            included_rwt += 1
        if not alert.get("sent_dt") or alert["sent_dt"] < cutoff:
            ignored_old += 1
            log_alert_discovery(alert, "IGNORED - older than LOOKBACK_HOURS or missing issue time")
            continue
        recent.append(alert)

    recent.sort(key=lambda a: a.get("sent_dt") or datetime.min.replace(tzinfo=timezone.utc))
    for alert in recent:
        alert_id = alert["id"]
        is_mn = is_minnesota_alert(alert)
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
                log.exception("Primary email failed for alert %s; it will retry.", alert_id)
                primary_decision = "PRIMARY EMAIL FAILED - will retry"

        mn_decision = "not Minnesota"
        if is_mn and MN_ALERT_EMAIL_TO:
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
                    log.exception("Minnesota email failed for alert %s; it will retry.", alert_id)
                    mn_decision = "MN EMAIL FAILED - will retry"
        elif is_mn:
            mn_decision = "Minnesota alert; MN_ALERT_EMAIL_TO not configured"

        overall = primary_decision + ("; " + mn_decision if is_mn else "")
        log_alert_discovery(alert, overall)

    log.info(
        "Cycle complete: %d unique CAP/NWS records; %d recent qualifying alerts; "
        "%d primary emails sent; %d Minnesota copies sent; %d NWS text products; "
        "%d GlobalEAS records; %d FEMA EAS records; %d FEMA WEA records; "
        "%d CAP records found in multiple feeds; %d statewide RWTs included; "
        "%d county/local RWTs ignored; %d outside-region/no-geography ignored; "
        "%d old/missing-time ignored; %d already sent to primary; %d MN copies pending/attempted.",
        len(alerts), len(recent), emailed_primary, emailed_mn, nws_count,
        global_eas_count, fema_eas_count, fema_wea_count, combined_source_count,
        included_rwt, ignored_rwt_county, ignored_other_geography, ignored_old,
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
    if FEMA_EAS_LOOKBACK_MINUTES < 1 or FEMA_WEA_LOOKBACK_MINUTES < 1:
        raise SystemExit("FEMA lookback values must be at least 1 minute.")
    if NWS_PRODUCT_LOOKBACK_MINUTES < 1 or NWS_PRODUCT_LIMIT < 1:
        raise SystemExit("NWS_PRODUCT_LOOKBACK_MINUTES and NWS_PRODUCT_LIMIT must be at least 1.")

    init_db()
    once = os.getenv("RUN_ONCE", "false").lower() in ("1", "true", "yes")
    log.info(
        "Starting GlobalEAS + FEMA EAS + FEMA WEA + NWS non-weather monitor. "
        "Allowed states=MN/WI/IA/IL/ND/SD/MI; statewide RWTs included; county/local RWTs excluded. "
        "GlobalEAS=%s; FEMA_EAS=%s (%d min); FEMA_WEA=%s (%d min); NWS=%s (%d min; types=%s); "
        "lookback=%.2f hours; interval=%d sec; mode=%s; MN recipient=%s; GitHub Run=#%s; Attempt=%s",
        GLOBALEAS_FEED_URL, "enabled" if FEMA_EAS_ENABLED else "disabled", FEMA_EAS_LOOKBACK_MINUTES,
        "enabled" if FEMA_WEA_ENABLED else "disabled", FEMA_WEA_LOOKBACK_MINUTES,
        "enabled" if NWS_ENABLED else "disabled", NWS_PRODUCT_LOOKBACK_MINUTES,
        ",".join(NWS_PRODUCT_TYPES), LOOKBACK_HOURS, CHECK_EVERY_SECONDS,
        "one-shot" if once else "continuous", "configured" if MN_ALERT_EMAIL_TO else "not configured",
        GITHUB_RUN_NUMBER, GITHUB_RUN_ATTEMPT,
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
