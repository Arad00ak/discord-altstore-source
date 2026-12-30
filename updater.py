#!/usr/bin/env python3
"""Fetch a Discord IPA from Eevee and update an AltSource feed."""

from __future__ import annotations

import argparse
import asyncio
import getpass
import hashlib
import json
import os
import plistlib
import re
import shutil
import stat
import struct
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
from typing import Any


APP_STORE_ID = "985746746"
BOT_USERNAME = "eeveedecrypterbot"
BUNDLE_ID = "com.hammerandchisel.discord"
DEFAULT_REPOSITORY = "Arad00ak/discord-altstore-source"
MAX_IPA_SIZE = 2 * 1024**3
MAX_PLIST_SIZE = 4 * 1024**2
MAX_ENTITLEMENTS_SCAN_SIZE = 256 * 1024**2
TELEGRAM_TIMEOUT_SECONDS = 45 * 60
APPLE_FETCH_MAX_ATTEMPTS = 3
APPLE_FETCH_RETRY_DELAY_SECONDS = 2
DOWNLOAD_MAX_ATTEMPTS = 3
POLL_INTERVAL_SECONDS = 10
POLL_MAX_BACKOFF_SECONDS = 60
POLL_MAX_CONSECUTIVE_ERRORS = 10
MAX_LOG_TEXT_LENGTH = 300
DEFAULT_RELEASE_NOTES = "Decrypted App Store build. This project adds no tweaks."
LC_CODE_SIGNATURE = 0x1D
CSMAGIC_EMBEDDED_SIGNATURE = 0xFADE0CC0
CSMAGIC_ENTITLEMENTS = 0xFADE7171
CSSLOT_ENTITLEMENTS = 5
RETRYABLE_HTTP_STATUSES = frozenset({429, 500, 502, 503, 504})
BOT_FATAL_ERROR_PATTERNS = (
    re.compile(r"unavailable in the supported regions|does not exist", re.IGNORECASE),
    re.compile(r"\b(?:daily|rate)\s+limit\b|\blimit\s+reached\b|\breached\s+your\s+limit\b", re.IGNORECASE),
    re.compile(r"\b(?:subscription|premium)\s+required\b|\brequires\s+a\s+subscription\b", re.IGNORECASE),
    re.compile(r"\b(?:account|you)\s+(?:is|are|has been|have been)\s+banned\b", re.IGNORECASE),
    re.compile(r"\b(?:failed|could not|unable|cannot)\s+(?:to\s+)?decrypt\b", re.IGNORECASE),
)


class UpdateError(RuntimeError):
    pass


def _escape_workflow_command(value: str) -> str:
    return value.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def _truncate_text(text: str, limit: int = MAX_LOG_TEXT_LENGTH) -> str:
    normalized = " ".join(text.replace("\0", "").split())
    if len(normalized) <= limit:
        return normalized
    return normalized[: limit - 3] + "..."


def _log_info(message: str) -> None:
    print(message, flush=True)


def _log_warning(message: str) -> None:
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::warning::{_escape_workflow_command(message)}", flush=True)
    print(f"warning: {message}", file=sys.stderr, flush=True)


def _log_error(message: str) -> None:
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::error::{_escape_workflow_command(message)}", flush=True)
    print(f"error: {message}", file=sys.stderr, flush=True)


def _write_step_summary(markdown: str) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return
    try:
        with Path(summary_path).open("a", encoding="utf-8") as handle:
            handle.write(markdown.rstrip() + "\n")
    except OSError as exc:
        print(f"warning: could not write step summary: {exc}", file=sys.stderr, flush=True)


@dataclass(frozen=True)
class IpaMetadata:
    version: str
    build: str
    min_os: str | None
    size: int
    sha256: str
    entitlements: tuple[str, ...]
    privacy: dict[str, str]


def _required_string(info: dict[str, Any], key: str) -> str:
    value = info.get(key)
    if not isinstance(value, str) or not value.strip():
        raise UpdateError(f"IPA Info.plist is missing {key}")
    value = value.strip()
    if any(character in value for character in "\r\n\0"):
        raise UpdateError(f"IPA {key} contains a control character")
    return value


def _safe_zip_name(name: str) -> bool:
    if not name or "\\" in name:
        return False
    path = PurePosixPath(name)
    return (
        not path.is_absolute()
        and ".." not in path.parts
        and not (path.parts and path.parts[0].endswith(":"))
    )


def _profile_entitlements(data: bytes) -> set[str]:
    start = data.find(b"<?xml")
    end = data.rfind(b"</plist>")
    if start < 0 or end < start:
        raise UpdateError("Cannot read an embedded provisioning profile")
    try:
        profile = plistlib.loads(data[start : end + len(b"</plist>")])
    except (plistlib.InvalidFileException, ValueError) as exc:
        raise UpdateError("Cannot read an embedded provisioning profile") from exc
    entitlements = profile.get("Entitlements") if isinstance(profile, dict) else None
    if not isinstance(entitlements, dict):
        raise UpdateError("Embedded provisioning profile has no entitlements")
    ignored = {
        "application-identifier",
        "com.app.developer.team-identifier",
        "com.apple.developer.team-identifier",
    }
    return {key for key in entitlements if isinstance(key, str) and key not in ignored}


def _signature_entitlements(data: bytes) -> set[str]:
    ignored = {
        "application-identifier",
        "com.app.developer.team-identifier",
        "com.apple.developer.team-identifier",
    }
    try:
        if len(data) < 4:
            return set()
        magic = struct.unpack_from(">I", data)[0]
        if magic in (0xCAFEBABE, 0xCAFEBABF, 0xBEBAFECA, 0xBFBAFECA):
            endian = ">" if magic in (0xCAFEBABE, 0xCAFEBABF) else "<"
            is_64 = magic in (0xCAFEBABF, 0xBFBAFECA)
            arch_size = 32 if is_64 else 20
            count = struct.unpack_from(f"{endian}I", data, 4)[0]
            slices = []
            for index in range(count):
                offset = 8 + index * arch_size
                if offset + arch_size > len(data):
                    return set()
                if is_64:
                    slice_offset, slice_size = struct.unpack_from(f"{endian}QQ", data, offset + 8)
                else:
                    slice_offset, slice_size = struct.unpack_from(f"{endian}II", data, offset + 8)
                if slice_offset + slice_size > len(data):
                    return set()
                slices.append((data[slice_offset : slice_offset + slice_size], None))
        else:
            thin = {
                0xCEFAEDFE: "<",
                0xCFFAEDFE: "<",
                0xFEEDFACE: ">",
                0xFEEDFACF: ">",
            }
            endian = thin.get(magic)
            if endian is None:
                return set()
            slices = [(data, endian)]

        result: set[str] = set()
        for slice_data, slice_endian in slices:
            if slice_endian is None:
                if len(slice_data) < 4:
                    continue
                slice_magic = struct.unpack_from(">I", slice_data)[0]
                slice_endian = {
                    0xCEFAEDFE: "<",
                    0xCFFAEDFE: "<",
                    0xFEEDFACE: ">",
                    0xFEEDFACF: ">",
                }.get(slice_magic)
                if slice_endian is None:
                    continue
            if len(slice_data) < 28:
                continue
            slice_magic = struct.unpack_from(f"{slice_endian}I", slice_data)[0]
            command_start = 32 if slice_magic in (0xFEEDFACF, 0xCFFAEDFE) else 28
            ncmds, sizeofcmds = struct.unpack_from(f"{slice_endian}II", slice_data, 16)
            command_end = command_start + sizeofcmds
            if command_end > len(slice_data):
                continue
            command_offset = command_start
            for _ in range(ncmds):
                if command_offset + 8 > command_end:
                    break
                command, command_size = struct.unpack_from(f"{slice_endian}II", slice_data, command_offset)
                if command_size < 8 or command_offset + command_size > command_end:
                    break
                if command == LC_CODE_SIGNATURE and command_size >= 16:
                    signature_offset, signature_size = struct.unpack_from(
                        f"{slice_endian}II", slice_data, command_offset + 8
                    )
                    signature_end = signature_offset + signature_size
                    if signature_end <= len(slice_data) and signature_size >= 12:
                        signature = slice_data[signature_offset:signature_end]
                        signature_magic, signature_length, blob_count = struct.unpack_from(">III", signature)
                        if signature_magic == CSMAGIC_EMBEDDED_SIGNATURE and 12 <= signature_length <= len(signature):
                            for blob_index in range(blob_count):
                                index_offset = 12 + blob_index * 8
                                if index_offset + 8 > signature_length:
                                    break
                                blob_type, blob_offset = struct.unpack_from(">II", signature, index_offset)
                                if blob_type != CSSLOT_ENTITLEMENTS or blob_offset + 8 > signature_length:
                                    continue
                                blob_magic, blob_length = struct.unpack_from(">II", signature, blob_offset)
                                blob_end = blob_offset + blob_length
                                if blob_magic != CSMAGIC_ENTITLEMENTS or blob_end > signature_length or blob_length < 8:
                                    continue
                                try:
                                    entitlements = plistlib.loads(signature[blob_offset + 8 : blob_end])
                                except (plistlib.InvalidFileException, ValueError):
                                    continue
                                if isinstance(entitlements, dict):
                                    result.update(
                                        key
                                        for key in entitlements
                                        if isinstance(key, str) and key not in ignored
                                    )
                command_offset += command_size
        return result
    except (struct.error, ValueError, OverflowError):
        return set()


def _bundle_executable_entries(archive: zipfile.ZipFile, entries: list[zipfile.ZipInfo]) -> list[zipfile.ZipInfo]:
    by_name = {entry.filename: entry for entry in entries}
    executable_entries: list[zipfile.ZipInfo] = []
    for entry in entries:
        parts = PurePosixPath(entry.filename).parts
        if len(parts) < 3 or parts[-1] != "Info.plist" or not parts[-2].endswith((".app", ".appex")):
            continue
        if entry.file_size > MAX_PLIST_SIZE:
            raise UpdateError("Bundle Info.plist is unexpectedly large")
        try:
            bundle_info = plistlib.loads(archive.read(entry))
        except (plistlib.InvalidFileException, ValueError) as exc:
            raise UpdateError("IPA contains an invalid bundle Info.plist") from exc
        executable = bundle_info.get("CFBundleExecutable") if isinstance(bundle_info, dict) else None
        if not isinstance(executable, str) or not executable.strip() or "/" in executable or "\\" in executable:
            continue
        root = "/".join(parts[:-1])
        executable_entry = by_name.get(f"{root}/{executable}")
        if executable_entry is not None and not executable_entry.is_dir():
            executable_entries.append(executable_entry)
    return executable_entries


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def inspect_ipa(path: Path) -> IpaMetadata:
    if not path.is_file():
        raise UpdateError(f"IPA not found: {path}")

    size = path.stat().st_size
    if size == 0:
        raise UpdateError("IPA file is empty")
    if size >= MAX_IPA_SIZE:
        raise UpdateError("IPA must be smaller than GitHub's 2 GiB release limit")

    try:
        with zipfile.ZipFile(path) as archive:
            entries = archive.infolist()
            names = [entry.filename for entry in entries]
            if not entries or len(names) != len(set(names)):
                raise UpdateError("IPA contains duplicate or missing ZIP entries")
            if any(not _safe_zip_name(entry.filename) for entry in entries):
                raise UpdateError("IPA contains an unsafe ZIP path")
            if any(stat.S_ISLNK(entry.external_attr >> 16) for entry in entries):
                raise UpdateError("IPA contains a symbolic link")

            app_bundles = {
                "/".join(PurePosixPath(entry.filename).parts[:2])
                for entry in entries
                if len(PurePosixPath(entry.filename).parts) >= 2
                and PurePosixPath(entry.filename).parts[0] == "Payload"
                and PurePosixPath(entry.filename).parts[1].endswith(".app")
            }
            if len(app_bundles) != 1:
                raise UpdateError("IPA must contain exactly one direct Payload/*.app bundle")

            plist_entries = [
                entry
                for entry in entries
                if re.fullmatch(r"Payload/[^/]+\.app/Info\.plist", entry.filename)
            ]
            if len(plist_entries) != 1:
                raise UpdateError("IPA must contain exactly one Payload/*.app/Info.plist")
            if plist_entries[0].file_size > MAX_PLIST_SIZE:
                raise UpdateError("IPA Info.plist is unexpectedly large")

            info = plistlib.loads(archive.read(plist_entries[0]))
            app_root = plist_entries[0].filename.rsplit("/", 1)[0] + "/"
            profile_entries = [
                entry
                for entry in entries
                if entry.filename.startswith(app_root) and entry.filename.endswith("embedded.mobileprovision")
            ]
            entitlements: set[str] = set()
            for entry in profile_entries:
                if entry.file_size > MAX_PLIST_SIZE:
                    raise UpdateError("Embedded provisioning profile is unexpectedly large")
                entitlements.update(_profile_entitlements(archive.read(entry)))
            for entry in _bundle_executable_entries(archive, entries):
                if entry.file_size <= MAX_ENTITLEMENTS_SCAN_SIZE:
                    entitlements.update(_signature_entitlements(archive.read(entry)))
    except (zipfile.BadZipFile, plistlib.InvalidFileException, ValueError) as exc:
        raise UpdateError("IPA is not a valid app archive") from exc

    if not isinstance(info, dict):
        raise UpdateError("IPA Info.plist is invalid")
    if _required_string(info, "CFBundleIdentifier") != BUNDLE_ID:
        raise UpdateError(f"IPA bundle identifier must be {BUNDLE_ID}")

    min_os = info.get("MinimumOSVersion")
    if min_os is not None and not isinstance(min_os, str):
        raise UpdateError("IPA MinimumOSVersion must be a string")

    privacy = {
        key: value
        for key, value in info.items()
        if isinstance(key, str)
        and re.fullmatch(r"NS.+UsageDescription.*", key)
        and isinstance(value, str)
    }
    invalid_privacy = [
        key
        for key in info
        if isinstance(key, str)
        and re.fullmatch(r"NS.+UsageDescription.*", key)
        and not isinstance(info[key], str)
    ]
    if invalid_privacy:
        raise UpdateError("IPA contains a non-string privacy usage description")

    return IpaMetadata(
        version=_required_string(info, "CFBundleShortVersionString"),
        build=_required_string(info, "CFBundleVersion"),
        min_os=min_os,
        size=size,
        sha256=_sha256(path),
        entitlements=tuple(sorted(entitlements)),
        privacy=dict(sorted(privacy.items())),
    )


def validate_app_store_url(value: str) -> str:
    parsed = urllib.parse.urlparse(value)
    host = (parsed.hostname or "").casefold()
    if parsed.scheme != "https" or host != "apps.apple.com":
        raise UpdateError("App URL must be an https://apps.apple.com URL")
    match = re.search(r"/id(\d+)(?:[/?]|$)", parsed.path + ("?" + parsed.query if parsed.query else ""))
    if not match or match.group(1) != APP_STORE_ID:
        raise UpdateError("App URL must point to Discord's App Store listing")
    return value


def fetch_apple_metadata() -> dict[str, Any]:
    request = urllib.request.Request(
        f"https://itunes.apple.com/lookup?id={APP_STORE_ID}&country=us",
        headers={"User-Agent": "discord-altstore-source/1"},
    )
    last_error: Exception | None = None
    for attempt in range(1, APPLE_FETCH_MAX_ATTEMPTS + 1):
        try:
            with urllib.request.urlopen(request, timeout=20) as response:
                payload = json.load(response)
            if not isinstance(payload, dict):
                raise ValueError("iTunes lookup response was not a JSON object")
            results = payload.get("results")
            if not isinstance(results, list) or not results:
                raise ValueError("iTunes lookup response contained no results")
            result = results[0]
            return result if isinstance(result, dict) else {}
        except urllib.error.HTTPError as exc:
            last_error = exc
            if exc.code not in RETRYABLE_HTTP_STATUSES or attempt == APPLE_FETCH_MAX_ATTEMPTS:
                break
        except (OSError, ValueError) as exc:
            last_error = exc
            if attempt == APPLE_FETCH_MAX_ATTEMPTS:
                break
        delay = APPLE_FETCH_RETRY_DELAY_SECONDS * (2 ** (attempt - 1))
        _log_warning(
            f"App Store metadata request failed (attempt {attempt}/{APPLE_FETCH_MAX_ATTEMPTS}): "
            f"{last_error}; retrying in {delay}s"
        )
        time.sleep(delay)
    _log_warning(f"could not refresh App Store metadata: {last_error}")
    return {}


def _screenshot_entries(values: Any, require_dimensions: bool = False) -> list[dict[str, Any]]:
    if not isinstance(values, (list, tuple)):
        return []
    screenshots: list[dict[str, Any]] = []
    for value in values:
        if not isinstance(value, str) or not value.startswith("https://"):
            continue
        match = re.search(r"/(\d+)x(\d+)[^/]*\.(?:png|jpe?g|webp)(?:$|\?)", value, re.IGNORECASE)
        if require_dimensions and match is None:
            continue
        screenshot: dict[str, Any] = {"imageURL": value}
        if match:
            screenshot["width"] = int(match.group(1))
            screenshot["height"] = int(match.group(2))
        screenshots.append(screenshot)
    return screenshots


def _apple_screenshots(apple: dict[str, Any]) -> dict[str, list[dict[str, Any]]]:
    screenshots: dict[str, list[dict[str, Any]]] = {}
    iphone = _screenshot_entries(apple.get("screenshotUrls"))
    ipad = _screenshot_entries(apple.get("ipadScreenshotUrls"), require_dimensions=True)
    if iphone:
        screenshots["iphone"] = iphone
    if ipad:
        screenshots["ipad"] = ipad
    return screenshots


def _apple_header_url(apple: dict[str, Any]) -> str:
    for key in ("ipadScreenshotUrls", "screenshotUrls"):
        values = apple.get(key)
        if not isinstance(values, (list, tuple)):
            continue
        for value in reversed(values):
            if isinstance(value, str) and value.startswith("https://") and any(
                marker in value.casefold() for marker in ("hero", "banner")
            ):
                return value
        for value in reversed(values):
            if isinstance(value, str) and value.startswith("https://"):
                return value
    return ""


def _clean_release_notes(value: Any) -> str:
    if not isinstance(value, str):
        return ""
    return value.replace("\r\n", "\n").replace("\r", "\n").replace("\0", "").strip()


def _release_notes(apple: dict[str, Any], versions: list[Any], version: str) -> str:
    if apple.get("version") == version:
        current = _clean_release_notes(apple.get("releaseNotes"))
        if current:
            return current
    for item in versions:
        if isinstance(item, dict):
            previous = _clean_release_notes(item.get("localizedDescription"))
            if previous:
                return previous
    return DEFAULT_RELEASE_NOTES


def _load_source(path: Path) -> dict[str, Any]:
    try:
        source = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise UpdateError(f"Cannot read source file: {path}") from exc
    if not isinstance(source, dict):
        raise UpdateError("source.json must contain an object")
    apps = source.get("apps")
    if (
        not isinstance(apps, list)
        or len(apps) != 1
        or not isinstance(apps[0], dict)
        or apps[0].get("bundleIdentifier") != BUNDLE_ID
    ):
        raise UpdateError("source.json must contain exactly the Discord app")
    if not isinstance(apps[0].get("versions"), list):
        raise UpdateError("source.json versions must be an array")
    return source


def update_source(
    path: Path,
    metadata: IpaMetadata,
    download_url: str,
    apple: dict[str, Any] | None = None,
) -> bool:
    source = _load_source(path)
    app = source["apps"][0]
    versions = app["versions"]
    apple = apple or {}
    release_date = datetime.now(timezone.utc).date().isoformat()
    if apple.get("version") == metadata.version and isinstance(apple.get("currentVersionReleaseDate"), str):
        release_date = apple["currentVersionReleaseDate"]
    release_notes = _release_notes(apple, versions, metadata.version)

    version: dict[str, Any] = {
        "version": metadata.version,
        "buildVersion": metadata.build,
        "date": release_date,
        "localizedDescription": release_notes,
        "downloadURL": download_url,
        "size": metadata.size,
        "sha256": metadata.sha256,
    }
    if metadata.min_os:
        version["minOSVersion"] = metadata.min_os
    duplicate = next(
        (
            item
            for item in versions
            if isinstance(item, dict)
            and item.get("version") == metadata.version
            and item.get("buildVersion") == metadata.build
        ),
        None,
    )
    if duplicate is not None and duplicate.get("sha256") not in (None, metadata.sha256):
        raise UpdateError("Published version and build have a different SHA-256 checksum")
    changed = duplicate != version
    if duplicate is None:
        versions.insert(0, version)
    elif changed:
        duplicate.clear()
        duplicate.update(version)
    if duplicate is not None and versions[0] is not duplicate:
        versions.remove(duplicate)
        versions.insert(0, duplicate)
        changed = True

    if isinstance(apple.get("trackName"), str):
        app["name"] = apple["trackName"]
    if isinstance(apple.get("artistName"), str):
        app["developerName"] = apple["artistName"]
    if isinstance(apple.get("artworkUrl512"), str):
        app["iconURL"] = apple["artworkUrl512"]
        source["iconURL"] = apple["artworkUrl512"]
    screenshots = _apple_screenshots(apple)
    if screenshots:
        changed = changed or app.get("screenshots") != screenshots
        app["screenshots"] = screenshots
        screenshot_urls = [
            entry["imageURL"]
            for device in ("iphone", "ipad")
            for entry in screenshots.get(device, [])
        ]
        changed = changed or app.get("screenshotURLs") != screenshot_urls
        app["screenshotURLs"] = screenshot_urls
    header_url = _apple_header_url(apple)
    if header_url:
        changed = changed or source.get("headerURL") != header_url
        source["headerURL"] = header_url

    permissions = {
        "entitlements": list(metadata.entitlements),
        "privacy": metadata.privacy,
    }
    changed = changed or app.get("appPermissions") != permissions
    app["appPermissions"] = permissions

    app.update(
        {
            "version": metadata.version,
            "versionDate": release_date,
            "size": metadata.size,
            "downloadURL": download_url,
        }
    )
    if metadata.min_os:
        app["minOSVersion"] = metadata.min_os

    rendered = json.dumps(source, indent=2, ensure_ascii=False) + "\n"
    changed = changed or path.read_text(encoding="utf-8") != rendered
    if changed:
        temporary = path.with_suffix(path.suffix + ".tmp")
        temporary.write_text(rendered, encoding="utf-8")
        temporary.replace(path)
    return changed


def is_expected_ipa_message(message: Any, bot_id: int, after_id: int) -> bool:
    file = getattr(message, "file", None)
    name = getattr(file, "name", "") or ""
    return bool(
        getattr(message, "id", 0) > after_id
        and getattr(message, "sender_id", None) == bot_id
        and getattr(message, "chat_id", None) == bot_id
        and not getattr(message, "out", False)
        and getattr(message, "fwd_from", None) is None
        and getattr(message, "document", None) is not None
        and name.casefold().endswith(".ipa")
    )


def is_bot_reply_message(message: Any, bot_id: int, after_id: int) -> bool:
    return bool(
        getattr(message, "id", 0) > after_id
        and getattr(message, "sender_id", None) == bot_id
        and getattr(message, "chat_id", None) == bot_id
        and not getattr(message, "out", False)
    )


def _bot_message_text(message: Any) -> str:
    for attr in ("raw_text", "message", "text"):
        value = getattr(message, attr, None)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return ""


def _bot_fatal_error(text: str) -> str | None:
    if not text:
        return None
    for pattern in BOT_FATAL_ERROR_PATTERNS:
        if pattern.search(text):
            return _truncate_text(text)
    return None


def _telegram_settings() -> tuple[int, str, str]:
    missing = [
        name
        for name in ("TELEGRAM_API_ID", "TELEGRAM_API_HASH", "TELEGRAM_SESSION")
        if not os.environ.get(name)
    ]
    if missing:
        raise UpdateError(f"Missing Telegram environment variables: {', '.join(missing)}")
    try:
        api_id = int(os.environ["TELEGRAM_API_ID"])
    except ValueError as exc:
        raise UpdateError("TELEGRAM_API_ID must be an integer") from exc
    return api_id, os.environ["TELEGRAM_API_HASH"], os.environ["TELEGRAM_SESSION"]


def _expected_bot_id() -> int:
    try:
        return int(os.environ["EEVEE_BOT_ID"])
    except KeyError as exc:
        raise UpdateError("Missing EEVEE_BOT_ID repository variable") from exc
    except ValueError as exc:
        raise UpdateError("EEVEE_BOT_ID must be an integer") from exc


def _load_telethon_errors() -> tuple[type[BaseException] | None, tuple[type[BaseException], ...]]:
    try:
        from telethon.errors import FloodWaitError, RPCError
    except ImportError:
        return None, ()
    return FloodWaitError, (RPCError,)


async def _download_ipa_with_retries(
    client: Any,
    document: Any,
    destination: Path,
    remote_size: int | None,
    deadline: float,
    flood_wait_cls: type[BaseException] | None,
    rpc_error_classes: tuple[type[BaseException], ...],
) -> Path:
    last_error: Exception | None = None
    retryable = (OSError, TimeoutError, *rpc_error_classes)
    for attempt in range(1, DOWNLOAD_MAX_ATTEMPTS + 1):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            break
        destination.unlink(missing_ok=True)
        try:
            _log_info(f"Downloading IPA from Eevee (attempt {attempt}/{DOWNLOAD_MAX_ATTEMPTS})...")
            await asyncio.wait_for(
                client.download_file(
                    document,
                    file=str(destination),
                    part_size_kb=512,
                    file_size=remote_size,
                ),
                timeout=max(1, remaining),
            )
            if not destination.is_file():
                raise UpdateError("Telegram did not create the downloaded IPA file")
            actual_size = destination.stat().st_size
            if actual_size == 0:
                destination.unlink(missing_ok=True)
                raise OSError("Downloaded IPA file was empty")
            if remote_size is not None and actual_size != remote_size:
                destination.unlink(missing_ok=True)
                raise OSError(
                    f"Downloaded IPA size mismatch (expected {remote_size} bytes, got {actual_size})"
                )
            _log_info(f"Downloaded IPA ({actual_size} bytes).")
            return destination
        except BaseException as exc:
            if flood_wait_cls is not None and isinstance(exc, flood_wait_cls):
                wait_seconds = int(getattr(exc, "seconds", 0)) + 1
                remaining = deadline - time.monotonic()
                if wait_seconds >= remaining:
                    raise UpdateError(
                        f"Telegram flood wait ({wait_seconds}s) exceeds remaining timeout"
                    ) from exc
                last_error = exc  # type: ignore[assignment]
                _log_warning(f"Telegram flood wait during download; sleeping {wait_seconds}s")
                await asyncio.sleep(wait_seconds)
                continue
            if isinstance(exc, UpdateError) or not isinstance(exc, retryable):
                raise
            last_error = exc
            destination.unlink(missing_ok=True)
            if attempt == DOWNLOAD_MAX_ATTEMPTS:
                break
            delay = min(15 * attempt, max(1, int(deadline - time.monotonic())))
            _log_warning(
                f"IPA download failed (attempt {attempt}/{DOWNLOAD_MAX_ATTEMPTS}): "
                f"{exc}; retrying in {delay}s"
            )
            await asyncio.sleep(delay)
    raise UpdateError(f"Failed to download IPA from Eevee after {DOWNLOAD_MAX_ATTEMPTS} attempts: {last_error}")


async def download_from_eevee(app_url: str, destination: Path) -> Path:
    try:
        from telethon import TelegramClient
        from telethon.sessions import StringSession
    except ImportError as exc:
        raise UpdateError("Install dependencies with: python -m pip install -r requirements.txt") from exc

    flood_wait_cls, rpc_error_classes = _load_telethon_errors()
    transient_poll_errors = (ConnectionError, OSError, TimeoutError, *rpc_error_classes)

    api_id, api_hash, session = _telegram_settings()
    client = TelegramClient(StringSession(session), api_id, api_hash)
    last_bot_reply: str | None = None
    seen_replies: dict[int, str] = {}
    consecutive_errors = 0

    try:
        _log_info("Connecting to Telegram...")
        await client.connect()
        if not await client.is_user_authorized():
            raise UpdateError("TELEGRAM_SESSION is no longer authorized")
        bot = await client.get_entity(BOT_USERNAME)
        username = (getattr(bot, "username", "") or "").casefold()
        if not getattr(bot, "bot", False) or username != BOT_USERNAME or bot.id != _expected_bot_id():
            raise UpdateError("Telegram resolved an unexpected Eevee bot identity")

        _log_info(f"Sending App Store URL to @{BOT_USERNAME}...")
        try:
            sent = await client.send_message(bot, app_url)
        except BaseException as exc:
            if flood_wait_cls is not None and isinstance(exc, flood_wait_cls):
                raise UpdateError(
                    f"Telegram rate limit while contacting @{BOT_USERNAME} "
                    f"(retry in {getattr(exc, 'seconds', 'unknown')}s)"
                ) from exc
            raise

        _log_info(
            f"Waiting for @{BOT_USERNAME} response (timeout: {TELEGRAM_TIMEOUT_SECONDS // 60}m)..."
        )
        deadline = time.monotonic() + TELEGRAM_TIMEOUT_SECONDS
        while time.monotonic() < deadline:
            try:
                async for message in client.iter_messages(bot, min_id=sent.id, reverse=True):
                    if is_expected_ipa_message(message, bot.id, sent.id):
                        remote_size = getattr(getattr(message, "file", None), "size", None)
                        if remote_size == 0:
                            raise UpdateError("Eevee returned an empty IPA document")
                        if remote_size is not None and remote_size >= MAX_IPA_SIZE:
                            raise UpdateError("Eevee returned an IPA at or above GitHub's 2 GiB limit")
                        return await _download_ipa_with_retries(
                            client,
                            message.document,
                            destination,
                            remote_size,
                            deadline,
                            flood_wait_cls,
                            rpc_error_classes,
                        )
                    if not is_bot_reply_message(message, bot.id, sent.id):
                        continue
                    msg_id = int(getattr(message, "id", 0))
                    text = _bot_message_text(message)
                    file = getattr(message, "file", None)
                    file_name = getattr(file, "name", None) if file is not None else None
                    if text:
                        summary = _truncate_text(text)
                        if file_name:
                            summary = f"{summary} [attachment: {_truncate_text(str(file_name), 100)}]"
                    elif file_name:
                        summary = f"[non-IPA attachment: {_truncate_text(str(file_name), 100)}]"
                    elif getattr(message, "fwd_from", None) is not None:
                        summary = "[forwarded message ignored]"
                    else:
                        continue
                    if seen_replies.get(msg_id) != summary:
                        seen_replies[msg_id] = summary
                        last_bot_reply = summary
                        _log_info(f"@{BOT_USERNAME} replied (msg {msg_id}): {summary}")
                    fatal_reason = _bot_fatal_error(text)
                    if fatal_reason is not None:
                        raise UpdateError(f"Eevee rejected the request: {fatal_reason}")
                consecutive_errors = 0
                remaining = deadline - time.monotonic()
                if remaining > 0:
                    await asyncio.sleep(min(POLL_INTERVAL_SECONDS, remaining))
            except BaseException as exc:
                if flood_wait_cls is not None and isinstance(exc, flood_wait_cls):
                    wait_seconds = int(getattr(exc, "seconds", 0)) + 1
                    remaining = deadline - time.monotonic()
                    if wait_seconds >= remaining:
                        raise UpdateError(
                            f"Telegram flood wait ({wait_seconds}s) exceeds remaining timeout"
                        ) from exc
                    _log_warning(f"Telegram flood wait while polling; sleeping {wait_seconds}s")
                    await asyncio.sleep(wait_seconds)
                    continue
                if isinstance(exc, UpdateError) or not isinstance(exc, transient_poll_errors):
                    raise
                consecutive_errors += 1
                if consecutive_errors >= POLL_MAX_CONSECUTIVE_ERRORS:
                    raise UpdateError(
                        f"Lost communication with Telegram after {consecutive_errors} consecutive errors: {exc}"
                    ) from exc
                backoff = min(POLL_INTERVAL_SECONDS * (2 ** (consecutive_errors - 1)), POLL_MAX_BACKOFF_SECONDS)
                remaining = deadline - time.monotonic()
                _log_warning(
                    f"Transient Telegram error while polling ({consecutive_errors}/{POLL_MAX_CONSECUTIVE_ERRORS}): "
                    f"{exc}; retrying in {min(backoff, max(0, remaining)):.0f}s"
                )
                if remaining <= 0:
                    break
                await asyncio.sleep(min(backoff, remaining))
                try:
                    is_connected = client.is_connected()
                    if not is_connected:
                        await client.connect()
                        if not await client.is_user_authorized():
                            raise UpdateError("TELEGRAM_SESSION is no longer authorized")
                except UpdateError:
                    raise
                except Exception as reconnect_exc:
                    _log_warning(f"Telegram reconnect attempt failed: {reconnect_exc}")
    finally:
        try:
            await client.disconnect()
        except Exception as exc:
            _log_warning(f"Failed to disconnect Telegram cleanly: {exc}")

    timeout_msg = f"Eevee did not return a direct IPA document within {TELEGRAM_TIMEOUT_SECONDS // 60} minutes"
    if last_bot_reply:
        timeout_msg = f"{timeout_msg} (last bot reply: {last_bot_reply})"
    raise UpdateError(timeout_msg)


def _set_github_secret(repository: str, name: str, value: str) -> None:
    result = subprocess.run(
        ["gh", "secret", "set", name, "--repo", repository],
        input=value,
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode:
        raise UpdateError(result.stderr.strip() or f"Could not set GitHub secret {name}")


def _set_github_variable(repository: str, name: str, value: str) -> None:
    result = subprocess.run(
        ["gh", "variable", "set", name, "--repo", repository],
        input=value,
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode:
        raise UpdateError(result.stderr.strip() or f"Could not set GitHub variable {name}")


async def authenticate(repository: str) -> None:
    try:
        from telethon import TelegramClient
        from telethon.sessions import StringSession
    except ImportError as exc:
        raise UpdateError("Install dependencies with: python -m pip install -r requirements.txt") from exc

    raw_api_id = os.environ.get("TELEGRAM_API_ID") or input("Telegram API ID: ").strip()
    api_hash = os.environ.get("TELEGRAM_API_HASH") or getpass.getpass("Telegram API hash: ").strip()
    try:
        api_id = int(raw_api_id)
    except ValueError as exc:
        raise UpdateError("Telegram API ID must be an integer") from exc
    if not api_hash:
        raise UpdateError("Telegram API hash is required")

    client = TelegramClient(StringSession(), api_id, api_hash)
    await client.start()
    try:
        me = await client.get_me()
        if getattr(me, "bot", False):
            raise UpdateError("Authenticate a dedicated Telegram user account, not a bot account")
        bot = await client.get_entity(BOT_USERNAME)
        username = (getattr(bot, "username", "") or "").casefold()
        if not getattr(bot, "bot", False) or username != BOT_USERNAME:
            raise UpdateError("Telegram resolved an unexpected Eevee bot identity")
        session = client.session.save()
    finally:
        await client.disconnect()

    _set_github_secret(repository, "TELEGRAM_API_ID", str(api_id))
    _set_github_secret(repository, "TELEGRAM_API_HASH", api_hash)
    _set_github_secret(repository, "TELEGRAM_SESSION", session)
    _set_github_variable(repository, "EEVEE_BOT_ID", str(bot.id))
    print(f"Saved Telegram secrets and the Eevee bot ID to {repository}.")


def _github_output(values: dict[str, str]) -> None:
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with Path(output).open("a", encoding="utf-8") as handle:
            for key, value in values.items():
                if "\n" in value or "\r" in value:
                    delimiter = f"ghadelimiter_{uuid.uuid4().hex}"
                    while delimiter in value:
                        delimiter = f"ghadelimiter_{uuid.uuid4().hex}"
                    handle.write(f"{key}<<{delimiter}\n{value}\n{delimiter}\n")
                else:
                    handle.write(f"{key}={value}\n")
    else:
        print(json.dumps(values, indent=2))


def _current_published_version(source: dict[str, Any]) -> dict[str, Any] | None:
    versions = source["apps"][0]["versions"]
    if not versions or not isinstance(versions[0], dict):
        return None
    latest = versions[0]
    if not latest.get("version") or not latest.get("downloadURL") or not latest.get("sha256"):
        return None
    return latest


def run_update(args: argparse.Namespace) -> None:
    app_url = validate_app_store_url(args.app_store_url)
    source_path = Path(args.source).resolve()
    output_dir = Path(args.output_dir).resolve()
    output_dir.mkdir(parents=True, exist_ok=True)

    existing_source = _load_source(source_path)
    apple = fetch_apple_metadata()
    apple_version = apple.get("version") if isinstance(apple.get("version"), str) else ""

    if not args.ipa and not args.force and apple_version:
        latest = _current_published_version(existing_source)
        if latest is not None and latest.get("version") == apple_version:
            latest_build = str(latest.get("buildVersion", ""))
            reason = f"App Store version {apple_version} (build {latest_build}) is already published in source.json"
            _log_info(f"Up to date: {reason}. Skipping Eevee download.")
            _github_output(
                {
                    "changed": "false",
                    "skipped": "true",
                    "version": apple_version,
                    "build": latest_build,
                    "tag": "",
                    "asset_name": "",
                    "asset_path": "",
                    "sha256": "",
                    "release_notes": "",
                    "reason": reason,
                }
            )
            _write_step_summary(
                f"### Discord AltStore Source Update\n\n"
                f"- **Status:** Skipped (already up to date)\n"
                f"- **Version:** `{apple_version}` (`{latest_build}`)\n"
            )
            return

    if args.ipa:
        downloaded = Path(args.ipa).resolve()
    else:
        if apple_version:
            _log_info(f"Checking Eevee for Discord App Store version {apple_version}...")
        downloaded = asyncio.run(download_from_eevee(app_url, output_dir / "telegram-download.ipa"))

    metadata = inspect_ipa(downloaded)
    safe_version = re.sub(r"[^A-Za-z0-9._-]", "_", metadata.version)
    safe_build = re.sub(r"[^A-Za-z0-9._-]", "_", metadata.build)
    tag = f"discord-v{safe_version}-b{safe_build}"
    asset_name = f"Discord_{safe_version}_{safe_build}.ipa"
    asset_path = output_dir / asset_name
    repository = os.environ.get("GITHUB_REPOSITORY", args.repository)
    download_url = f"https://github.com/{repository}/releases/download/{tag}/{asset_name}"

    if downloaded != asset_path:
        if not args.ipa and downloaded.parent == asset_path.parent:
            downloaded.replace(asset_path)
        else:
            shutil.copy2(downloaded, asset_path)
    release_notes = _release_notes(apple, existing_source["apps"][0]["versions"], metadata.version)
    changed = update_source(source_path, metadata, download_url, apple)
    _github_output(
        {
            "changed": str(changed).lower(),
            "skipped": "false",
            "version": metadata.version,
            "build": metadata.build,
            "tag": tag,
            "asset_name": asset_name,
            "asset_path": asset_path.as_posix(),
            "sha256": metadata.sha256,
            "release_notes": release_notes,
            "reason": "",
        }
    )
    status = "Prepared" if changed else "Verified"
    _log_info(f"{status} Discord {metadata.version} ({metadata.build}).")
    _write_step_summary(
        f"### Discord AltStore Source Update\n\n"
        f"- **Status:** {status}\n"
        f"- **Version:** `{metadata.version}` (`{metadata.build}`)\n"
        f"- **Release tag:** `{tag}`\n"
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    auth = subparsers.add_parser("auth", help="create a Telegram session and store repository secrets")
    auth.add_argument("--repository", default=DEFAULT_REPOSITORY)

    update = subparsers.add_parser("update", help="download an IPA and update source.json")
    update.add_argument("app_store_url")
    update.add_argument("--ipa", help="use a local IPA instead of Telegram")
    update.add_argument("--source", default="source.json")
    update.add_argument("--output-dir", default="dist")
    update.add_argument("--repository", default=DEFAULT_REPOSITORY)
    update.add_argument(
        "--force",
        action="store_true",
        help="query Eevee even when source.json already matches the App Store version",
    )
    return parser


def main() -> int:
    args = build_parser().parse_args()
    try:
        if args.command == "auth":
            asyncio.run(authenticate(args.repository))
        else:
            run_update(args)
        return 0
    except KeyboardInterrupt:
        _log_error("Interrupted")
        return 130
    except (UpdateError, OSError, subprocess.SubprocessError, ValueError, KeyError) as exc:
        message = str(exc) or type(exc).__name__
        _log_error(message)
        _write_step_summary(f"### Discord AltStore Source Update\n\n- **Status:** Failed\n- **Error:** {message}\n")
        return 1
    except Exception as exc:
        message = f"{type(exc).__name__}: {exc}"
        _log_error(message)
        _write_step_summary(f"### Discord AltStore Source Update\n\n- **Status:** Failed\n- **Error:** {message}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
