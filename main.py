# -*- coding: utf-8 -*-
from __future__ import annotations

import asyncio
import collections
import contextlib
import hashlib
import hmac
import html
import importlib.util
import io
import json
import mimetypes
import os
import re
import secrets
import shutil
import smtplib
import socket
import sqlite3
import ssl
import stat
import subprocess
import sys
import threading
import time
import traceback
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from contextlib import contextmanager
from email.message import EmailMessage
from email.utils import formatdate, make_msgid
from urllib.parse import quote, unquote, urlparse
from flask import Flask, Response, jsonify, redirect, render_template_string, request, session
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.security import check_password_hash, generate_password_hash

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


def _load_or_create_secret_key() -> str:
    env_secret = (os.environ.get("FLASK_SECRET_KEY") or "").strip()
    if env_secret:
        return env_secret
    secret_file = os.path.join(BASE_DIR, ".tanjona_secret")
    try:
        if os.path.isfile(secret_file):
            with open(secret_file, "r", encoding="utf-8") as sf:
                existing = sf.read().strip()
                if len(existing) >= 32:
                    return existing
        generated = secrets.token_hex(32)
        with open(secret_file, "w", encoding="utf-8") as sf:
            sf.write(generated)
        return generated
    except OSError:
        return secrets.token_hex(32)


app = Flask(__name__)
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1, x_prefix=1)
app.secret_key = _load_or_create_secret_key()
DB_PATH = os.path.join(BASE_DIR, "tanjona.db")
DEPLOYMENTS_DIR = os.path.join(BASE_DIR, "deployments")
APP_START_TIME = time.time()

_DEPLOY_LOCK = threading.Lock()
_RUNTIME_LOCK = threading.RLock()
_ENV_LOCK = threading.RLock()
_LOG_LOCK = threading.Lock()
_LOADED_APPS_CACHE: dict[str, dict] = {}
_SERVICE_RUNTIME_LOGS: dict[int, collections.deque] = {}
_KEEPALIVE_STARTED = False
_KEEPALIVE_LOCK = threading.Lock()
_KEEPALIVE_THREAD = None
_OBSERVED_PUBLIC_ORIGINS: set[str] = set()
_KEEPALIVE_STATS = {
    "ping_count": 0,
    "last_ping_at": None,
    "last_ok_url": None,
    "interval_sec": 120,
    "mode": "Free Forever (24h/24 No Sleep)",
}

EXPLICIT_MIME_TYPES = {
    ".html": "text/html; charset=utf-8",
    ".htm": "text/html; charset=utf-8",
    ".js": "application/javascript; charset=utf-8",
    ".mjs": "application/javascript; charset=utf-8",
    ".cjs": "application/javascript; charset=utf-8",
    ".jsx": "application/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".map": "application/json; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".gif": "image/gif",
    ".webp": "image/webp",
    ".avif": "image/avif",
    ".ico": "image/x-icon",
    ".woff": "font/woff",
    ".woff2": "font/woff2",
    ".ttf": "font/ttf",
    ".otf": "font/otf",
    ".eot": "application/vnd.ms-fontobject",
    ".wasm": "application/wasm",
    ".txt": "text/plain; charset=utf-8",
    ".md": "text/markdown; charset=utf-8",
    ".xml": "application/xml; charset=utf-8",
    ".webmanifest": "application/manifest+json; charset=utf-8",
    ".mp3": "audio/mpeg",
    ".wav": "audio/wav",
    ".ogg": "audio/ogg",
    ".mp4": "video/mp4",
    ".webm": "video/webm",
    ".pdf": "application/pdf",
}

PLATFORM_HOSTS_SUFFIXES = (
    ".run.app",
    ".herokuapp.com",
    ".railway.app",
    ".fly.dev",
    ".vercel.app",
    ".netlify.app",
    ".ngrok.io",
    ".ngrok-free.app",
    ".trycloudflare.com",
)


def append_runtime_log(project_id: int, level: str, source: str, message: str) -> None:
    if not message:
        return
    ts = time.strftime("%Y-%m-%d %H:%M:%S")
    with _LOG_LOCK:
        buf = _SERVICE_RUNTIME_LOGS.setdefault(project_id, collections.deque(maxlen=600))
        for line in message.splitlines():
            clean = line.rstrip()
            if clean:
                buf.append({"ts": ts, "level": level, "source": source, "text": clean})


class _ServiceLogStream:
    def __init__(self, project_id: int, level: str, source: str, fallback_stream):
        self.project_id = project_id
        self.level = level
        self.source = source
        self.fallback = fallback_stream

    def write(self, data: str) -> int:
        if data:
            append_runtime_log(self.project_id, self.level, self.source, data)
            if self.fallback is not None:
                try:
                    self.fallback.write(data)
                except Exception:
                    pass
        return len(data or "")

    def flush(self) -> None:
        if self.fallback is not None:
            try:
                self.fallback.flush()
            except Exception:
                pass


@contextmanager
def _capture_service_io(project_id: int, source: str = "runtime"):
    with _RUNTIME_LOCK:
        old_out, old_err = sys.stdout, sys.stderr
        sys.stdout = _ServiceLogStream(project_id, "INFO", source, old_out)
        sys.stderr = _ServiceLogStream(project_id, "ERROR", source, old_err)
        try:
            yield
        finally:
            sys.stdout = old_out
            sys.stderr = old_err


INDEX_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=5.0, viewport-fit=cover" />
  <meta name="theme-color" content="#eb943d" />
  <meta name="mobile-web-app-capable" content="yes" />
  <title>Tanjona - Cloud Web Services &amp; Deploys</title>
  <style>
    :root {
      --bg-gradient: linear-gradient(
        90deg,
        rgba(255, 178, 102, 1) 0%,
        rgba(235, 148, 61, 1) 55%,
        rgba(0, 0, 0, 1) 98%,
        rgba(0, 0, 0, 1) 100%
      );
      --glass-bg: rgba(255, 255, 255, 0.14);
      --glass-border: rgba(255, 255, 255, 0.35);
      --label-magenta: rgb(255, 0, 255);
      --btn-green: rgb(0, 255, 0);
      --link-cyan: rgb(0, 255, 255);
      --ws-blue: #4353ff;
      --render-purple: #6b4fbb;
      --render-border: #e2e8f0;
      --safe-top: env(safe-area-inset-top, 0px);
      --safe-bottom: env(safe-area-inset-bottom, 0px);
      --safe-left: env(safe-area-inset-left, 0px);
      --safe-right: env(safe-area-inset-right, 0px);
    }

    * { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }

    html, body {
      margin: 0;
      padding: 0;
      width: 100%;
      min-height: 100dvh;
      font-family: "Segoe UI", Roboto, system-ui, -apple-system, sans-serif;
      background: var(--bg-gradient);
      color: #ffffff;
      overflow-x: hidden;
    }

    .app-shell {
      position: relative;
      width: 100%;
      min-height: 100dvh;
      display: flex;
      flex-direction: column;
      padding-top: max(12px, var(--safe-top));
      padding-bottom: max(16px, var(--safe-bottom));
      padding-left: max(14px, var(--safe-left));
      padding-right: max(14px, var(--safe-right));
    }

    .top-bar {
      position: relative;
      z-index: 40;
      width: 100%;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      min-height: 51px;
    }

    .push-button-top {
      width: 51px;
      height: 51px;
      min-width: 48px;
      min-height: 48px;
      flex-shrink: 0;
      background: transparent;
      border: 1px solid rgba(255, 255, 255, 0.25);
      border-radius: 12px;
      color: #ffffff;
      font-size: 20px;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      cursor: pointer;
      transition: background-color 0.18s ease, transform 0.12s ease;
    }

    .push-button-top:active { transform: scale(0.95); background: rgba(255, 255, 255, 0.15); }

    .account-menu-anchor { position: relative; max-width: calc(100% - 64px); }

    .top-account-btn {
      display: inline-flex;
      align-items: center;
      gap: 10px;
      min-height: 46px;
      max-width: 100%;
      padding: 6px 12px 6px 8px;
      border-radius: 999px;
      background: rgba(0, 0, 0, 0.45);
      border: 1px solid rgba(255, 255, 255, 0.28);
      color: #ffffff;
      cursor: pointer;
      backdrop-filter: blur(8px);
    }

    .avatar-circle {
      width: 32px;
      height: 32px;
      border-radius: 50%;
      background-color: #e2e8f0;
      color: #0f172a;
      font-size: 14px;
      font-weight: 700;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      flex-shrink: 0;
      text-transform: uppercase;
    }
    .avatar-circle.signed-in { background-color: #bbf7d0; color: #064e3b; }
    .top-email-text { font-size: clamp(0.8rem, 2.6vw, 0.92rem); font-weight: 500; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }

    .account-popover {
      display: none;
      position: absolute;
      top: calc(100% + 8px);
      right: 0;
      width: min(calc(100vw - 28px), 300px);
      background: #ffffff;
      color: #0f172a;
      border: 1px solid #e2e8f0;
      border-radius: 16px;
      box-shadow: 0 16px 40px rgba(0, 0, 0, 0.35);
      padding: 16px;
      z-index: 50;
      flex-direction: column;
      gap: 12px;
    }
    .account-popover.open { display: flex; }

    .popover-profile {
      display: flex; flex-direction: column; align-items: center; text-align: center; gap: 6px;
      padding: 10px 8px; background: #f8fafc; border-radius: 12px; border: 1px solid #e2e8f0;
    }
    .popover-avatar-lg {
      width: 52px; height: 52px; border-radius: 50%; background: #e2e8f0; color: #0f172a;
      font-size: 20px; font-weight: 700; display: inline-flex; align-items: center; justify-content: center; text-transform: uppercase;
    }
    .popover-avatar-lg.signed-in { background: #bbf7d0; color: #064e3b; }
    .popover-name { font-size: 1rem; font-weight: 700; color: #0f172a; }
    .popover-email { font-size: 0.82rem; color: #475569; word-break: break-all; }
    .popover-actions { display: flex; flex-direction: column; gap: 8px; }
    .popover-btn {
      width: 100%; min-height: 44px; padding: 10px 14px; border-radius: 10px;
      border: 1px solid #cbd5e1; background: #ffffff; color: #0f172a; font-size: 0.9rem; font-weight: 600; cursor: pointer;
    }
    .popover-btn.primary { background: #0f172a; color: #ffffff; border-color: #0f172a; }
    .popover-btn.danger { color: #b91c1c; border-color: #fecaca; background: #fef2f2; }

    .stacked-widget {
      flex: 1;
      width: 100%;
      max-width: 1260px;
      margin: 0 auto;
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 12px 0;
    }

    .stack-page { display: none; width: 100%; max-width: 720px; margin: 0 auto; }
    .stack-page.workspace-page { max-width: 1220px; align-self: stretch; }
    .stack-page.active { display: flex; flex-direction: column; gap: clamp(14px, 2.5vh, 24px); }
    .stack-page.workspace-page.active { gap: 12px; }

    .title-box {
      align-self: center; width: min(100%, 320px); min-height: 60px;
      background: var(--glass-bg); border: 1px solid var(--glass-border); border-radius: 14px;
      display: flex; align-items: center; justify-content: center; padding: 10px 20px; backdrop-filter: blur(8px);
    }
    .title-box h1 { margin: 0; font-size: clamp(1.3rem, 4vw, 1.8rem); font-weight: 700; letter-spacing: 0.05em; color: #ffffff; }

    .form-grid {
      width: 100%; display: flex; flex-direction: column; gap: 18px;
      background: rgba(0, 0, 0, 0.24); border: 1px solid rgba(255, 255, 255, 0.18);
      border-radius: 16px; padding: clamp(16px, 4vw, 28px); backdrop-filter: blur(6px);
    }
    .field-row { display: grid; grid-template-columns: 1fr; gap: 8px; align-items: center; }
    @media (min-width: 600px) { .field-row { grid-template-columns: minmax(170px, 220px) 1fr; gap: 16px; } }
    .qt-label { color: var(--label-magenta); font-size: clamp(1.05rem, 3vw, 1.35rem); font-weight: 700; text-shadow: 0 1px 4px rgba(0,0,0,0.75); }
    .qt-line-edit {
      width: 100%; min-height: 48px; padding: 10px 14px; font-size: 16px; color: #111827;
      background: rgba(255, 255, 255, 0.96); border: 2px solid rgba(0, 0, 0, 0.25); border-radius: 10px; outline: none;
    }
    .qt-line-edit:focus { border-color: rgb(0, 255, 255); box-shadow: 0 0 0 3px rgba(0, 255, 255, 0.3); }
    .otp-input { letter-spacing: 0.35em; font-weight: 700; text-align: center; font-size: 1.25rem; }
    .password-wrap { position: relative; width: 100%; display: flex; align-items: center; }
    .password-wrap .qt-line-edit { padding-right: 64px; }
    .toggle-pwd {
      position: absolute; right: 6px; min-height: 36px; padding: 4px 10px; border: none; border-radius: 6px;
      background: rgba(15, 23, 42, 0.1); color: #0f172a; font-size: 12px; font-weight: 600; cursor: pointer;
    }
    .pwd-hint { font-size: 0.85rem; color: rgba(255,255,255,0.88); margin-top: 6px; }
    .pwd-hint.valid { color: rgb(0, 255, 140); font-weight: 600; }
    .verify-subtitle { margin: 0; text-align: center; color: #ffffff; line-height: 1.45; }
    .verify-email-highlight { color: var(--link-cyan); font-weight: 700; word-break: break-all; }
    .action-row { display: grid; grid-template-columns: 1fr; }
    @media (min-width: 600px) {
      .action-row { grid-template-columns: minmax(170px, 220px) 1fr; gap: 16px; }
      .action-row .cmd-btn { grid-column: 2; }
    }
    .cmd-btn {
      width: 100%; min-height: 48px; border-radius: 10px; border: 3px solid #000000;
      background: var(--btn-green); color: #000000; font-size: 1.1rem; font-weight: 700;
      cursor: pointer; display: inline-flex; align-items: center; justify-content: center; gap: 8px;
    }
    .account-footer { display: flex; flex-wrap: wrap; align-items: center; justify-content: center; gap: 8px 12px; }
    .account-question { font-size: 1.05rem; color: #ffffff; text-shadow: 0 1px 3px rgba(0,0,0,0.75); }
    .signup-link-btn {
      min-height: 44px; padding: 6px 14px; background: transparent; border: 1px solid rgba(0,255,255,0.45);
      border-radius: 8px; color: var(--link-cyan); font-size: 1.05rem; font-weight: 700; cursor: pointer;
    }
    .feedback-msg { display: none; padding: 10px 14px; border-radius: 8px; font-size: 0.9rem; font-weight: 600; }
    .feedback-msg.error { display: block; background: #dc2626; color: #ffffff; }
    .feedback-msg.success { display: block; background: #16a34a; color: #ffffff; }

    /* Workspace Top Nav */
    .tanjona2-toolbar { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; }
    .tanjona2-nav-btn {
      min-height: 42px; padding: 6px 18px; background: #f1f5f9; color: #0f172a;
      border: 1px solid #334155; border-radius: 6px; font-size: 1.02rem; cursor: pointer;
      display: inline-flex; align-items: center; gap: 8px;
    }
    .tanjona2-nav-btn.active { background: #ffffff; border: 2px solid #000000; font-weight: 700; }

    .tanjona2-browser, .tanjona4-browser, .tanjona5-browser, .deploys-browser {
      width: 100%; min-height: min(640px, calc(100dvh - 150px)); background: #ffffff; color: #0f172a;
      border: 1px solid #0f172a; border-radius: 8px; padding: clamp(16px, 3vw, 26px);
      display: flex; flex-direction: column; gap: 16px; box-shadow: 0 12px 32px rgba(0,0,0,0.22);
    }
    .tanjona2-browser { align-items: center; }

    /* Render Dashboard Shell */
    .render-top-header {
      display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
      gap: 12px; padding-bottom: 14px; border-bottom: 1px solid var(--render-border);
    }
    .render-breadcrumb { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; font-size: 0.95rem; color: #475569; }
    .render-breadcrumb strong { color: #0f172a; font-size: 1.2rem; }
    .render-srv-id { font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.8rem; color: #64748b; }

    .render-dashboard-grid { display: grid; grid-template-columns: 1fr; gap: 20px; }
    @media (min-width: 900px) {
      .render-dashboard-grid { grid-template-columns: 240px 1fr; align-items: start; }
    }

    .render-left-rail { display: flex; flex-direction: column; gap: 14px; }
    .render-service-switcher { display: flex; flex-direction: column; gap: 6px; }
    .deploy-list-card {
      padding: 10px 12px; border: 1px solid #cbd5e1; border-radius: 6px; background: #f8fafc;
      cursor: pointer; display: flex; flex-direction: column; gap: 3px; text-align: left;
    }
    .deploy-list-card.selected { border: 2px solid #4353ff; background: #eef2ff; }

    .render-nav-menu { display: flex; flex-direction: column; gap: 2px; border-top: 1px solid #e2e8f0; padding-top: 10px; }
    .render-nav-item {
      width: 100%; padding: 9px 12px; border: none; border-radius: 6px; background: transparent;
      color: #475569; font-size: 0.9rem; font-weight: 500; text-align: left; cursor: pointer;
      display: flex; align-items: center; justify-content: space-between;
    }
    .render-nav-item:hover { background: #f1f5f9; color: #0f172a; }
    .render-nav-item.active { background: #eef2ff; color: #312e81; font-weight: 700; }

    .render-main-pane { display: flex; flex-direction: column; gap: 16px; min-width: 0; }

    .render-status-strip {
      display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px;
      padding: 14px 16px; border: 1px solid #cbd5e1; border-radius: 8px; background: #f8fafc;
    }
    .status-text-live { color: #15803d; font-weight: 700; font-size: 0.88rem; }
    .status-text-suspended { color: #b91c1c; font-weight: 700; font-size: 0.88rem; }
    .meta-line { font-size: 0.84rem; color: #475569; display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }

    /* Manual Deploy Dropdown */
    .manual-deploy-wrap { position: relative; display: inline-block; }
    .manual-deploy-btn {
      min-height: 38px; padding: 6px 14px; border: 1px solid #0f172a; border-radius: 6px;
      background: #0f172a; color: #ffffff; font-size: 0.88rem; font-weight: 600; cursor: pointer;
      display: inline-flex; align-items: center; gap: 8px;
    }
    .manual-deploy-menu {
      display: none; position: absolute; right: 0; top: calc(100% + 4px); min-width: 240px;
      background: #ffffff; border: 1px solid #cbd5e1; border-radius: 8px;
      box-shadow: 0 12px 30px rgba(0,0,0,0.16); z-index: 30; padding: 6px;
      flex-direction: column; gap: 4px;
    }
    .manual-deploy-menu.open { display: flex; }
    .manual-deploy-option {
      width: 100%; padding: 9px 12px; border: none; border-radius: 6px; background: transparent;
      color: #0f172a; font-size: 0.86rem; font-weight: 500; text-align: left; cursor: pointer;
    }
    .manual-deploy-option:hover { background: #f1f5f9; }

    .render-card {
      padding: 16px; border: 1px solid #e2e8f0; border-radius: 8px; background: #ffffff;
      display: flex; flex-direction: column; gap: 12px;
    }
    .render-table { width: 100%; border-collapse: collapse; font-size: 0.86rem; }
    .render-table th { text-align: left; padding: 8px 10px; border-bottom: 1px solid #e2e8f0; color: #64748b; font-weight: 600; font-size: 0.78rem; text-transform: uppercase; }
    .render-table td { padding: 10px; border-bottom: 1px solid #f1f5f9; vertical-align: middle; }
    .mono { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-variant-numeric: tabular-nums; }

    .ws-service-link { font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.92rem; font-weight: 700; color: #4353ff; text-decoration: underline; word-break: break-all; }
    .env-small-btn { min-height: 36px; padding: 6px 12px; border: 1px solid #cbd5e1; border-radius: 6px; background: #ffffff; color: #0f172a; font-size: 0.84rem; font-weight: 600; cursor: pointer; text-decoration: none; display: inline-flex; align-items: center; justify-content: center; }
    .env-small-btn:hover { background: #f1f5f9; }
    .env-small-btn.primary { background: #4353ff; border-color: #4353ff; color: #ffffff; }
    .env-small-btn.primary:hover { background: #3644d9; }
    .tanjona2-delete-btn { min-height: 36px; padding: 6px 12px; border: 1px solid #fca5a5; border-radius: 6px; background: #fef2f2; color: #b91c1c; font-size: 0.84rem; font-weight: 600; cursor: pointer; }

    .deploy-input, .deploy-select, .deploy-textarea {
      width: 100%; min-height: 40px; padding: 8px 12px; border: 1px solid #cbd5e1; border-radius: 6px;
      font-size: 0.92rem; color: #0f172a; background: #ffffff; outline: none;
    }
    .deploy-input:focus, .deploy-select:focus, .deploy-textarea:focus { border-color: #4353ff; box-shadow: 0 0 0 2px rgba(67, 83, 255, 0.16); }
    .deploy-textarea { min-height: 110px; font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.82rem; }
    .deploy-grid-2 { display: grid; grid-template-columns: 1fr; gap: 14px; }
    @media (min-width: 700px) { .deploy-grid-2 { grid-template-columns: 1fr 1fr; } }
    .deploy-field { display: flex; flex-direction: column; gap: 6px; }
    .deploy-label { font-size: 0.88rem; font-weight: 700; color: #0f172a; }
    .deploy-subtext { font-size: 0.8rem; color: #64748b; }

    .ws-split-grid { width: 100%; display: grid; grid-template-columns: 1fr; gap: 24px; }
    @media (min-width: 768px) {
      .ws-split-grid { grid-template-columns: 1fr 1fr; gap: 0; }
      .ws-col-left { padding-right: 24px; border-right: 1px solid #e2e8f0; }
      .ws-col-right { padding-left: 24px; }
    }
    .ws-col { display: flex; flex-direction: column; gap: 10px; min-width: 0; }
    .ws-provider-tab { min-height: 38px; padding: 6px 16px; background: #f8f7ff; color: #0f172a; border: 1px solid #e2e8f0; border-bottom: 2px solid #4353ff; font-size: 0.9rem; font-weight: 600; cursor: pointer; }
    .ws-input-box { width: 100%; min-height: 46px; display: flex; align-items: center; gap: 10px; padding: 6px 14px; background: #ffffff; border: 2px solid #4353ff; border-radius: 4px; }
    .ws-input-field { width: 100%; border: none; outline: none; background: transparent; color: #0f172a; font-size: 0.94rem; }
    .ws-search-results { display: flex; flex-direction: column; gap: 6px; max-height: 260px; overflow-y: auto; }
    .ws-search-item { width: 100%; padding: 8px 10px; border: 1px solid #cbd5e1; border-radius: 6px; background: #f8fafc; color: #0f172a; text-align: left; cursor: pointer; display: flex; flex-direction: column; gap: 2px; }
    .ws-search-item:hover { background: #eef2ff; border-color: #4353ff; }
    .ws-connect-row { display: flex; justify-content: flex-end; }
    .ws-connect-btn { min-height: 42px; padding: 8px 20px; border: none; border-radius: 4px; background: #eceeef; color: #94a3b8; font-size: 0.95rem; font-weight: 600; cursor: not-allowed; }
    .ws-connect-btn.ready { background: #4353ff; color: #ffffff; cursor: pointer; }

    .deploy-url-preview { padding: 10px 12px; background: #eef2ff; border: 1px solid #c7d2fe; border-radius: 6px; font-size: 0.84rem; color: #1e1b4b; word-break: break-all; }
    .instance-free-card { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 12px 16px; border: 2px solid #16a34a; border-radius: 8px; background: #f0fdf4; color: #0f172a; }
    .instance-free-badge { padding: 4px 12px; border-radius: 6px; background: #16a34a; color: #ffffff; font-size: 0.84rem; font-weight: 700; }

    .env-rows { display: flex; flex-direction: column; gap: 8px; }
    .env-row { display: grid; grid-template-columns: 1fr; gap: 8px; align-items: center; }
    @media (min-width: 640px) { .env-row { grid-template-columns: 1fr 1.3fr auto; } }
    .env-remove-btn { min-height: 38px; padding: 6px 10px; border: 1px solid #fecaca; border-radius: 6px; background: #fef2f2; color: #b91c1c; font-size: 0.84rem; font-weight: 600; cursor: pointer; }
    .deploy-submit-btn { min-height: 44px; padding: 10px 24px; border: none; border-radius: 6px; background: #4353ff; color: #ffffff; font-size: 1rem; font-weight: 600; cursor: pointer; }

    .repo-files-grid { display: grid; grid-template-columns: 1fr; gap: 10px; }
    @media (min-width: 680px) { .repo-files-grid { grid-template-columns: 240px 1fr; } }
    .repo-file-list { max-height: 300px; overflow-y: auto; display: flex; flex-direction: column; gap: 4px; }
    .repo-file-btn { width: 100%; padding: 6px 10px; border: 1px solid #e2e8f0; border-radius: 6px; background: #ffffff; color: #0f172a; font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.8rem; text-align: left; cursor: pointer; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .repo-file-btn.active { background: #eef2ff; border-color: #4353ff; font-weight: 700; }
    .repo-code-viewer, .deploy-logs-box { margin: 0; padding: 12px; max-height: 320px; overflow: auto; border-radius: 6px; background: #0f172a; color: #e2e8f0; font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.8rem; line-height: 1.5; white-space: pre-wrap; }
    .deploy-logs-box { color: #86efac; }

    .live-preview-shell { display: flex; flex-direction: column; gap: 8px; border: 1px solid #94a3b8; border-radius: 8px; background: #f8fafc; padding: 8px; }
    .live-preview-shell.fullscreen { position: fixed; inset: 12px; z-index: 9999; background: #ffffff; box-shadow: 0 24px 64px rgba(0,0,0,0.5); }
    .live-preview-bar { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 8px; }
    .live-preview-frame { width: 100%; height: 680px; min-height: 420px; resize: vertical; border: 1px solid #cbd5e1; border-radius: 6px; background: #ffffff; }
    .live-preview-shell.fullscreen .live-preview-frame { height: calc(100% - 46px); resize: none; }
    .preview-address-bar { flex: 1; min-width: 200px; padding: 6px 12px; border-radius: 6px; border: 1px solid #cbd5e1; background: #ffffff; color: #0f172a; font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.82rem; font-weight: 600; display: flex; align-items: center; gap: 6px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

    .tanjona2-heading { margin: 0; font-size: 1.45rem; font-weight: 700; color: #000000; text-align: center; }
    .tanjona2-create-btn { width: min(100%, 341px); min-height: 140px; padding: 18px 24px; background: #f3f4f6; color: #000000; border: 1px solid #9ca3af; border-radius: 6px; font-size: 1.05rem; font-weight: 600; cursor: pointer; }
    .tanjona2-create-form { width: min(100%, 480px); display: flex; flex-direction: column; gap: 10px; padding: 14px; background: #f8fafc; border: 1px solid #cbd5e1; border-radius: 8px; }
    .tanjona2-input { width: 100%; min-height: 44px; padding: 8px 12px; border: 1px solid #64748b; border-radius: 6px; font-size: 1rem; color: #0f172a; background: #ffffff; }
    .tanjona2-project-list { width: min(100%, 640px); display: flex; flex-direction: column; gap: 8px; }
    .tanjona2-project-item { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 10px 14px; border: 1px solid #cbd5e1; border-radius: 6px; background: #f8fafc; color: #0f172a; }
  </style>
</head>
<body>
  <div class="app-shell">
    <header class="top-bar">
      <button id="pushButton" class="push-button-top" type="button" aria-label="Back" title="Back">←</button>
      <div class="account-menu-anchor">
        <button id="accountMenuBtn" class="top-account-btn" type="button" aria-haspopup="true" aria-expanded="false" aria-controls="accountPopover">
          <span id="topAvatar" class="avatar-circle {% if user_email %}signed-in{% endif %}">{{ header_initial }}</span>
          <span id="topEmail" class="top-email-text">{{ user_email if user_email else "No account" }}</span>
        </button>
        <div id="accountPopover" class="account-popover" role="menu">
          <div class="popover-profile">
            <span id="popoverAvatar" class="popover-avatar-lg {% if user_email %}signed-in{% endif %}">{{ header_initial }}</span>
            <div id="popoverName" class="popover-name">{{ "Hi, " + raw_username + "!" if raw_username else "No account" }}</div>
            <div id="popoverEmail" class="popover-email">{{ user_email if user_email else "Not signed in" }}</div>
          </div>
          <div id="popoverSignedOutActions" class="popover-actions" style="display: {{ 'none' if user_email else 'flex' }};">
            <button id="menuLoginBtn" type="button" class="popover-btn primary">Log in</button>
            <button id="menuSignupBtn" type="button" class="popover-btn">Sign up</button>
          </div>
          <div id="popoverSignedInActions" class="popover-actions" style="display: {{ 'flex' if user_email else 'none' }};">
            <button id="menuHomeBtn" type="button" class="popover-btn primary">Project Overview</button>
            <button id="menuAddAccountBtn" type="button" class="popover-btn">Add another account</button>
            <button id="menuLogoutBtn" type="button" class="popover-btn danger">Sign out</button>
          </div>
        </div>
      </div>
    </header>

    <main id="stackedWidget" class="stacked-widget" data-initial-page="{{ initial_page }}" data-initial-tab="{{ initial_tab|default('project') }}" data-initial-srv="{{ initial_srv|default('') }}" data-initial-section="{{ initial_section|default('deploys') }}">
      <!-- PAGE 0: LOGIN -->
      <section id="page-login" class="stack-page" data-index="0" aria-label="Login">
        <div class="title-box"><h1>LOGIN</h1></div>
        <form id="loginForm" class="form-grid" novalidate>
          <div id="loginFeedback" class="feedback-msg" role="alert"></div>
          <div class="field-row">
            <label for="lineEdit" class="qt-label">Email:</label>
            <input id="lineEdit" name="email" type="email" autocomplete="email" class="qt-line-edit" placeholder="name@example.com" required />
          </div>
          <div class="field-row">
            <label for="lineEdit_2" class="qt-label">Password:</label>
            <div class="password-wrap">
              <input id="lineEdit_2" name="password" type="password" autocomplete="current-password" class="qt-line-edit" placeholder="Min. 5 chars (4 letters + 1 digit)" required />
              <button type="button" class="toggle-pwd" data-target="lineEdit_2">Show</button>
            </div>
          </div>
          <div class="action-row">
            <button id="commandLinkButton" type="submit" class="cmd-btn"><span>➔</span><span>Confirm</span></button>
          </div>
        </form>
        <div class="account-footer">
          <span class="account-question">Don't have an account?</span>
          <button id="pushButton_2" type="button" class="signup-link-btn">Sign up</button>
        </div>
      </section>

      <!-- PAGE 1: SIGN UP -->
      <section id="page-signup" class="stack-page" data-index="1" aria-label="Sign up">
        <div class="title-box"><h1>Sign up</h1></div>
        <form id="signupForm" class="form-grid" autocomplete="off" novalidate>
          <div id="signupFeedback" class="feedback-msg" role="alert"></div>
          <div class="field-row">
            <label for="signupUsername" class="qt-label">Username:</label>
            <input id="signupUsername" name="username" type="text" class="qt-line-edit" placeholder="Enter your username" required />
          </div>
          <div class="field-row">
            <label for="signupEmail" class="qt-label">Email:</label>
            <input id="signupEmail" name="email" type="email" class="qt-line-edit" placeholder="name@example.com" required />
          </div>
          <div class="field-row">
            <label for="signupPassword" class="qt-label">Password:</label>
            <div>
              <div class="password-wrap">
                <input id="signupPassword" name="password" type="password" class="qt-line-edit" placeholder="e.g. abcd1 (4 letters + 1 digit)" required />
                <button type="button" class="toggle-pwd" data-target="signupPassword">Show</button>
              </div>
              <div id="pwdRuleHint" class="pwd-hint">Required: at least 4 letters and 1 digit (minimum 5 characters).</div>
            </div>
          </div>
          <div class="action-row">
            <button id="commandLinkButton_2" type="submit" class="cmd-btn"><span>➔</span><span>Confirm</span></button>
          </div>
        </form>
        <div class="account-footer">
          <span class="account-question">Already have an account?</span>
          <button id="goToLoginBtn" type="button" class="signup-link-btn">Log in</button>
        </div>
      </section>

      <!-- PAGE 2: VERIFY EMAIL -->
      <section id="page-verify" class="stack-page" data-index="2" aria-label="Verify Email">
        <div class="title-box"><h1>Verify Email</h1></div>
        <form id="verifyForm" class="form-grid" novalidate>
          <p class="verify-subtitle">We sent a 6-digit confirmation code to <span id="verifyTargetEmail" class="verify-email-highlight"></span>.</p>
          <div id="verifyFeedback" class="feedback-msg" role="alert"></div>
          <div class="field-row">
            <label for="verifyCodeInput" class="qt-label">Confirmation code:</label>
            <input id="verifyCodeInput" name="code" type="text" inputmode="numeric" maxlength="6" class="qt-line-edit otp-input" placeholder="000000" required />
          </div>
          <div class="action-row">
            <button id="verifySubmitBtn" type="submit" class="cmd-btn"><span>✓</span><span>Confirm</span></button>
          </div>
        </form>
        <div class="account-footer">
          <span class="account-question">Didn't receive a code?</span>
          <button id="resendCodeBtn" type="button" class="signup-link-btn">Resend code</button>
        </div>
      </section>

      <!-- PAGE 3: WORKSPACE -->
      <section id="page-workspace" class="stack-page workspace-page" data-index="3" aria-label="Project Workspace">
        <div class="tanjona2-toolbar">
          <button id="tanjona2ProjectBtn" type="button" class="tanjona2-nav-btn active">Project</button>
          <button id="tanjona2WebServiceBtn" type="button" class="tanjona2-nav-btn">Web service</button>
          <button id="tanjona2DeploysBtn" type="button" class="tanjona2-nav-btn">Deploys</button>
        </div>

        <!-- TAB 1: PROJECT -->
        <div id="projectPanel" class="tanjona2-browser">
          <h2 class="tanjona2-heading">Overview</h2>
          <button id="createProjectBtn" type="button" class="tanjona2-create-btn">+ Create a new project</button>
          <form id="createProjectForm" class="tanjona2-create-form" style="display: none;">
            <div id="workspaceFeedback" class="feedback-msg" role="alert"></div>
            <input id="newProjectName" type="text" class="tanjona2-input" placeholder="Enter project name" maxlength="80" required />
            <div style="display: flex; gap: 8px; justify-content: flex-end;">
              <button id="cancelCreateBtn" type="button" class="env-small-btn">Cancel</button>
              <button id="saveProjectBtn" type="submit" class="env-small-btn primary">Create</button>
            </div>
          </form>
          <h3 class="tanjona2-heading">List of project</h3>
          <div id="projectListContainer" class="tanjona2-project-list"></div>
        </div>

        <!-- TAB 2A: REPO SELECT -->
        <div id="webServicePanel" class="tanjona4-browser" style="display: none;">
          <div id="webServiceFeedback" class="feedback-msg" role="alert"></div>
          <div class="ws-split-grid">
            <div class="ws-col ws-col-left">
              <div style="display:flex;"><button id="wsGithubBtn" type="button" class="ws-provider-tab">GitHub</button></div>
              <div class="ws-input-box">
                <input id="wsSearchInput" type="search" class="ws-input-field" placeholder="Search GitHub user/repo" aria-label="Search GitHub" />
              </div>
              <div id="wsSearchResults" class="ws-search-results"></div>
            </div>
            <form id="wsConnectForm" class="ws-col ws-col-right" novalidate>
              <div style="display:flex;"><button id="wsPublicRepoBtn" type="button" class="ws-provider-tab">Public Git repository</button></div>
              <p class="deploy-subtext" style="margin:0;">Paste a GitHub URL or owner/repo (e.g. https://github.com/user/repo)</p>
              <div class="ws-input-box">
                <input id="wsRepoUrlInput" type="text" class="ws-input-field" placeholder="https://github.com/example/my-app or user/repo" aria-label="Public Git repository URL" />
              </div>
              <div class="ws-connect-row">
                <button id="wsConnectBtn" type="submit" class="ws-connect-btn" disabled>Connect →</button>
              </div>
            </form>
          </div>
        </div>

        <!-- TAB 2B: NEW WEB SERVICE -->
        <div id="newWebServicePanel" class="tanjona5-browser" style="display: none;">
          <div class="render-top-header">
            <h2 style="margin:0;">New Web Service</h2>
            <button id="wsBackToRepoBtn" type="button" class="env-small-btn">← Change repository</button>
          </div>
          <div id="newWebServiceFeedback" class="feedback-msg" role="alert"></div>
          <div style="padding:10px 14px;background:#f8fafc;border:1px solid #cbd5e1;border-radius:8px;font-size:0.9rem;">
            <strong>Git Repository:</strong> <span id="retainedRepoUrlText" class="mono"></span>
          </div>
          <form id="newWebServiceForm" class="deploy-form" novalidate style="display:flex;flex-direction:column;gap:14px;">
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsServiceNameInput" class="deploy-label">Name</label>
                <input id="wsServiceNameInput" type="text" class="deploy-input" placeholder="nomsaisiparutilisateur" maxlength="60" required />
                <div class="deploy-url-preview">
                  <div>Primary Domain (without onrender): <strong id="wsServiceUrlPreview"></strong></div>
                  <div>Local Alias: <strong id="wsLocalhostUrlPreview"></strong></div>
                </div>
              </div>
              <div class="deploy-field">
                <label for="wsCustomDomainInput" class="deploy-label">Custom Domain(s)</label>
                <input id="wsCustomDomainInput" type="text" class="deploy-input" placeholder="https://nomsaisiparutilisateur.com/" maxlength="200" />
                <span class="deploy-subtext">Automatically uses <strong>https://&lt;name&gt;.com/</strong> without .onrender.com.</span>
              </div>
            </div>
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsLanguageSelect" class="deploy-label">Language</label>
                <select id="wsLanguageSelect" class="deploy-select">
                  <option value="Auto" selected>Auto-detect (Python main.py / Static HTML)</option>
                  <option value="Python 3">Python 3</option>
                  <option value="Static HTML">Static HTML / JS / CSS</option>
                  <option value="Node">Node</option>
                </select>
              </div>
              <div class="deploy-field">
                <label for="wsBranchInput" class="deploy-label">Branch</label>
                <input id="wsBranchInput" type="text" class="deploy-input" value="main" required />
              </div>
            </div>
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsRootDirInput" class="deploy-label">Root Directory</label>
                <input id="wsRootDirInput" type="text" class="deploy-input" value="./" />
              </div>
              <div class="deploy-field">
                <label for="wsHealthCheckInput" class="deploy-label">Health Check Path</label>
                <input id="wsHealthCheckInput" type="text" class="deploy-input" value="/" />
              </div>
            </div>
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsRegionSelect" class="deploy-label">Region</label>
                <select id="wsRegionSelect" class="deploy-select">
                  <option value="Oregon" selected>Oregon (US West)</option>
                  <option value="Frankfurt">Frankfurt (EU Central)</option>
                  <option value="Virginia">Virginia (US East)</option>
                  <option value="Singapore">Singapore</option>
                </select>
              </div>
              <div class="deploy-field">
                <label for="wsAutoDeploySelect" class="deploy-label">Auto-Deploy</label>
                <select id="wsAutoDeploySelect" class="deploy-select">
                  <option value="Yes" selected>Yes — On Commit</option>
                  <option value="No">No — Manual only</option>
                </select>
              </div>
            </div>
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsBuildCmdInput" class="deploy-label">Build Command</label>
                <input id="wsBuildCmdInput" type="text" class="deploy-input" value="pip install -r requirements.txt" />
              </div>
              <div class="deploy-field">
                <label for="wsStartCmdInput" class="deploy-label">Start Command</label>
                <input id="wsStartCmdInput" type="text" class="deploy-input" value="gunicorn main:app" />
              </div>
            </div>
            <div class="deploy-field">
              <span class="deploy-label">Instance Type</span>
              <div class="instance-free-card">
                <div>
                  <strong>Free — Forever (24h/24 Always On)</strong>
                  <div class="deploy-subtext">$0/month · Zero sleep timeout · Continuous keep-alive &amp; health checks</div>
                </div>
                <span class="instance-free-badge">Free · Forever</span>
              </div>
              <input id="wsInstanceTypeInput" type="hidden" value="Free" />
            </div>
            <div style="padding:14px;background:#f8fafc;border:1px solid #cbd5e1;border-radius:8px;display:flex;flex-direction:column;gap:10px;">
              <div style="display:flex;flex-wrap:wrap;justify-content:space-between;gap:8px;align-items:center;">
                <span class="deploy-label">Environment Variables</span>
                <div style="display:flex;gap:8px;">
                  <button id="wsGenerateSecretBtn" type="button" class="env-small-btn">Generate FLASK_SECRET_KEY</button>
                  <button id="wsAddEnvBtn" type="button" class="env-small-btn">+ Add Variable</button>
                </div>
              </div>
              <div id="wsEnvRows" class="env-rows"></div>
            </div>
            <div style="display:flex;justify-content:flex-end;gap:10px;">
              <button id="wsCancelDeployBtn" type="button" class="env-small-btn">Cancel</button>
              <button id="wsDeployBtn" type="submit" class="deploy-submit-btn">Create Web Service</button>
            </div>
          </form>
        </div>

        <!-- TAB 3: RENDER-STYLE DASHBOARD (/web/srv-.../deploys) -->
        <div id="deploysPanel" class="deploys-browser" style="display: none;">
          <div class="render-top-header">
            <div class="render-breadcrumb">
              <span>Web Services</span>
              <span>/</span>
              <strong id="detailServiceName">Service</strong>
              <span id="detailSrvId" class="render-srv-id"></span>
            </div>
            <div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;">
              <div id="manualDeployDropdown" class="manual-deploy-wrap">
                <button id="manualDeployBtn" type="button" class="manual-deploy-btn">Manual Deploy ▾</button>
                <div id="manualDeployMenu" class="manual-deploy-menu">
                  <button id="mdLatestBtn" type="button" class="manual-deploy-option">Deploy latest commit</button>
                  <button id="mdClearCacheBtn" type="button" class="manual-deploy-option">Clear build cache &amp; deploy</button>
                  <button id="mdSpecificCommitBtn" type="button" class="manual-deploy-option">Deploy specific commit SHA...</button>
                </div>
              </div>
              <button id="deploysNewBtn" type="button" class="env-small-btn primary">+ New Web Service</button>
            </div>
          </div>

          <div id="deploysFeedback" class="feedback-msg" role="alert"></div>

          <div id="deploysEmptyState" style="display:none;text-align:center;padding:40px 16px;color:#475569;">
            <p style="margin:0 0 12px 0;">No web services deployed yet.</p>
            <button id="deploysEmptyConnectBtn" type="button" class="deploy-submit-btn">Connect a GitHub repository</button>
          </div>

          <div id="deploysLayout" class="render-dashboard-grid" style="display:none;">
            <aside class="render-left-rail">
              <div class="deploy-subtext" style="font-weight:700;text-transform:uppercase;">Your Services</div>
              <div id="deploysSidebar" class="render-service-switcher"></div>
              <nav class="render-nav-menu" aria-label="Service Sections">
                <button type="button" class="render-nav-item active" data-section="deploys">Deploys</button>
                <button type="button" class="render-nav-item" data-section="events">Events</button>
                <button type="button" class="render-nav-item" data-section="logs">Logs</button>
                <button type="button" class="render-nav-item" data-section="environment">Environment</button>
                <button type="button" class="render-nav-item" data-section="files">Repo Files &amp; Live App</button>
                <button type="button" class="render-nav-item" data-section="settings">Settings</button>
              </nav>
            </aside>

            <div class="render-main-pane">
              <div class="render-status-strip">
                <div style="display:flex;flex-direction:column;gap:4px;">
                  <div class="meta-line">
                    <span id="detailStatusText" class="status-text-live">Live · Free Forever (24h/24)</span>
                    <span>·</span>
                    <span id="detailRuntimeTag"></span>
                  </div>
                  <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;">
                    <a id="detailComUrl" class="ws-service-link" href="#" target="_blank" rel="noopener noreferrer"></a>
                    <button id="detailCopyComBtn" type="button" class="env-small-btn" style="min-height:28px;padding:2px 8px;font-size:0.76rem;">Copy URL</button>
                    <a id="detailOpenLiveBtn" class="env-small-btn primary" style="min-height:28px;padding:2px 10px;font-size:0.76rem;" href="#" target="_blank" rel="noopener noreferrer">Open Live App ↗</a>
                    <button id="detailTogglePreviewBtn" type="button" class="env-small-btn" style="min-height:28px;padding:2px 10px;font-size:0.76rem;">Inline Preview</button>
                  </div>
                </div>
                <button id="detailSuspendBtn" type="button" class="env-small-btn">Suspend</button>
              </div>

              <div id="detailPreviewWrap" class="live-preview-shell" style="display:none;">
                <div class="live-preview-bar">
                  <div class="preview-address-bar"><span id="detailPreviewAddressText">https://example.com/</span></div>
                  <div style="display:flex;gap:6px;">
                    <button id="detailReloadPreviewBtn" type="button" class="env-small-btn">↻ Reload</button>
                    <button id="detailFullscreenPreviewBtn" type="button" class="env-small-btn">⛶ Fullscreen</button>
                    <button id="detailClosePreviewBtn" type="button" class="env-small-btn">✕ Close</button>
                  </div>
                </div>
                <iframe id="detailLiveFrame" class="live-preview-frame" title="Live Service Interface"></iframe>
              </div>

              <!-- SECTION: DEPLOYS -->
              <div id="section-deploys" class="render-card">
                <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;">
                  <strong style="font-size:1rem;">Deploy History</strong>
                  <span id="detailKeepaliveNote" class="deploy-subtext"></span>
                </div>
                <div style="overflow-x:auto;">
                  <table class="render-table">
                    <thead>
                      <tr><th>Status</th><th>Trigger &amp; Commit</th><th>Duration</th><th>Created</th><th>Action</th></tr>
                    </thead>
                    <tbody id="detailDeployHistory"></tbody>
                  </table>
                </div>
              </div>

              <!-- SECTION: EVENTS -->
              <div id="section-events" class="render-card" style="display:none;">
                <strong style="font-size:1rem;">Service Events</strong>
                <div id="detailEventsList" style="display:flex;flex-direction:column;gap:8px;"></div>
              </div>

              <!-- SECTION: LOGS -->
              <div id="section-logs" class="render-card" style="display:none;">
                <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;">
                  <strong style="font-size:1rem;">Build &amp; Live Runtime Logs (main.py stdout/stderr)</strong>
                  <div style="display:flex;gap:8px;">
                    <input id="detailLogFilter" type="search" class="deploy-input" style="min-height:34px;width:210px;font-size:0.84rem;" placeholder="Filter logs..." />
                    <button id="detailRefreshLogsBtn" type="button" class="env-small-btn">Refresh Logs</button>
                  </div>
                </div>
                <pre id="detailLogsBox" class="deploy-logs-box"></pre>
              </div>

              <!-- SECTION: ENVIRONMENT -->
              <div id="section-environment" class="render-card" style="display:none;">
                <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;">
                  <div>
                    <strong style="font-size:1rem;">Environment Variables</strong>
                    <div class="deploy-subtext">Injected into main.py os.environ on every request and build.</div>
                  </div>
                  <div style="display:flex;gap:8px;">
                    <button id="detailBulkEnvBtn" type="button" class="env-small-btn">Add from .env</button>
                    <button id="detailAddEnvBtn" type="button" class="env-small-btn">+ Add Env Var</button>
                  </div>
                </div>
                <div id="detailBulkEnvBox" style="display:none;flex-direction:column;gap:8px;">
                  <textarea id="detailBulkEnvTextarea" class="deploy-textarea" placeholder="KEY=VALUE&#10;SMTP_USER=you@gmail.com"></textarea>
                  <div style="display:flex;justify-content:flex-end;gap:8px;">
                    <button id="detailBulkEnvApplyBtn" type="button" class="env-small-btn primary">Parse &amp; Add</button>
                  </div>
                </div>
                <div id="detailEnvRows" class="env-rows"></div>
                <div style="display:flex;justify-content:flex-end;">
                  <button id="detailSaveEnvBtn" type="button" class="env-small-btn primary">Save Environment &amp; Redeploy</button>
                </div>
              </div>

              <!-- SECTION: REPO FILES & LIVE APP -->
              <div id="section-files" class="render-card" style="display:none;">
                <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;">
                  <div>
                    <strong style="font-size:1rem;">GitHub Repository Files (<span id="detailFileCount">0</span>)</strong>
                    <div id="detailRepoMeta" class="deploy-subtext"></div>
                  </div>
                  <button id="detailSyncBtn" type="button" class="env-small-btn primary">Sync GitHub Files</button>
                </div>
                <input id="detailFileSearch" type="search" class="deploy-input" style="min-height:36px;font-size:0.85rem;" placeholder="Filter repository files..." />
                <div class="repo-files-grid">
                  <div id="detailFileList" class="repo-file-list"></div>
                  <pre id="detailFileViewer" class="repo-code-viewer">Select a file from the repository to inspect its contents.</pre>
                </div>
              </div>

              <!-- SECTION: SETTINGS -->
              <div id="section-settings" class="render-card" style="display:none;">
                <strong style="font-size:1rem;">Custom Domains &amp; Service Settings</strong>
                <div class="deploy-grid-2">
                  <div class="deploy-field">
                    <label for="detailCustomDomainInput" class="deploy-label">Custom Domain (https://&lt;name&gt;.com/ without .onrender.com)</label>
                    <div style="display:flex;gap:8px;">
                      <input id="detailCustomDomainInput" type="text" class="deploy-input" />
                      <button id="detailSaveDomainBtn" type="button" class="env-small-btn primary">Save</button>
                    </div>
                    <div id="detailDomainDnsNote" class="deploy-subtext"></div>
                  </div>
                  <div class="deploy-field">
                    <span class="deploy-label">Direct Routes</span>
                    <div class="deploy-subtext">Localhost Alias: <a id="detailLocalhostAliasUrl" class="ws-service-link" href="#" target="_blank"></a></div>
                    <div class="deploy-subtext">Server Path: <a id="detailLiveUrl" class="ws-service-link" href="#" target="_blank"></a></div>
                  </div>
                </div>
                <details>
                  <summary style="font-size:0.84rem;font-weight:700;color:#4353ff;cursor:pointer;">DNS / Caddy HTTPS / Hosts config for https://&lt;name&gt;.com/</summary>
                  <pre id="detailDnsSetupPre" class="repo-code-viewer" style="margin-top:8px;"></pre>
                </details>
                <div class="deploy-grid-2">
                  <div class="deploy-field"><label for="detailBranchInput" class="deploy-label">Branch</label><input id="detailBranchInput" type="text" class="deploy-input" /></div>
                  <div class="deploy-field"><label for="detailRootDirInput" class="deploy-label">Root Directory</label><input id="detailRootDirInput" type="text" class="deploy-input" /></div>
                  <div class="deploy-field"><label for="detailBuildCmdInput" class="deploy-label">Build Command</label><input id="detailBuildCmdInput" type="text" class="deploy-input" /></div>
                  <div class="deploy-field"><label for="detailStartCmdInput" class="deploy-label">Start Command</label><input id="detailStartCmdInput" type="text" class="deploy-input" /></div>
                  <div class="deploy-field"><label for="detailHealthPathInput" class="deploy-label">Health Check Path</label><input id="detailHealthPathInput" type="text" class="deploy-input" /></div>
                  <div class="deploy-field"><label for="detailAutoDeploySelect" class="deploy-label">Auto-Deploy</label><select id="detailAutoDeploySelect" class="deploy-select"><option value="Yes">Yes</option><option value="No">No</option></select></div>
                </div>
                <div id="detailWebhookNote" class="deploy-subtext mono"></div>
                <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;padding-top:8px;border-top:1px solid #e2e8f0;">
                  <button id="detailDeleteBtn" type="button" class="tanjona2-delete-btn">Delete Web Service</button>
                  <button id="detailSaveSettingsBtn" type="button" class="env-small-btn primary">Save Changes &amp; Redeploy</button>
                </div>
              </div>
            </div>
          </div>
        </div>
      </section>
    </main>
  </div>

  <script>
    class WebStackedWidget {
      constructor(containerId) {
        this.container = document.getElementById(containerId);
        this.pages = Array.from(this.container.querySelectorAll(".stack-page"));
        this.currentIndex = 0;
      }
      setCurrentIndex(index) {
        const safeIndex = Math.max(0, Math.min(index, this.pages.length - 1));
        this.currentIndex = safeIndex;
        this.pages.forEach((page, i) => page.classList.toggle("active", i === safeIndex));
        document.getElementById("pushButton").style.visibility = safeIndex === 0 ? "hidden" : "visible";
      }
    }

    const PAGE_PATHS = { 0: "/login", 1: "/signup", 2: "/verify", 3: "/workspace" };
    const TAB_PATHS = { project: "/workspace", web_service: "/web-service", deploys: "/deploys" };

    const stackedEl = document.getElementById("stackedWidget");
    const initialPage = Number(stackedEl.dataset.initialPage || "0");
    let workspaceTab = stackedEl.dataset.initialTab || "project";
    let activeRenderSection = stackedEl.dataset.initialSection || "deploys";
    let initialSrvParam = stackedEl.dataset.initialSrv || "";

    let pendingVerifyEmail = "";
    let customDomainEditedManually = false;
    let webServiceStep = "select_repo";
    let selectedProvider = "Public Git repository";
    let retainedRepoUrl = "";
    let retainedBranch = "";
    let userProjects = [];
    let selectedDeployId = null;
    let loadedFilesForServiceId = null;
    let currentRepoFiles = [];
    let selectedFilePath = "";
    let githubSearchTimer = null;

    function syncBrowserUrl(pageIndex, tabName, useReplace = false) {
      try {
        let target = pageIndex === 3 ? (TAB_PATHS[tabName] || "/workspace") : (PAGE_PATHS[pageIndex] || "/");
        if (pageIndex === 3 && tabName === "deploys" && selectedDeployId) {
          const svc = userProjects.find((p) => p.id === selectedDeployId);
          if (svc && svc.service_uid) {
            target = `/web/${svc.service_uid}/${activeRenderSection}`;
          }
        }
        if (window.location.pathname !== target) {
          if (useReplace) window.history.replaceState({ pageIndex, tabName, activeRenderSection }, "", target);
          else window.history.pushState({ pageIndex, tabName, activeRenderSection }, "", target);
        }
      } catch (e) {}
    }

    class SyncedStackedWidget extends WebStackedWidget {
      setCurrentIndex(index, skipUrlSync = false) {
        super.setCurrentIndex(index);
        if (!skipUrlSync) syncBrowserUrl(this.currentIndex, workspaceTab, false);
      }
    }

    const stackedWidget = new SyncedStackedWidget("stackedWidget");
    stackedWidget.setCurrentIndex(initialPage, true);

    function switchWorkspaceTab(tabName, skipUrlSync = false) {
      workspaceTab = tabName || "project";
      if (tabName === "web_service") webServiceStep = "select_repo";
      renderWorkspace(skipUrlSync);
    }

    function switchRenderSection(sectionName, skipUrlSync = false) {
      activeRenderSection = sectionName || "deploys";
      document.querySelectorAll(".render-nav-item").forEach((btn) => {
        btn.classList.toggle("active", btn.dataset.section === activeRenderSection);
      });
      ["deploys", "events", "logs", "environment", "files", "settings"].forEach((sec) => {
        const el = document.getElementById(`section-${sec}`);
        if (el) el.style.display = sec === activeRenderSection ? "flex" : "none";
      });
      if (!skipUrlSync && stackedWidget.currentIndex === 3 && workspaceTab === "deploys") {
        syncBrowserUrl(3, "deploys", false);
      }
      if (selectedDeployId && activeRenderSection === "logs") loadServiceLogs(selectedDeployId);
      if (selectedDeployId && activeRenderSection === "events") loadServiceEvents(selectedDeployId);
    }

    window.addEventListener("popstate", () => {
      const p = window.location.pathname || "/";
      if (p === "/signup") stackedWidget.setCurrentIndex(1, true);
      else if (p === "/verify") stackedWidget.setCurrentIndex(2, true);
      else if (p === "/login") stackedWidget.setCurrentIndex(0, true);
      else if (p.startsWith("/web/")) {
        const parts = p.split("/").filter(Boolean);
        stackedWidget.setCurrentIndex(3, true);
        if (parts[2]) activeRenderSection = parts[2];
        switchWorkspaceTab("deploys", true);
        switchRenderSection(activeRenderSection, true);
      } else if (p === "/web-service" || p === "/deploys" || p === "/workspace" || p === "/projects") {
        stackedWidget.setCurrentIndex(3, true);
        const t = p === "/web-service" ? "web_service" : (p === "/deploys" ? "deploys" : "project");
        switchWorkspaceTab(t, true);
      }
    });

    const accountMenuBtn = document.getElementById("accountMenuBtn");
    const accountPopover = document.getElementById("accountPopover");
    function closeAccountMenu() { accountPopover.classList.remove("open"); accountMenuBtn.setAttribute("aria-expanded", "false"); }
    accountMenuBtn.addEventListener("click", (e) => {
      e.stopPropagation();
      const willOpen = !accountPopover.classList.contains("open");
      accountPopover.classList.toggle("open", willOpen);
      accountMenuBtn.setAttribute("aria-expanded", String(willOpen));
    });
    document.addEventListener("click", (e) => {
      if (!accountPopover.contains(e.target) && !accountMenuBtn.contains(e.target)) closeAccountMenu();
      const mdMenu = document.getElementById("manualDeployMenu");
      const mdWrap = document.getElementById("manualDeployDropdown");
      if (mdMenu && mdWrap && !mdWrap.contains(e.target)) mdMenu.classList.remove("open");
    });

    function showFeedback(elId, message, isError) {
      const box = document.getElementById(elId);
      box.textContent = message;
      box.className = "feedback-msg " + (isError ? "error" : "success");
    }
    function clearFeedback(elId) {
      const box = document.getElementById(elId);
      box.textContent = "";
      box.className = "feedback-msg";
    }
    function validatePasswordRules(password) {
      const letters = (password.match(/[A-Za-z]/g) || []).length;
      const digits = (password.match(/[0-9]/g) || []).length;
      return { valid: password.length >= 5 && letters >= 4 && digits >= 1, letters, digits, length: password.length };
    }
    function updateAccountUI(email, username) {
      const cleanEmail = (email || "").trim();
      const cleanName = (username || "").trim();
      const isSignedIn = Boolean(cleanEmail);
      const initial = isSignedIn ? cleanEmail[0].toUpperCase() : "?";
      document.getElementById("topAvatar").textContent = initial;
      document.getElementById("popoverAvatar").textContent = initial;
      document.getElementById("topAvatar").classList.toggle("signed-in", isSignedIn);
      document.getElementById("popoverAvatar").classList.toggle("signed-in", isSignedIn);
      document.getElementById("topEmail").textContent = isSignedIn ? cleanEmail : "No account";
      document.getElementById("popoverName").textContent = isSignedIn ? (cleanName ? `Hi, ${cleanName}!` : "Signed in") : "No account";
      document.getElementById("popoverEmail").textContent = isSignedIn ? cleanEmail : "Not signed in";
      document.getElementById("popoverSignedOutActions").style.display = isSignedIn ? "none" : "flex";
      document.getElementById("popoverSignedInActions").style.display = isSignedIn ? "flex" : "none";
    }

    function normalizeRepoInput(value) {
      const raw = (value || "").trim();
      if (!raw) return "";
      if (/^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(raw)) return `https://github.com/${raw}`;
      if (/^github\.com\//i.test(raw)) return `https://${raw}`;
      return raw;
    }
    function isValidRepoUrl(value) {
      try {
        const parsed = new URL(normalizeRepoInput(value));
        return (parsed.protocol === "https:" || parsed.protocol === "http:") && Boolean(parsed.hostname);
      } catch { return false; }
    }
    function slugifyServiceName(raw) {
      const cleaned = (raw || "").toLowerCase().replace(/[^a-z0-9-]+/g, "-").replace(/-+/g, "-").replace(/^-+|-+$/g, "");
      return cleaned || "web-service";
    }
    function extractRepoSlug(repoUrl) {
      try {
        const parsed = new URL(normalizeRepoInput(repoUrl));
        const parts = parsed.pathname.replace(/^\/+|\/+$/g, "").split("/").filter(Boolean);
        let raw = parts.length >= 2 ? parts[1] : (parts[0] || parsed.hostname);
        return slugifyServiceName(raw.replace(/\.git$/i, ""));
      } catch { return "web-service"; }
    }
    function parsePrimaryDomain(rawDomains, fallbackSlug) {
      const parts = (rawDomains || "")
        .split(/[\s,;]+/)
        .map((d) => d.trim().toLowerCase().replace(/^https?:\/\//, "").split("/")[0].split(":")[0])
        .filter((d) => d && !d.endsWith(".onrender.com"))
        .map((d) => (d.includes(".") || d === "localhost" ? d : `${d}.com`));
      return parts[0] || `${fallbackSlug}.com`;
    }
    function buildLocalhostAlias(domain, fallbackSlug) {
      const clean = (domain || "").toLowerCase().replace(/^www\./, "");
      const base = clean.includes(".") ? clean.split(".")[0] : (clean || fallbackSlug);
      const portPart = window.location.port ? `:${window.location.port}` : "";
      return `${window.location.protocol}//${base}.localhost${portPart}/`;
    }
    function updateServiceUrlPreview() {
      const slug = slugifyServiceName(document.getElementById("wsServiceNameInput").value);
      if (!customDomainEditedManually) document.getElementById("wsCustomDomainInput").value = `${slug}.com`;
      const primaryDomain = parsePrimaryDomain(document.getElementById("wsCustomDomainInput").value, slug);
      document.getElementById("wsServiceUrlPreview").textContent = `https://${primaryDomain}/`;
      document.getElementById("wsLocalhostUrlPreview").textContent = `${buildLocalhostAlias(primaryDomain, slug)}  (server route: ${window.location.origin}/${slug}/)`;
    }

    function addEnvRowTo(containerId, key = "", value = "", placeholder = "Value") {
      const container = document.getElementById(containerId);
      const row = document.createElement("div");
      row.className = "env-row";
      const kInput = document.createElement("input");
      kInput.type = "text"; kInput.className = "deploy-input env-key-input"; kInput.placeholder = "KEY"; kInput.value = key;
      const vInput = document.createElement("input");
      vInput.type = key === "SMTP_PASS" || key === "FLASK_SECRET_KEY" ? "password" : "text";
      vInput.className = "deploy-input env-val-input"; vInput.placeholder = placeholder; vInput.value = value;
      const rmBtn = document.createElement("button");
      rmBtn.type = "button"; rmBtn.className = "env-remove-btn"; rmBtn.textContent = "Remove";
      rmBtn.addEventListener("click", () => row.remove());
      row.appendChild(kInput); row.appendChild(vInput); row.appendChild(rmBtn);
      container.appendChild(row);
    }

    function resetNewWebServiceForm(repoUrl, defaultBranch = "main") {
      const normalizedUrl = normalizeRepoInput(repoUrl);
      retainedRepoUrl = normalizedUrl;
      retainedBranch = defaultBranch || "main";
      document.getElementById("retainedRepoUrlText").textContent = normalizedUrl;
      const defaultSlug = extractRepoSlug(normalizedUrl);
      customDomainEditedManually = false;
      document.getElementById("wsServiceNameInput").value = defaultSlug;
      document.getElementById("wsCustomDomainInput").value = `${defaultSlug}.com`;
      document.getElementById("wsBranchInput").value = retainedBranch;
      updateServiceUrlPreview();
      document.getElementById("wsEnvRows").innerHTML = "";
      addEnvRowTo("wsEnvRows", "FLASK_SECRET_KEY", "", "Random secret key");
      clearFeedback("newWebServiceFeedback");
    }

    function updateWsConnectButton() {
      const ready = isValidRepoUrl(document.getElementById("wsRepoUrlInput").value.trim());
      const btn = document.getElementById("wsConnectBtn");
      btn.disabled = !ready;
      btn.classList.toggle("ready", ready);
    }

    async function searchGithubRepositories(query) {
      const box = document.getElementById("wsSearchResults");
      const q = (query || "").trim();
      if (!q) { box.innerHTML = ""; return; }
      box.innerHTML = `<div class="deploy-subtext">Searching GitHub for "${q}"...</div>`;
      try {
        const res = await fetch(`/api/github/search?q=${encodeURIComponent(q)}`);
        const data = await res.json();
        box.innerHTML = "";
        if (!res.ok || !data.ok) { box.textContent = data.error || "GitHub search unavailable."; return; }
        (data.repos || []).forEach((repo) => {
          const btn = document.createElement("button");
          btn.type = "button"; btn.className = "ws-search-item";
          btn.innerHTML = `<strong style="font-size:0.88rem;"></strong><span class="deploy-subtext"></span>`;
          btn.querySelector("strong").textContent = `${repo.full_name} (${repo.default_branch || "main"})`;
          btn.querySelector("span").textContent = repo.description || repo.html_url;
          btn.addEventListener("click", () => {
            selectedProvider = "GitHub";
            document.getElementById("wsRepoUrlInput").value = repo.html_url;
            updateWsConnectButton();
            resetNewWebServiceForm(repo.html_url, repo.default_branch || "main");
            webServiceStep = "configure";
            renderWorkspace();
          });
          box.appendChild(btn);
        });
      } catch { box.textContent = "Unable to reach GitHub search API."; }
    }

    async function loadRepoFileContent(serviceId, filePath) {
      selectedFilePath = filePath;
      renderRepoFileList();
      const viewer = document.getElementById("detailFileViewer");
      viewer.textContent = `Loading ${filePath}...`;
      const res = await fetch(`/api/projects/${serviceId}/file?path=${encodeURIComponent(filePath)}`);
      const data = await res.json();
      viewer.textContent = (res.ok && data.ok) ? data.content : (data.error || "Unable to read file.");
    }

    function renderRepoFileList() {
      const listEl = document.getElementById("detailFileList");
      const filterText = (document.getElementById("detailFileSearch").value || "").trim().toLowerCase();
      listEl.innerHTML = "";
      const filtered = currentRepoFiles.filter((f) => f.toLowerCase().includes(filterText));
      document.getElementById("detailFileCount").textContent = String(currentRepoFiles.length);
      filtered.forEach((filePath) => {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "repo-file-btn" + (filePath === selectedFilePath ? " active" : "");
        btn.textContent = filePath;
        btn.addEventListener("click", () => selectedDeployId && loadRepoFileContent(selectedDeployId, filePath));
        listEl.appendChild(btn);
      });
    }

    async function loadRepoFilesForService(serviceId) {
      loadedFilesForServiceId = serviceId;
      const res = await fetch(`/api/projects/${serviceId}/files`);
      const data = await res.json();
      currentRepoFiles = (res.ok && data.ok) ? (data.files || []) : [];
      renderRepoFileList();
      const preferred = currentRepoFiles.find((f) => f.toLowerCase() === "main.py") ||
                        currentRepoFiles.find((f) => f.toLowerCase() === "app.py") ||
                        currentRepoFiles.find((f) => f.toLowerCase() === "index.html") ||
                        currentRepoFiles[0];
      if (preferred) loadRepoFileContent(serviceId, preferred);
    }

    async function loadDeployHistory(serviceId) {
      const tbody = document.getElementById("detailDeployHistory");
      tbody.innerHTML = '<tr><td colspan="5" class="deploy-subtext">Loading deploys...</td></tr>';
      const res = await fetch(`/api/projects/${serviceId}/deploys`);
      const data = await res.json();
      tbody.innerHTML = "";
      const items = data.deploys || [];
      if (!items.length) {
        tbody.innerHTML = '<tr><td colspan="5" class="deploy-subtext">No deploys yet.</td></tr>';
        return;
      }
      items.forEach((ev, idx) => {
        const tr = document.createElement("tr");
        const sha = ev.commit_sha ? ev.commit_sha.slice(0, 7) : "HEAD";
        tr.innerHTML = `
          <td><strong style="color:${ev.status === 'Live' ? '#15803d' : '#b91c1c'}">${ev.status}</strong></td>
          <td><div>${ev.trigger_type}</div><div class="deploy-subtext mono">${ev.branch}@${sha}</div></td>
          <td class="mono">${ev.duration_sec}s</td>
          <td class="deploy-subtext mono">${ev.created_at}</td>
          <td></td>
        `;
        const actionCell = tr.lastElementChild;
        if (idx > 0 && ev.status === "Live") {
          const rbBtn = document.createElement("button");
          rbBtn.type = "button";
          rbBtn.className = "env-small-btn";
          rbBtn.textContent = "Rollback";
          rbBtn.addEventListener("click", () => rollbackToDeploy(ev.id));
          actionCell.appendChild(rbBtn);
        } else if (idx === 0) {
          const curSpan = document.createElement("span");
          curSpan.className = "deploy-subtext";
          curSpan.textContent = "Active";
          actionCell.appendChild(curSpan);
        }
        tbody.appendChild(tr);
      });
    }

    async function loadServiceEvents(serviceId) {
      const box = document.getElementById("detailEventsList");
      box.innerHTML = '<div class="deploy-subtext">Loading events...</div>';
      const res = await fetch(`/api/projects/${serviceId}/events`);
      const data = await res.json();
      box.innerHTML = "";
      (data.events || []).forEach((ev) => {
        const row = document.createElement("div");
        row.style.cssText = "display:flex;justify-content:space-between;gap:12px;padding:8px 10px;border-bottom:1px solid #f1f5f9;font-size:0.86rem;";
        row.innerHTML = `<span><strong>${ev.event_type}</strong> — ${ev.detail}</span><span class="deploy-subtext mono">${ev.created_at}</span>`;
        box.appendChild(row);
      });
    }

    async function loadServiceLogs(serviceId) {
      const res = await fetch(`/api/projects/${serviceId}/logs`);
      const data = await res.json();
      const logsBox = document.getElementById("detailLogsBox");
      const filter = (document.getElementById("detailLogFilter").value || "").trim().toLowerCase();
      if (res.ok && data.ok) {
        const allLines = (data.runtime_logs || []).map((l) => `[${l.ts}] [${l.level}] [${l.source}] ${l.text}`);
        const combined = [data.build_log || "", allLines.length ? "\n--- LIVE RUNTIME LOGS (main.py) ---\n" + allLines.join("\n") : ""].join("\n").trim();
        if (!filter) logsBox.textContent = combined;
        else logsBox.textContent = combined.split("\n").filter((ln) => ln.toLowerCase().includes(filter)).join("\n");
      }
    }

    async function checkCustomDomainStatus(serviceId) {
      const noteEl = document.getElementById("detailDomainDnsNote");
      const setupPre = document.getElementById("detailDnsSetupPre");
      const res = await fetch(`/api/projects/${serviceId}/domain-status`);
      const data = await res.json();
      if (res.ok && data.ok) {
        setupPre.textContent = data.setup_instructions || "";
        noteEl.textContent = (data.local_ready || data.public_ready)
          ? `Domain active: https://${data.primary_domain}/`
          : `Set DNS or hosts for https://${data.primary_domain}/ (or use .localhost / Server Path immediately).`;
      }
    }

    function updateDetailLinksUI(svc) {
      const slug = slugifyServiceName(svc.name);
      const primaryDomain = parsePrimaryDomain(svc.custom_domain || `${slug}.com`, slug);
      const comUrl = svc.service_url || `https://${primaryDomain}/`;
      const livePath = svc.root_live_path || `/${slug}/`;
      document.getElementById("detailCustomDomainInput").value = svc.custom_domain || `${slug}.com`;
      document.getElementById("detailComUrl").textContent = comUrl;
      document.getElementById("detailComUrl").href = comUrl;
      document.getElementById("detailPreviewAddressText").textContent = comUrl;
      document.getElementById("detailLocalhostAliasUrl").textContent = buildLocalhostAlias(primaryDomain, slug);
      document.getElementById("detailLocalhostAliasUrl").href = buildLocalhostAlias(primaryDomain, slug);
      document.getElementById("detailLiveUrl").textContent = `${window.location.origin}${livePath}`;
      document.getElementById("detailLiveUrl").href = livePath;
      document.getElementById("detailOpenLiveBtn").href = livePath;
    }

    function selectDeployService(svc, options = {}) {
      selectedDeployId = svc.id;
      document.getElementById("detailServiceName").textContent = svc.name;
      document.getElementById("detailSrvId").textContent = svc.service_uid || `srv-${svc.id}`;
      const isSuspended = (svc.service_status || "Live") === "Suspended";
      const statusEl = document.getElementById("detailStatusText");
      statusEl.textContent = isSuspended ? "Suspended" : "Live · Free Forever (24h/24)";
      statusEl.className = isSuspended ? "status-text-suspended" : "status-text-live";
      document.getElementById("detailSuspendBtn").textContent = isSuspended ? "Resume" : "Suspend";
      document.getElementById("detailRuntimeTag").textContent = `${svc.language || "Auto"} · ${svc.branch || "main"} · ${svc.region || "Oregon"}`;
      document.getElementById("detailKeepaliveNote").textContent = "Always On · Never Sleeps";
      updateDetailLinksUI(svc);
      document.getElementById("detailRepoMeta").textContent = `${svc.repo_url} (${svc.start_command || "gunicorn main:app"})`;
      document.getElementById("detailBranchInput").value = svc.branch || "main";
      document.getElementById("detailRootDirInput").value = svc.root_directory || "./";
      document.getElementById("detailBuildCmdInput").value = svc.build_command || "";
      document.getElementById("detailStartCmdInput").value = svc.start_command || "";
      document.getElementById("detailHealthPathInput").value = svc.health_check_path || "/";
      document.getElementById("detailAutoDeploySelect").value = svc.auto_deploy || "Yes";
      document.getElementById("detailWebhookNote").textContent = `GitHub Webhook: ${window.location.origin}/api/webhooks/github/${svc.id}`;

      const envBox = document.getElementById("detailEnvRows");
      envBox.innerHTML = "";
      (svc.env_vars || []).forEach((item) => addEnvRowTo("detailEnvRows", item.key, item.value));

      if (!options.keepPreview) {
        document.getElementById("detailPreviewWrap").style.display = "none";
        document.getElementById("detailLiveFrame").src = "about:blank";
        document.getElementById("detailTogglePreviewBtn").textContent = "Inline Preview";
      }

      renderDeploysSidebar();
      loadDeployHistory(svc.id);
      loadServiceLogs(svc.id);
      loadServiceEvents(svc.id);
      loadRepoFilesForService(svc.id);
      checkCustomDomainStatus(svc.id);
      if (stackedWidget.currentIndex === 3 && workspaceTab === "deploys") syncBrowserUrl(3, "deploys", false);
    }

    function renderDeploysSidebar() {
      const services = userProjects.filter((item) => item.kind === "web_service");
      const sidebar = document.getElementById("deploysSidebar");
      sidebar.innerHTML = "";
      services.forEach((svc) => {
        const card = document.createElement("button");
        card.type = "button";
        card.className = "deploy-list-card" + (svc.id === selectedDeployId ? " selected" : "");
        card.innerHTML = `<strong></strong><span class="mono" style="font-size:0.78rem;color:#4353ff;"></span><span style="font-size:0.75rem;color:#15803d;font-weight:600;"></span>`;
        card.children[0].textContent = svc.name;
        card.children[1].textContent = svc.service_url || `https://${slugifyServiceName(svc.name)}.com/`;
        card.children[2].textContent = `${svc.service_status || "Live"} · Free Forever`;
        card.addEventListener("click", () => selectDeployService(svc));
        sidebar.appendChild(card);
      });
    }

    function renderDeploysPanel() {
      const services = userProjects.filter((item) => item.kind === "web_service");
      const emptyBox = document.getElementById("deploysEmptyState");
      const layoutBox = document.getElementById("deploysLayout");
      if (!services.length) {
        emptyBox.style.display = "block"; layoutBox.style.display = "none";
        selectedDeployId = null; return;
      }
      emptyBox.style.display = "none"; layoutBox.style.display = "grid";
      let target = services.find((s) => s.id === selectedDeployId);
      if (!target && initialSrvParam) {
        target = services.find((s) => s.service_uid === initialSrvParam);
        initialSrvParam = "";
      }
      const current = target || services[0];
      if (!selectedDeployId || current.id !== selectedDeployId || loadedFilesForServiceId !== current.id) {
        selectDeployService(current);
      } else {
        renderDeploysSidebar();
      }
      switchRenderSection(activeRenderSection, true);
    }

    function renderWorkspace(skipUrlSync = false) {
      const isProject = workspaceTab === "project";
      const isWebService = workspaceTab === "web_service";
      const isDeploys = workspaceTab === "deploys";
      if (!skipUrlSync && stackedWidget.currentIndex === 3) syncBrowserUrl(3, workspaceTab);

      document.getElementById("tanjona2ProjectBtn").classList.toggle("active", isProject);
      document.getElementById("tanjona2WebServiceBtn").classList.toggle("active", isWebService);
      document.getElementById("tanjona2DeploysBtn").classList.toggle("active", isDeploys);

      document.getElementById("projectPanel").style.display = isProject ? "flex" : "none";
      document.getElementById("webServicePanel").style.display = (isWebService && webServiceStep === "select_repo") ? "flex" : "none";
      document.getElementById("newWebServicePanel").style.display = (isWebService && webServiceStep === "configure") ? "flex" : "none";
      document.getElementById("deploysPanel").style.display = isDeploys ? "flex" : "none";

      if (isDeploys) { renderDeploysPanel(); return; }
      if (!isProject) return;

      const container = document.getElementById("projectListContainer");
      container.innerHTML = "";
      const filtered = userProjects.filter((item) => item.kind === "project");
      if (!filtered.length) {
        container.innerHTML = '<p style="text-align:center;color:#475569;margin:0;">No projects created yet.</p>';
        return;
      }
      filtered.forEach((item) => {
        const row = document.createElement("div");
        row.className = "tanjona2-project-item";
        row.innerHTML = '<span style="font-weight:600;"></span><button type="button" class="tanjona2-delete-btn">Delete</button>';
        row.firstElementChild.textContent = item.name;
        row.lastElementChild.addEventListener("click", async () => {
          const res = await fetch(`/api/projects/${item.id}`, { method: "DELETE" });
          if (res.ok) { userProjects = userProjects.filter((p) => p.id !== item.id); renderWorkspace(); }
        });
        container.appendChild(row);
      });
    }

    async function loadProjects() {
      const res = await fetch("/api/projects");
      const data = await res.json();
      if (res.ok && data.ok) { userProjects = data.projects || []; renderWorkspace(true); }
    }

    async function triggerRedeploy(clearCache, commitSha = "") {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const res = await fetch(`/api/projects/${selectedDeployId}/redeploy`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ clear_cache: Boolean(clearCache), commit_sha: commitSha }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) showFeedback("deploysFeedback", data.error || "Deploy failed.", true);
      else if (data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
        showFeedback("deploysFeedback", `Live at ${data.project.service_url}`, false);
      }
    }

    async function rollbackToDeploy(deployId) {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const res = await fetch(`/api/projects/${selectedDeployId}/rollback/${deployId}`, { method: "POST" });
      const data = await res.json();
      if (!res.ok || !data.ok) showFeedback("deploysFeedback", data.error || "Rollback failed.", true);
      else if (data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
        showFeedback("deploysFeedback", "Rollback completed and live.", false);
      }
    }

    document.querySelectorAll(".render-nav-item").forEach((btn) => {
      btn.addEventListener("click", () => switchRenderSection(btn.dataset.section));
    });
    document.getElementById("manualDeployBtn").addEventListener("click", (e) => {
      e.stopPropagation();
      document.getElementById("manualDeployMenu").classList.toggle("open");
    });
    document.getElementById("mdLatestBtn").addEventListener("click", () => {
      document.getElementById("manualDeployMenu").classList.remove("open");
      triggerRedeploy(false);
    });
    document.getElementById("mdClearCacheBtn").addEventListener("click", () => {
      document.getElementById("manualDeployMenu").classList.remove("open");
      triggerRedeploy(true);
    });
    document.getElementById("mdSpecificCommitBtn").addEventListener("click", () => {
      document.getElementById("manualDeployMenu").classList.remove("open");
      const sha = window.prompt("Enter commit SHA or branch ref to deploy:");
      if (sha && sha.trim()) triggerRedeploy(false, sha.trim());
    });

    document.getElementById("tanjona2ProjectBtn").addEventListener("click", () => switchWorkspaceTab("project"));
    document.getElementById("tanjona2WebServiceBtn").addEventListener("click", () => switchWorkspaceTab("web_service"));
    document.getElementById("tanjona2DeploysBtn").addEventListener("click", () => switchWorkspaceTab("deploys"));
    document.getElementById("deploysNewBtn").addEventListener("click", () => switchWorkspaceTab("web_service"));
    document.getElementById("deploysEmptyConnectBtn").addEventListener("click", () => switchWorkspaceTab("web_service"));

    document.getElementById("wsSearchInput").addEventListener("input", (e) => {
      clearTimeout(githubSearchTimer);
      githubSearchTimer = setTimeout(() => searchGithubRepositories(e.target.value), 350);
    });
    document.getElementById("wsRepoUrlInput").addEventListener("input", () => { clearFeedback("webServiceFeedback"); updateWsConnectButton(); });
    document.getElementById("wsConnectForm").addEventListener("submit", (e) => {
      e.preventDefault();
      const repoUrl = normalizeRepoInput(document.getElementById("wsRepoUrlInput").value);
      if (!isValidRepoUrl(repoUrl)) { showFeedback("webServiceFeedback", "Invalid repository URL.", true); return; }
      resetNewWebServiceForm(repoUrl, "main");
      webServiceStep = "configure";
      renderWorkspace();
    });
    document.getElementById("wsBackToRepoBtn").addEventListener("click", () => { webServiceStep = "select_repo"; renderWorkspace(); });
    document.getElementById("wsCancelDeployBtn").addEventListener("click", () => { webServiceStep = "select_repo"; renderWorkspace(); });
    document.getElementById("wsServiceNameInput").addEventListener("input", updateServiceUrlPreview);
    document.getElementById("wsCustomDomainInput").addEventListener("input", () => {
      customDomainEditedManually = document.getElementById("wsCustomDomainInput").value.trim().length > 0;
      updateServiceUrlPreview();
    });
    document.getElementById("wsAddEnvBtn").addEventListener("click", () => addEnvRowTo("wsEnvRows"));
    document.getElementById("wsGenerateSecretBtn").addEventListener("click", () => {
      const b = new Uint8Array(24); window.crypto.getRandomValues(b);
      addEnvRowTo("wsEnvRows", "FLASK_SECRET_KEY", Array.from(b, (x) => x.toString(16).padStart(2, "0")).join(""));
    });

    document.getElementById("newWebServiceForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("newWebServiceFeedback");
      const slug = slugifyServiceName(document.getElementById("wsServiceNameInput").value);
      const envVars = [];
      document.querySelectorAll("#wsEnvRows .env-row").forEach((r) => {
        const k = r.querySelector(".env-key-input").value.trim();
        const v = r.querySelector(".env-val-input").value;
        if (k) envVars.push({ key: k, value: v });
      });
      const btn = document.getElementById("wsDeployBtn");
      btn.disabled = true; btn.textContent = "Deploying...";
      try {
        const res = await fetch("/api/projects", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            kind: "web_service",
            name: slug,
            custom_domain: document.getElementById("wsCustomDomainInput").value.trim(),
            repo_url: retainedRepoUrl,
            provider: selectedProvider,
            language: document.getElementById("wsLanguageSelect").value,
            branch: document.getElementById("wsBranchInput").value.trim() || "main",
            root_directory: document.getElementById("wsRootDirInput").value.trim() || "./",
            health_check_path: document.getElementById("wsHealthCheckInput").value.trim() || "/",
            auto_deploy: document.getElementById("wsAutoDeploySelect").value,
            region: document.getElementById("wsRegionSelect").value,
            build_command: document.getElementById("wsBuildCmdInput").value.trim(),
            start_command: document.getElementById("wsStartCmdInput").value.trim(),
            instance_type: "Free",
            env_vars: envVars,
          }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) showFeedback("newWebServiceFeedback", data.error || "Deploy failed.", true);
        else {
          userProjects.unshift(data.project);
          selectedDeployId = data.project.id;
          loadedFilesForServiceId = null;
          activeRenderSection = "deploys";
          switchWorkspaceTab("deploys");
          showFeedback("deploysFeedback", `Deployed ${data.project.service_url} (Free Forever 24h/24)`, false);
        }
      } finally { btn.disabled = false; btn.textContent = "Create Web Service"; }
    });

    document.getElementById("detailAddEnvBtn").addEventListener("click", () => addEnvRowTo("detailEnvRows"));
    document.getElementById("detailBulkEnvBtn").addEventListener("click", () => {
      const box = document.getElementById("detailBulkEnvBox");
      box.style.display = box.style.display === "none" ? "flex" : "none";
    });
    document.getElementById("detailBulkEnvApplyBtn").addEventListener("click", () => {
      const raw = document.getElementById("detailBulkEnvTextarea").value;
      raw.split(/\r?\n/).forEach((ln) => {
        const line = ln.trim();
        if (!line || line.startsWith("#") || !line.includes("=")) return;
        const idx = line.indexOf("=");
        addEnvRowTo("detailEnvRows", line.slice(0, idx).trim(), line.slice(idx + 1).trim());
      });
      document.getElementById("detailBulkEnvTextarea").value = "";
      document.getElementById("detailBulkEnvBox").style.display = "none";
    });

    async function saveServiceSettings(redeployNow = true) {
      if (!selectedDeployId) return;
      const envVars = [];
      document.querySelectorAll("#detailEnvRows .env-row").forEach((r) => {
        const k = r.querySelector(".env-key-input").value.trim();
        const v = r.querySelector(".env-val-input").value;
        if (k) envVars.push({ key: k, value: v });
      });
      const res = await fetch(`/api/projects/${selectedDeployId}/settings`, {
        method: "PATCH",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          branch: document.getElementById("detailBranchInput").value.trim() || "main",
          root_directory: document.getElementById("detailRootDirInput").value.trim() || "./",
          build_command: document.getElementById("detailBuildCmdInput").value.trim(),
          start_command: document.getElementById("detailStartCmdInput").value.trim(),
          health_check_path: document.getElementById("detailHealthPathInput").value.trim() || "/",
          auto_deploy: document.getElementById("detailAutoDeploySelect").value,
          env_vars: envVars,
          redeploy: redeployNow,
        }),
      });
      const data = await res.json();
      if (res.ok && data.ok && data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
        showFeedback("deploysFeedback", "Settings saved and redeployed.", false);
      } else showFeedback("deploysFeedback", data.error || "Update failed.", true);
    }

    document.getElementById("detailSaveEnvBtn").addEventListener("click", () => saveServiceSettings(true));
    document.getElementById("detailSaveSettingsBtn").addEventListener("click", () => saveServiceSettings(true));

    document.getElementById("detailSaveDomainBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      const res = await fetch(`/api/projects/${selectedDeployId}/domain`, {
        method: "PATCH",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ custom_domain: document.getElementById("detailCustomDomainInput").value.trim() }),
      });
      const data = await res.json();
      if (res.ok && data.ok && data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        updateDetailLinksUI(data.project);
        renderDeploysSidebar();
        checkCustomDomainStatus(selectedDeployId);
        showFeedback("deploysFeedback", `Saved ${data.project.service_url}`, false);
      } else showFeedback("deploysFeedback", data.error || "Domain update failed.", true);
    });

    document.getElementById("detailSuspendBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      const res = await fetch(`/api/projects/${selectedDeployId}/toggle-suspend`, { method: "POST" });
      const data = await res.json();
      if (res.ok && data.ok && data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
      }
    });

    document.getElementById("detailSyncBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      const res = await fetch(`/api/projects/${selectedDeployId}/sync`, { method: "POST" });
      const data = await res.json();
      if (res.ok && data.ok && data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
        showFeedback("deploysFeedback", `Synced ${data.file_count} GitHub files.`, false);
      }
    });

    document.getElementById("detailDeleteBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      const res = await fetch(`/api/projects/${selectedDeployId}`, { method: "DELETE" });
      if (res.ok) {
        userProjects = userProjects.filter((p) => p.id !== selectedDeployId);
        selectedDeployId = null;
        renderWorkspace();
      }
    });

    document.getElementById("detailCopyComBtn").addEventListener("click", async () => {
      const txt = document.getElementById("detailComUrl").textContent;
      try { await navigator.clipboard.writeText(txt); } catch {}
      showFeedback("deploysFeedback", `Copied ${txt}`, false);
    });
    document.getElementById("detailTogglePreviewBtn").addEventListener("click", () => {
      const wrap = document.getElementById("detailPreviewWrap");
      const frame = document.getElementById("detailLiveFrame");
      const btn = document.getElementById("detailTogglePreviewBtn");
      if (wrap.style.display === "none") {
        frame.src = document.getElementById("detailOpenLiveBtn").getAttribute("href");
        wrap.style.display = "flex"; btn.textContent = "Hide Preview";
      } else {
        wrap.style.display = "none"; wrap.classList.remove("fullscreen"); frame.src = "about:blank"; btn.textContent = "Inline Preview";
      }
    });
    document.getElementById("detailReloadPreviewBtn").addEventListener("click", () => {
      const base = document.getElementById("detailOpenLiveBtn").getAttribute("href");
      document.getElementById("detailLiveFrame").src = base + "?_t=" + Date.now();
    });
    document.getElementById("detailFullscreenPreviewBtn").addEventListener("click", () => document.getElementById("detailPreviewWrap").classList.toggle("fullscreen"));
    document.getElementById("detailClosePreviewBtn").addEventListener("click", () => {
      document.getElementById("detailPreviewWrap").style.display = "none";
      document.getElementById("detailLiveFrame").src = "about:blank";
      document.getElementById("detailTogglePreviewBtn").textContent = "Inline Preview";
    });
    document.getElementById("detailFileSearch").addEventListener("input", renderRepoFileList);
    document.getElementById("detailLogFilter").addEventListener("input", () => selectedDeployId && loadServiceLogs(selectedDeployId));
    document.getElementById("detailRefreshLogsBtn").addEventListener("click", () => selectedDeployId && loadServiceLogs(selectedDeployId));

    document.getElementById("createProjectBtn").addEventListener("click", () => {
      const f = document.getElementById("createProjectForm");
      f.style.display = f.style.display === "none" ? "flex" : "none";
    });
    document.getElementById("cancelCreateBtn").addEventListener("click", () => document.getElementById("createProjectForm").style.display = "none");
    document.getElementById("createProjectForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      const name = document.getElementById("newProjectName").value.trim();
      const res = await fetch("/api/projects", {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ name, kind: "project" }),
      });
      const data = await res.json();
      if (res.ok && data.ok) {
        userProjects.unshift(data.project);
        document.getElementById("newProjectName").value = "";
        document.getElementById("createProjectForm").style.display = "none";
        renderWorkspace();
      } else showFeedback("workspaceFeedback", data.error || "Error", true);
    });

    document.getElementById("menuLoginBtn").addEventListener("click", () => { closeAccountMenu(); stackedWidget.setCurrentIndex(0); });
    document.getElementById("menuSignupBtn").addEventListener("click", () => { closeAccountMenu(); stackedWidget.setCurrentIndex(1); });
    document.getElementById("menuHomeBtn").addEventListener("click", () => { closeAccountMenu(); stackedWidget.setCurrentIndex(3); });
    document.getElementById("menuAddAccountBtn").addEventListener("click", () => { closeAccountMenu(); stackedWidget.setCurrentIndex(1); });
    document.getElementById("menuLogoutBtn").addEventListener("click", async () => {
      await fetch("/api/logout", { method: "POST" });
      userProjects = []; updateAccountUI("", ""); closeAccountMenu(); stackedWidget.setCurrentIndex(0);
    });
    document.getElementById("pushButton_2").addEventListener("click", () => stackedWidget.setCurrentIndex(1));
    document.getElementById("goToLoginBtn").addEventListener("click", () => stackedWidget.setCurrentIndex(0));
    document.getElementById("pushButton").addEventListener("click", () => {
      if (stackedWidget.currentIndex === 2) stackedWidget.setCurrentIndex(1);
      else if (stackedWidget.currentIndex === 3 && workspaceTab === "web_service" && webServiceStep === "configure") { webServiceStep = "select_repo"; renderWorkspace(); }
      else stackedWidget.setCurrentIndex(0);
    });
    document.querySelectorAll(".toggle-pwd").forEach((b) => b.addEventListener("click", () => {
      const inp = document.getElementById(b.dataset.target);
      inp.type = inp.type === "password" ? "text" : "password";
      b.textContent = inp.type === "password" ? "Show" : "Hide";
    }));
    document.getElementById("signupPassword").addEventListener("input", (e) => {
      const s = validatePasswordRules(e.target.value);
      const h = document.getElementById("pwdRuleHint");
      h.textContent = `Letters: ${s.letters}/4 · Digits: ${s.digits}/1 · Length: ${s.length}/5`;
      h.className = s.valid ? "pwd-hint valid" : "pwd-hint";
    });
    document.getElementById("loginForm").addEventListener("submit", async (e) => {
      e.preventDefault(); clearFeedback("loginFeedback");
      const res = await fetch("/api/login", {
        method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ email: document.getElementById("lineEdit").value, password: document.getElementById("lineEdit_2").value }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) showFeedback("loginFeedback", data.error || "Sign-in error.", true);
      else {
        document.getElementById("lineEdit_2").value = "";
        updateAccountUI(data.email, data.username);
        workspaceTab = "project";
        await loadProjects();
        stackedWidget.setCurrentIndex(3);
      }
    });
    document.getElementById("signupForm").addEventListener("submit", async (e) => {
      e.preventDefault(); clearFeedback("signupFeedback");
      const res = await fetch("/api/signup", {
        method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          username: document.getElementById("signupUsername").value,
          email: document.getElementById("signupEmail").value,
          password: document.getElementById("signupPassword").value,
        }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) showFeedback("signupFeedback", data.error || "Sign-up error.", true);
      else {
        pendingVerifyEmail = data.email;
        document.getElementById("verifyTargetEmail").textContent = data.email;
        stackedWidget.setCurrentIndex(2);
      }
    });
    document.getElementById("verifyForm").addEventListener("submit", async (e) => {
      e.preventDefault(); clearFeedback("verifyFeedback");
      const res = await fetch("/api/verify-code", {
        method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ email: pendingVerifyEmail, code: document.getElementById("verifyCodeInput").value.trim() }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) showFeedback("verifyFeedback", data.error || "Verification failed.", true);
      else {
        stackedWidget.setCurrentIndex(0);
        showFeedback("loginFeedback", `Account verified for ${data.email}. You can now log in.`, false);
      }
    });
    document.getElementById("resendCodeBtn").addEventListener("click", async () => {
      const res = await fetch("/api/resend-code", {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ email: pendingVerifyEmail }),
      });
      const data = await res.json();
      showFeedback("verifyFeedback", res.ok && data.ok ? "New code sent!" : (data.error || "Failed."), !(res.ok && data.ok));
    });

    if (initialPage === 3) loadProjects();
  </script>
</body>
</html>
"""


def get_db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def generate_service_uid() -> str:
    return f"srv-{secrets.token_hex(10)}"


def init_db():
    os.makedirs(DEPLOYMENTS_DIR, exist_ok=True)
    with get_db() as conn:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                username TEXT NOT NULL DEFAULT '',
                email TEXT UNIQUE NOT NULL,
                password_hash TEXT NOT NULL,
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS pending_signups (
                email TEXT PRIMARY KEY,
                username TEXT NOT NULL,
                password_hash TEXT NOT NULL,
                code_hash TEXT NOT NULL,
                expires_at REAL NOT NULL,
                attempts INTEGER NOT NULL DEFAULT 0
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS projects (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_email TEXT NOT NULL,
                name TEXT NOT NULL,
                kind TEXT NOT NULL DEFAULT 'project',
                service_uid TEXT NOT NULL DEFAULT '',
                repo_url TEXT NOT NULL DEFAULT '',
                provider TEXT NOT NULL DEFAULT '',
                service_url TEXT NOT NULL DEFAULT '',
                custom_domain TEXT NOT NULL DEFAULT '',
                language TEXT NOT NULL DEFAULT 'Auto',
                branch TEXT NOT NULL DEFAULT 'main',
                region TEXT NOT NULL DEFAULT 'Oregon',
                build_command TEXT NOT NULL DEFAULT '',
                start_command TEXT NOT NULL DEFAULT '',
                instance_type TEXT NOT NULL DEFAULT 'Free',
                env_vars_json TEXT NOT NULL DEFAULT '[]',
                deploy_log TEXT NOT NULL DEFAULT '',
                root_directory TEXT NOT NULL DEFAULT './',
                health_check_path TEXT NOT NULL DEFAULT '/',
                auto_deploy TEXT NOT NULL DEFAULT 'Yes',
                service_status TEXT NOT NULL DEFAULT 'Live',
                last_commit_sha TEXT NOT NULL DEFAULT '',
                build_duration_sec REAL NOT NULL DEFAULT 0,
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        existing_cols = {row["name"] for row in conn.execute("PRAGMA table_info(projects)").fetchall()}
        migrations = {
            "service_uid": "TEXT NOT NULL DEFAULT ''",
            "repo_url": "TEXT NOT NULL DEFAULT ''",
            "provider": "TEXT NOT NULL DEFAULT ''",
            "service_url": "TEXT NOT NULL DEFAULT ''",
            "custom_domain": "TEXT NOT NULL DEFAULT ''",
            "language": "TEXT NOT NULL DEFAULT 'Auto'",
            "branch": "TEXT NOT NULL DEFAULT 'main'",
            "region": "TEXT NOT NULL DEFAULT 'Oregon'",
            "build_command": "TEXT NOT NULL DEFAULT ''",
            "start_command": "TEXT NOT NULL DEFAULT ''",
            "instance_type": "TEXT NOT NULL DEFAULT 'Free'",
            "env_vars_json": "TEXT NOT NULL DEFAULT '[]'",
            "deploy_log": "TEXT NOT NULL DEFAULT ''",
            "root_directory": "TEXT NOT NULL DEFAULT './'",
            "health_check_path": "TEXT NOT NULL DEFAULT '/'",
            "auto_deploy": "TEXT NOT NULL DEFAULT 'Yes'",
            "service_status": "TEXT NOT NULL DEFAULT 'Live'",
            "last_commit_sha": "TEXT NOT NULL DEFAULT ''",
            "build_duration_sec": "REAL NOT NULL DEFAULT 0",
        }
        for col_name, col_def in migrations.items():
            if col_name not in existing_cols:
                conn.execute(f"ALTER TABLE projects ADD COLUMN {col_name} {col_def}")

        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS deploy_history (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                project_id INTEGER NOT NULL,
                commit_sha TEXT NOT NULL DEFAULT '',
                branch TEXT NOT NULL DEFAULT 'main',
                status TEXT NOT NULL DEFAULT 'Live',
                trigger_type TEXT NOT NULL DEFAULT 'Initial deploy',
                duration_sec REAL NOT NULL DEFAULT 0,
                log TEXT NOT NULL DEFAULT '',
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS service_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                project_id INTEGER NOT NULL,
                event_type TEXT NOT NULL,
                detail TEXT NOT NULL DEFAULT '',
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )
            """
        )

        # Normalize legacy URLs to strictly https://<name>.com/ (without onrender)
        existing_ws = conn.execute(
            "SELECT id, name, service_uid, custom_domain, service_url FROM projects WHERE kind = 'web_service'"
        ).fetchall()
        for ws_row in existing_ws:
            ws_slug = slugify_service_name(ws_row["name"] or "")
            domains = normalize_custom_domains(ws_row["custom_domain"] or "", ws_slug)
            fixed_cd = ", ".join(domains)
            fixed_url = f"https://{domains[0]}/"
            uid = ws_row["service_uid"] or generate_service_uid()
            if fixed_cd != (ws_row["custom_domain"] or "") or (ws_row["service_url"] or "") != fixed_url or not ws_row["service_uid"]:
                conn.execute(
                    "UPDATE projects SET service_uid = ?, custom_domain = ?, service_url = ? WHERE id = ?",
                    (uid, fixed_cd, fixed_url, ws_row["id"]),
                )
        conn.commit()


def record_service_event(project_id: int, event_type: str, detail: str) -> None:
    try:
        with get_db() as conn:
            conn.execute(
                "INSERT INTO service_events (project_id, event_type, detail) VALUES (?, ?, ?)",
                (project_id, event_type, detail[:500]),
            )
            conn.commit()
    except Exception:
        pass


def is_valid_password(password: str) -> bool:
    if len(password) < 5:
        return False
    return sum(1 for c in password if c.isalpha()) >= 4 and sum(1 for c in password if c.isdigit()) >= 1


def slugify_service_name(raw_name: str) -> str:
    cleaned = re.sub(r"[^a-z0-9-]+", "-", (raw_name or "").strip().lower())
    cleaned = re.sub(r"-+", "-", cleaned).strip("-")
    return (cleaned or "web-service")[:60]


def normalize_domain_token(raw: str) -> str:
    val = (raw or "").strip().lower()
    if not val:
        return ""
    if "://" in val:
        parsed = urlparse(val)
        val = (parsed.netloc or parsed.path or "").strip().lower()
    val = val.split("/")[0].split(":")[0].strip().rstrip(".")
    if not val or " " in val or not re.match(r"^[a-z0-9.-]+$", val):
        return ""
    return val


def normalize_custom_domains(raw_domains: str, fallback_slug: str = "") -> list[str]:
    tokens = re.split(r"[\s,;]+", (raw_domains or "").strip())
    result: list[str] = []
    for tok in tokens:
        clean = normalize_domain_token(tok)
        if not clean:
            continue
        # Strictly strip any .onrender.com suffix per user condition
        if clean.endswith(".onrender.com"):
            clean = clean[:-len(".onrender.com")]
        if not clean:
            continue
        if "." not in clean and clean != "localhost":
            clean = f"{clean}.com"
        if clean not in result:
            result.append(clean)
    if not result and fallback_slug:
        result.append(f"{slugify_service_name(fallback_slug)}.com")
    return result


def extract_repo_name(repo_url: str) -> str:
    parsed = urlparse(repo_url.strip())
    parts = [p for p in parsed.path.strip("/").split("/") if p]
    last_part = parts[1] if len(parts) >= 2 else (parts[0] if parts else (parsed.netloc or "web-service"))
    if last_part.endswith(".git"):
        last_part = last_part[:-4]
    return slugify_service_name(last_part)


def build_direct_com_url(service_name: str, custom_domain: str = "") -> str:
    domains = normalize_custom_domains(custom_domain, service_name)
    return f"https://{domains[0]}/"


def get_service_dir(project_id: int) -> str:
    return os.path.join(DEPLOYMENTS_DIR, f"svc_{project_id}")


def _safe_rmtree(path: str) -> None:
    if not os.path.exists(path):
        return

    def _on_err(func, target_path, _exc_info):
        try:
            os.chmod(target_path, stat.S_IWRITE)
            func(target_path)
        except OSError:
            pass

    if sys.version_info >= (3, 12):
        shutil.rmtree(path, onexc=_on_err)
    else:
        shutil.rmtree(path, onerror=_on_err)


def _purge_service_modules(service_dir: str) -> None:
    real_dir = os.path.realpath(service_dir)
    for mod_name, mod_obj in list(sys.modules.items()):
        mod_file = getattr(mod_obj, "__file__", None)
        if mod_file:
            try:
                if os.path.realpath(mod_file).startswith(real_dir + os.sep):
                    sys.modules.pop(mod_name, None)
            except OSError:
                pass


def parse_github_owner_repo(repo_url: str) -> tuple[str, str, str | None] | None:
    raw = (repo_url or "").strip()
    if re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", raw):
        raw = f"https://github.com/{raw}"
    parsed = urlparse(raw)
    host = (parsed.netloc or "").split(":")[0].lower()
    parts = [p for p in parsed.path.strip("/").split("/") if p]

    if host.endswith(".github.io"):
        owner = host[:-len(".github.io")]
        if owner:
            repo = (parts[0][:-4] if parts[0].endswith(".git") else parts[0]) if parts else f"{owner}.github.io"
            return owner, repo, None

    if "github.com" not in host or len(parts) < 2:
        return None

    owner = parts[0]
    repo = parts[1][:-4] if parts[1].endswith(".git") else parts[1]
    branch_from_url = parts[3] if len(parts) >= 4 and parts[2] in ("tree", "blob") else None
    return owner, repo, branch_from_url


def detect_github_default_branch(owner: str, repo: str) -> str | None:
    api_url = f"https://api.github.com/repos/{quote(owner)}/{quote(repo)}"
    try:
        headers = {"User-Agent": "Tanjona-Deployer/2.0", "Accept": "application/vnd.github+json"}
        gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
        if gh_token:
            headers["Authorization"] = f"Bearer {gh_token}"
        req = urllib.request.Request(api_url, headers=headers)
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
            return (payload.get("default_branch") or "").strip() or None
    except Exception:
        return None


def fetch_github_repo_files(
    repo_url: str,
    branch: str,
    service_dir: str,
    commit_ref: str = "",
) -> tuple[int, str, list[str]]:
    logs = [
        f"[{time.strftime('%H:%M:%S')}] Starting Free Forever (24h/24) deploy for {repo_url}",
        f"[{time.strftime('%H:%M:%S')}] Target ref: {commit_ref or branch}",
    ]
    gh = parse_github_owner_repo(repo_url)
    if not gh:
        os.makedirs(service_dir, exist_ok=True)
        logs.append(f"[{time.strftime('%H:%M:%S')}] Non-GitHub URL recorded; skipping archive download.")
        return 0, branch, logs

    owner, repo, url_branch = gh
    branches_to_try = []
    for candidate in (commit_ref, url_branch, branch, "main", "master", "gh-pages"):
        if candidate and candidate not in branches_to_try:
            branches_to_try.append(candidate)

    detected_default = detect_github_default_branch(owner, repo)
    if detected_default and detected_default not in branches_to_try:
        branches_to_try.append(detected_default)

    zip_bytes = None
    used_branch = branch
    last_err = None

    candidate_urls: list[tuple[str, str]] = []
    for br in branches_to_try:
        encoded_br = quote(br, safe="/")
        candidate_urls.append((br, f"https://api.github.com/repos/{quote(owner)}/{quote(repo)}/zipball/{encoded_br}"))
        candidate_urls.append((br, f"https://github.com/{quote(owner)}/{quote(repo)}/archive/refs/heads/{encoded_br}.zip"))
    candidate_urls.append((detected_default or branch, f"https://github.com/{quote(owner)}/{quote(repo)}/archive/HEAD.zip"))

    for br, archive_url in candidate_urls:
        try:
            headers = {"User-Agent": "Tanjona-Deployer/2.0"}
            gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
            if gh_token:
                headers["Authorization"] = f"Bearer {gh_token}"
            req = urllib.request.Request(archive_url, headers=headers)
            with urllib.request.urlopen(req, timeout=30) as resp:
                zip_bytes = resp.read(50 * 1024 * 1024 + 1)
                if len(zip_bytes) > 50 * 1024 * 1024:
                    raise RuntimeError("Repository archive exceeds 50 MB Free limit.")
                used_branch = br
                break
        except Exception as err:
            last_err = err
            continue

    if zip_bytes is None:
        os.makedirs(service_dir, exist_ok=True)
        logs.append(f"[{time.strftime('%H:%M:%S')}] Warning: Could not download GitHub archive ({last_err}).")
        return 0, branch, logs

    temp_dir = service_dir + "_tmp"
    with _DEPLOY_LOCK:
        _safe_rmtree(temp_dir)
        os.makedirs(temp_dir, exist_ok=True)
        file_count = 0
        total_written = 0
        try:
            with zipfile.ZipFile(io.BytesIO(zip_bytes)) as zf:
                for info in zf.infolist():
                    if info.is_dir():
                        continue
                    rel_parts = info.filename.replace("\\", "/").split("/")
                    inner_parts = rel_parts[1:] if len(rel_parts) > 1 else rel_parts
                    if not inner_parts or any(p in ("", ".", "..") for p in inner_parts) or inner_parts[0] == ".git":
                        continue
                    dest_path = os.path.realpath(os.path.join(temp_dir, *inner_parts))
                    if not dest_path.startswith(os.path.realpath(temp_dir) + os.sep):
                        continue
                    if info.file_size > 10 * 1024 * 1024 or total_written + info.file_size > 50 * 1024 * 1024:
                        continue
                    file_count += 1
                    if file_count > 2500:
                        break
                    total_written += info.file_size
                    os.makedirs(os.path.dirname(dest_path), exist_ok=True)
                    with zf.open(info) as src, open(dest_path, "wb") as dst:
                        shutil.copyfileobj(src, dst)

            _safe_rmtree(service_dir)
            shutil.move(temp_dir, service_dir)
            _LOADED_APPS_CACHE.pop(service_dir, None)
            _purge_service_modules(service_dir)
        except Exception as extract_err:
            _safe_rmtree(temp_dir)
            os.makedirs(service_dir, exist_ok=True)
            logs.append(f"[{time.strftime('%H:%M:%S')}] Extract error: {extract_err}")
            return 0, used_branch, logs

    logs.append(f"[{time.strftime('%H:%M:%S')}] Loaded {file_count} files from GitHub ({owner}/{repo}@{used_branch}).")
    return file_count, used_branch, logs


def list_service_files(service_dir: str) -> list[str]:
    if not os.path.isdir(service_dir):
        return []
    files = []
    for root, dirs, filenames in os.walk(service_dir):
        dirs[:] = [d for d in dirs if d not in (".venv", ".pydeps", "__pycache__", ".git", "node_modules")]
        for fname in filenames:
            full = os.path.join(root, fname)
            rel = os.path.relpath(full, service_dir).replace("\\", "/")
            files.append(rel)
    files.sort()
    return files


def parse_start_target(start_command: str) -> tuple[str, str]:
    cmd = (start_command or "").strip()
    for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_./-]*):([A-Za-z_][A-Za-z0-9_]*)", cmd):
        mod_path = m.group(1).replace(".", "/").strip("/")
        if not mod_path.endswith(".py"):
            mod_path += ".py"
        return mod_path, m.group(2)
    m2 = re.search(r"([A-Za-z0-9_./-]+\.py)", cmd)
    if m2:
        return m2.group(1).strip("/"), "app"
    return "main.py", "app"


def find_entry_file(service_dir: str, start_command: str) -> tuple[str | None, str]:
    if not os.path.isdir(service_dir):
        return None, "app"
    preferred_rel, attr_name = parse_start_target(start_command)
    candidates = [
        (preferred_rel, attr_name),
        ("main.py", "app"),
        ("app.py", "app"),
        ("server.py", "app"),
        ("wsgi.py", "app"),
        ("run.py", "app"),
    ]
    for rel_path, attr in candidates:
        if os.path.isfile(os.path.join(service_dir, rel_path)):
            return rel_path, attr

    all_files = list_service_files(service_dir)
    for rel_path in all_files:
        low = rel_path.lower()
        if low.endswith("/main.py") or low.endswith("/app.py"):
            return rel_path, "app"
    for rel_path in all_files:
        if rel_path.lower().endswith(".py"):
            full = os.path.join(service_dir, rel_path)
            try:
                with open(full, "r", encoding="utf-8", errors="ignore") as f:
                    snippet = f.read(16384)
                    if re.search(r"\b(Flask|FastAPI|Starlette)\s*\(", snippet):
                        return rel_path, "app"
            except OSError:
                pass
    return None, attr_name


def _parse_service_env(svc: dict, service_dir: str) -> dict[str, str]:
    env_map: dict[str, str] = {}
    for filename in (".env", ".env.txt"):
        env_path = os.path.join(service_dir, filename)
        if os.path.isfile(env_path):
            try:
                with open(env_path, "r", encoding="utf-8-sig") as f:
                    for raw_line in f:
                        line = raw_line.strip()
                        if not line or line.startswith("#") or "=" not in line:
                            continue
                        k, v = line.split("=", 1)
                        k, v = k.strip(), v.strip()
                        if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
                            v = v[1:-1]
                        if k:
                            env_map[k] = v
                break
            except OSError:
                pass
    try:
        parsed = json.loads(svc.get("env_vars_json") or "[]")
        if isinstance(parsed, list):
            for entry in parsed:
                if isinstance(entry, dict) and entry.get("key"):
                    env_map[str(entry["key"]).strip()] = str(entry.get("value") or "")
    except (ValueError, TypeError):
        pass
    return env_map


@contextmanager
def _temporary_env(overrides: dict[str, str]):
    if not overrides:
        yield
        return
    with _ENV_LOCK:
        previous = {k: os.environ.get(k) for k in overrides}
        try:
            for k, v in overrides.items():
                os.environ[k] = v
            yield
        finally:
            for k, old_val in previous.items():
                if old_val is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = old_val


@contextmanager
def _temporary_cwd(target_dir: str):
    with _RUNTIME_LOCK:
        prev_cwd = os.getcwd()
        try:
            if os.path.isdir(target_dir):
                os.chdir(target_dir)
            yield
        finally:
            try:
                os.chdir(prev_cwd)
            except OSError:
                pass


def _collect_service_sys_paths(service_dir: str, entry_dir: str) -> list[str]:
    paths: list[str] = []
    pydeps = os.path.join(service_dir, ".pydeps")
    if os.path.isdir(pydeps):
        paths.append(pydeps)
    venv_dir = os.path.join(service_dir, ".venv")
    if os.path.isdir(venv_dir):
        for root_v, _, _ in os.walk(venv_dir):
            if os.path.basename(root_v) == "site-packages":
                paths.append(root_v)
    for p in (entry_dir, service_dir):
        if p not in paths:
            paths.append(p)
    return paths


def _asgi_to_wsgi_adapter(asgi_app):
    def wsgi_wrapper(environ, start_response):
        body_bytes = b""
        try:
            clen = int(environ.get("CONTENT_LENGTH") or 0)
            if clen > 0:
                body_bytes = environ["wsgi.input"].read(clen)
        except Exception:
            pass

        headers = []
        for k, v in environ.items():
            if k.startswith("HTTP_"):
                hname = k[5:].replace("_", "-").lower().encode("latin-1")
                headers.append((hname, str(v).encode("latin-1")))
            elif k in ("CONTENT_TYPE", "CONTENT_LENGTH") and v:
                headers.append((k.replace("_", "-").lower().encode("latin-1"), str(v).encode("latin-1")))

        scope = {
            "type": "http",
            "asgi": {"version": "3.0"},
            "http_version": "1.1",
            "method": environ.get("REQUEST_METHOD", "GET"),
            "scheme": environ.get("wsgi.url_scheme", "http"),
            "path": environ.get("PATH_INFO", "/"),
            "raw_path": environ.get("PATH_INFO", "/").encode("utf-8"),
            "query_string": (environ.get("QUERY_STRING", "") or "").encode("latin-1"),
            "root_path": environ.get("SCRIPT_NAME", ""),
            "headers": headers,
        }
        status_holder = {"status": 200, "headers": []}
        chunks = []
        sent_body = False

        async def receive():
            nonlocal sent_body
            if not sent_body:
                sent_body = True
                return {"type": "http.request", "body": body_bytes, "more_body": False}
            return {"type": "http.disconnect"}

        async def send(message):
            if message["type"] == "http.response.start":
                status_holder["status"] = message.get("status", 200)
                status_holder["headers"] = [
                    (k.decode("latin-1"), v.decode("latin-1"))
                    for k, v in (message.get("headers") or [])
                ]
            elif message["type"] == "http.response.body":
                b = message.get("body") or b""
                if b:
                    chunks.append(b)

        asyncio.run(asgi_app(scope, receive, send))
        start_response(f"{status_holder['status']} OK", status_holder["headers"])
        return [b"".join(chunks)]

    return wsgi_wrapper


def load_wsgi_app_from_file(service_dir: str, py_rel_path: str, attr_name: str, svc: dict | None = None):
    full_path = os.path.realpath(os.path.join(service_dir, py_rel_path))
    if not full_path.startswith(os.path.realpath(service_dir) + os.sep) or not os.path.isfile(full_path):
        return None, f"Entry file {py_rel_path} not found."

    mtime = os.path.getmtime(full_path)
    env_overrides = _parse_service_env(svc or {}, service_dir)
    env_sig = hashlib.sha256(json.dumps(env_overrides, sort_keys=True).encode("utf-8")).hexdigest()

    cache_entry = _LOADED_APPS_CACHE.get(service_dir)
    if cache_entry and cache_entry["path"] == full_path and cache_entry["mtime"] == mtime and cache_entry.get("env_sig") == env_sig:
        return cache_entry["app"], cache_entry["error"]

    with _DEPLOY_LOCK:
        cache_entry = _LOADED_APPS_CACHE.get(service_dir)
        if cache_entry and cache_entry["path"] == full_path and cache_entry["mtime"] == mtime and cache_entry.get("env_sig") == env_sig:
            return cache_entry["app"], cache_entry["error"]

        _purge_service_modules(service_dir)
        entry_dir = os.path.dirname(full_path)
        sys_paths = _collect_service_sys_paths(service_dir, entry_dir)
        added_paths = []
        for p in sys_paths:
            if p not in sys.path:
                sys.path.insert(0, p)
                added_paths.append(p)

        orig_flask_run = Flask.run
        Flask.run = lambda *args, **kwargs: None
        loaded_app = None
        load_error = None
        svc_id = int(svc["id"]) if svc and svc.get("id") else 0
        mod_name = f"tanjona_deployed_{abs(hash((service_dir, full_path, mtime, env_sig)))}"
        try:
            with _temporary_cwd(entry_dir), _temporary_env(env_overrides), _capture_service_io(svc_id, "boot"):
                spec = importlib.util.spec_from_file_location(mod_name, full_path)
                if spec is None or spec.loader is None:
                    load_error = f"Could not create import spec for {py_rel_path}."
                else:
                    mod = importlib.util.module_from_spec(spec)
                    sys.modules[mod_name] = mod
                    spec.loader.exec_module(mod)
                    candidate = getattr(mod, attr_name, None)
                    if candidate is None:
                        for fallback_attr in ("application", "server", "web_app", "create_app"):
                            candidate = getattr(mod, fallback_attr, None)
                            if candidate is not None:
                                break
                    if callable(candidate) and getattr(candidate, "__name__", "") == "create_app":
                        candidate = candidate()
                    if candidate is None:
                        for val in vars(mod).values():
                            if isinstance(val, Flask):
                                candidate = val
                                break
                    if candidate is not None and callable(candidate):
                        if isinstance(candidate, Flask):
                            candidate.root_path = entry_dir
                            static_cand = os.path.join(entry_dir, "static")
                            if os.path.isdir(static_cand):
                                candidate.static_folder = static_cand
                            candidate.__dict__.pop("jinja_loader", None)
                            try:
                                from jinja2 import ChoiceLoader, FileSystemLoader
                                tmpl_dirs = [d for d in (os.path.join(entry_dir, "templates"), os.path.join(service_dir, "templates"), entry_dir, service_dir) if os.path.isdir(d)]
                                loaders = [FileSystemLoader(d) for d in tmpl_dirs]
                                if candidate.jinja_loader is not None:
                                    loaders.insert(0, candidate.jinja_loader)
                                candidate.jinja_loader = ChoiceLoader(loaders)
                            except Exception:
                                pass
                            if svc_id:
                                candidate.config["SESSION_COOKIE_NAME"] = f"tanjona_svc_{svc_id}_session"
                            if env_overrides.get("FLASK_SECRET_KEY"):
                                candidate.secret_key = env_overrides["FLASK_SECRET_KEY"]
                            loaded_app = candidate
                        elif getattr(candidate, "router", None) is not None and hasattr(candidate, "build_middleware_stack"):
                            loaded_app = _asgi_to_wsgi_adapter(candidate)
                        else:
                            loaded_app = candidate
                    else:
                        load_error = f"No Flask/WSGI/ASGI app '{attr_name}' found inside {py_rel_path}."
        except BaseException as exc:
            sys.modules.pop(mod_name, None)
            load_error = f"{type(exc).__name__}: {exc}"
            if svc_id:
                append_runtime_log(svc_id, "ERROR", "boot", traceback.format_exc())
        finally:
            Flask.run = orig_flask_run
            for p in added_paths:
                if p in sys.path:
                    sys.path.remove(p)

        _LOADED_APPS_CACHE[service_dir] = {
            "path": full_path,
            "mtime": mtime,
            "env_sig": env_sig,
            "app": loaded_app,
            "error": load_error,
        }
        return loaded_app, load_error


def _guess_mime(file_path: str) -> str:
    ext = os.path.splitext(file_path)[1].lower()
    if ext in EXPLICIT_MIME_TYPES:
        return EXPLICIT_MIME_TYPES[ext]
    mime, _ = mimetypes.guess_type(file_path)
    return mime or "application/octet-stream"


def _rewrite_css_subpath(css_bytes: bytes, script_name: str) -> bytes:
    if not script_name:
        return css_bytes
    prefix = script_name.rstrip("/")
    if not prefix:
        return css_bytes
    prefix_no_slash = prefix.lstrip("/")
    text = css_bytes.decode("utf-8", errors="replace")

    def _rw_css_url(match):
        lead, quote_ch, rest, tail = match.group(1), match.group(2) or "", match.group(3), match.group(4)
        if rest.startswith("/") or rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}{tail}"

    text = re.sub(r'(url\(\s*)(["\']?)/(?!/)([^"\')\s]+)\2(\s*\))', _rw_css_url, text, flags=re.IGNORECASE)

    def _rw_css_import(match):
        lead, quote_ch, rest = match.group(1), match.group(2), match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}"

    text = re.sub(r'(@import\s+)(["\'])/(?!/)([^"\']+?)\2', _rw_css_import, text, flags=re.IGNORECASE)
    return text.encode("utf-8")


def _rewrite_js_subpath(js_bytes: bytes, script_name: str) -> bytes:
    if not script_name:
        return js_bytes
    prefix = script_name.rstrip("/")
    if not prefix:
        return js_bytes
    prefix_no_slash = prefix.lstrip("/")
    text = js_bytes.decode("utf-8", errors="replace")

    def _rw_js_import(match):
        lead, quote_ch, rest = match.group(1), match.group(2), match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}"

    text = re.sub(r'(\b(?:from|import)\s*\(?\s*)(["\'])/(?!/)([^"\'\n]+?)\2', _rw_js_import, text)
    return text.encode("utf-8")


def _inject_subpath_support(html_bytes: bytes, script_name: str) -> bytes:
    if not script_name:
        return html_bytes
    prefix = script_name.rstrip("/")
    if not prefix:
        return html_bytes

    text = html_bytes.decode("utf-8", errors="replace")
    prefix_no_slash = prefix.lstrip("/")

    def _rewrite_attr(match):
        attr, quote_char, rest = match.group(1), match.group(2), match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{attr}{quote_char}{prefix}/{rest}"

    text = re.sub(r'(\b(?:href|src|action|poster|data-src|data-href|data-url)\s*=\s*)(["\'])/(?!/)([^"\']*)', _rewrite_attr, text, flags=re.IGNORECASE)
    text = re.sub(r'(<base\b[^>]*\bhref\s*=\s*["\'])/(["\'])', rf'\1{prefix}/\2', text, flags=re.IGNORECASE)
    text = re.sub(
        r'(<style\b[^>]*>)(.*?)(</style>)',
        lambda m: m.group(1) + _rewrite_css_subpath(m.group(2).encode("utf-8"), prefix).decode("utf-8", errors="replace") + m.group(3),
        text,
        flags=re.IGNORECASE | re.DOTALL,
    )

    def _rewrite_inline_script(match):
        open_tag, body, close_tag = match.group(1), match.group(2), match.group(3)
        body = re.sub(
            r'((?:window\.)?location(?:\.href)?\s*=\s*|(?:let|var|const)\s+urlChoisie\s*=\s*)(["\'])/(?!/)([^"\'\n]*)',
            lambda m: m.group(0) if (m.group(3).startswith(prefix_no_slash + "/") or m.group(3) == prefix_no_slash) else f"{m.group(1)}{m.group(2)}{prefix}/{m.group(3)}",
            body,
        )
        return f"{open_tag}{body}{close_tag}"

    text = re.sub(r'(<script\b[^>]*>)(.*?)(</script>)', _rewrite_inline_script, text, flags=re.IGNORECASE | re.DOTALL)

    shim = (
        f'<script>(function(){{'
        f'var p={json.dumps(prefix)};'
        f'function rw(u){{'
        f'if(typeof u!=="string"||u.startsWith("#"))return u;'
        f'if(u.startsWith("/")&&!u.startsWith("//")&&u!==p&&!u.startsWith(p+"/")){{return p+u;}}'
        f'try{{if(u.startsWith(location.origin+"/")){{var pt=u.slice(location.origin.length);if(pt!==p&&!pt.startsWith(p+"/")){{return location.origin+p+pt;}}}}}}catch(e){{}}'
        f'return u;'
        f'}}'
        f'window.__tanjonaRw=rw;'
        f'if(window.fetch){{var of=window.fetch;window.fetch=function(i,init){{'
        f'if(typeof i==="string"){{i=rw(i);}}'
        f'else if(i&&typeof i==="object"&&typeof i.url==="string"){{try{{var u=new URL(i.url,location.origin);if(u.origin===location.origin){{i=new Request(rw(u.pathname)+u.search,i);}}}}catch(e){{}}}}'
        f'return of.call(this,i,init);'
        f'}};}}'
        f'if(window.XMLHttpRequest){{var xo=XMLHttpRequest.prototype.open;XMLHttpRequest.prototype.open=function(m,u){{'
        f'var a=Array.prototype.slice.call(arguments);if(typeof a[1]==="string"){{a[1]=rw(a[1]);}}return xo.apply(this,a);'
        f'}};}}'
        f'if(window.EventSource){{var OES=window.EventSource;window.EventSource=function(u,cfg){{return new OES(typeof u==="string"?rw(u):u,cfg);}};window.EventSource.prototype=OES.prototype;}}'
        f'if(navigator.sendBeacon){{var osb=navigator.sendBeacon.bind(navigator);navigator.sendBeacon=function(u,d){{return osb(typeof u==="string"?rw(u):u,d);}};}}'
        f'if(window.open){{var wo=window.open;window.open=function(u,n,f){{return wo.call(this,typeof u==="string"?rw(u):u,n,f);}};}}'
        f'if(window.history){{["pushState","replaceState"].forEach(function(fn){{'
        f'var orig=window.history[fn];if(typeof orig==="function"){{window.history[fn]=function(s,t,u){{return orig.call(this,s,t,typeof u==="string"?rw(u):u);}};}}'
        f'}});}}'
        f'var osa=Element.prototype.setAttribute;'
        f'Element.prototype.setAttribute=function(n,v){{'
        f'if(typeof n==="string"&&/^(src|href|action|poster|data-src|data-href|data-url)$/i.test(n)&&typeof v==="string"){{v=rw(v);}}'
        f'return osa.call(this,n,v);'
        f'}};'
        f'document.addEventListener("click",function(e){{'
        f'var a=e.target&&e.target.closest?e.target.closest("a[href]"):null;'
        f'if(!a)return;var r=a.getAttribute("href");'
        f'if(r&&r.startsWith("/")&&!r.startsWith("//")&&r!==p&&!r.startsWith(p+"/")){{a.setAttribute("href",rw(r));}}'
        f'}},true);'
        f'document.addEventListener("submit",function(e){{'
        f'var f=e.target;if(!f||!f.getAttribute)return;var r=f.getAttribute("action");'
        f'if(r&&r.startsWith("/")&&!r.startsWith("//")&&r!==p&&!r.startsWith(p+"/")){{f.setAttribute("action",rw(r));}}'
        f'}},true);'
        f'}})();</script>'
    )

    if "<head>" in text:
        text = text.replace("<head>", f"<head>{shim}", 1)
    elif re.search(r"<head\b[^>]*>", text, flags=re.IGNORECASE):
        text = re.sub(r"(<head\b[^>]*>)", r"\1" + shim, text, count=1, flags=re.IGNORECASE)
    elif re.search(r"<html\b[^>]*>", text, flags=re.IGNORECASE):
        text = re.sub(r"(<html\b[^>]*>)", r"\1<head>" + shim + "</head>", text, count=1, flags=re.IGNORECASE)
    else:
        text = shim + text
    return text.encode("utf-8")


def _normalize_loose_name(name: str) -> str:
    txt = unicodedata.normalize("NFKD", (name or "").strip().lower())
    txt = "".join(ch for ch in txt if not unicodedata.combining(ch))
    return re.sub(r"[_\s'’`\-]+", " ", txt).strip()


def _find_static_roots(service_dir: str, root_directory: str = "./") -> list[str]:
    roots = []
    clean_root = (root_directory or "./").strip().strip("/")
    if clean_root and clean_root != ".":
        custom_root = os.path.realpath(os.path.join(service_dir, clean_root))
        if custom_root.startswith(os.path.realpath(service_dir) + os.sep) and os.path.isdir(custom_root):
            roots.append(custom_root)
    roots.append(service_dir)
    for folder in ("dist", "build", "public", "docs", "out", "www", "web", "src", "app", "static", "templates"):
        p = os.path.join(service_dir, folder)
        if os.path.isdir(p) and p not in roots:
            roots.append(p)
    return roots


def _resolve_existing_file(base_dir: str, rel_sub: str) -> str | None:
    real_base = os.path.realpath(base_dir)
    clean_rel = rel_sub.strip("/")
    if not clean_rel:
        return None
    for variant in (clean_rel, unicodedata.normalize("NFC", clean_rel), unicodedata.normalize("NFD", clean_rel)):
        candidate = os.path.realpath(os.path.join(real_base, variant))
        if candidate.startswith(real_base + os.sep) and os.path.isfile(candidate):
            return candidate
    return None


def _build_static_response(file_path: str, script_name: str) -> Response:
    mime = _guess_mime(file_path)
    with open(file_path, "rb") as f:
        data = f.read()
    if script_name:
        if mime.startswith("text/html"):
            data = _inject_subpath_support(data, script_name)
        elif mime.startswith("text/css"):
            data = _rewrite_css_subpath(data, script_name)
        elif "javascript" in mime:
            data = _rewrite_js_subpath(data, script_name)
    resp = Response(data, mimetype=mime)
    resp.headers["Cache-Control"] = "no-cache, no-store, must-revalidate"
    return resp


def _serve_static_candidate(
    service_dir: str,
    subpath: str,
    script_name: str,
    root_directory: str = "./",
    allow_spa_fallback: bool = True,
) -> Response | None:
    if not os.path.isdir(service_dir):
        return None
    real_root = os.path.realpath(service_dir)
    clean_sub = unquote(subpath or "").strip("/")
    static_roots = _find_static_roots(service_dir, root_directory=root_directory)

    if clean_sub:
        if clean_sub == "_aistudio-iframe.js":
            return Response("/* ok */", mimetype="application/javascript; charset=utf-8")
        for base in static_roots:
            found = _resolve_existing_file(base, clean_sub)
            if found:
                return _build_static_response(found, script_name)
            real_base = os.path.realpath(base)
            dir_cand = os.path.realpath(os.path.join(real_base, clean_sub))
            if dir_cand.startswith(real_base + os.sep) and os.path.isdir(dir_cand):
                dir_index = os.path.join(dir_cand, "index.html")
                if os.path.isfile(dir_index):
                    return _build_static_response(dir_index, script_name)
            found_html = _resolve_existing_file(base, clean_sub + ".html")
            if found_html:
                return _build_static_response(found_html, script_name)
        if allow_spa_fallback and "." not in clean_sub.rsplit("/", 1)[-1]:
            for base in static_roots:
                idx = os.path.join(base, "index.html")
                if os.path.isfile(idx):
                    return _build_static_response(idx, script_name)
        return None

    for html_rel in ("index.html", "dist/index.html", "build/index.html", "public/index.html", "docs/index.html", "templates/index.html"):
        html_path = os.path.join(real_root, html_rel)
        if os.path.isfile(html_path):
            return _build_static_response(html_path, script_name)
    return None


def dispatch_deployed_service(svc: dict, subpath: str, script_name: str):
    if (svc.get("service_status") or "Live") == "Suspended":
        return Response(
            f"<html><body style='font-family:sans-serif;padding:40px;text-align:center;'><h2>Service '{html.escape(svc['name'])}' is Suspended</h2><p>Resume it from your Tanjona Deploys dashboard.</p></body></html>",
            status=503,
            mimetype="text/html; charset=utf-8",
        )

    service_dir = get_service_dir(svc["id"])
    slug = slugify_service_name(svc["name"])
    root_dir = (svc.get("root_directory") or "./").strip()
    clean_root = root_dir.strip("/")
    effective_dir = (
        os.path.join(service_dir, clean_root)
        if (clean_root and clean_root != "." and os.path.isdir(os.path.join(service_dir, clean_root)))
        else service_dir
    )

    if not os.path.isdir(service_dir) or not list_service_files(service_dir):
        if svc.get("repo_url"):
            fetch_github_repo_files(svc["repo_url"], svc.get("branch") or "main", service_dir)

    language = (svc.get("language") or "Auto").strip()
    wsgi_app = None
    entry_rel = None
    load_error = None

    if language != "Static HTML":
        entry_rel, attr_name = find_entry_file(effective_dir, svc.get("start_command") or "gunicorn main:app")
        if entry_rel and effective_dir != service_dir:
            entry_rel = os.path.relpath(os.path.join(effective_dir, entry_rel), service_dir).replace("\\", "/")
        if entry_rel:
            wsgi_app, load_error = load_wsgi_app_from_file(service_dir, entry_rel, attr_name, svc=svc)

    if wsgi_app is not None:
        sub_environ = dict(request.environ)
        for stale_key in ("RAW_URI", "REQUEST_URI", "werkzeug.request", "werkzeug.routing_exception"):
            sub_environ.pop(stale_key, None)
        sub_environ["SCRIPT_NAME"] = script_name
        clean_sub = subpath.lstrip("/")
        sub_environ["PATH_INFO"] = f"/{clean_sub}" if clean_sub else "/"

        captured = {}
        body_chunks = []

        def start_response(status, headers, exc_info=None):
            captured["status"] = status
            captured["headers"] = headers
            return body_chunks.append

        env_overrides = _parse_service_env(svc, service_dir)
        entry_dir = os.path.dirname(os.path.realpath(os.path.join(service_dir, entry_rel))) if entry_rel else service_dir
        sys_paths = _collect_service_sys_paths(service_dir, entry_dir)
        added_paths = []
        for p in sys_paths:
            if p not in sys.path:
                sys.path.insert(0, p)
                added_paths.append(p)
        try:
            with _temporary_cwd(entry_dir), _temporary_env(env_overrides), _capture_service_io(int(svc["id"]), "http"):
                result_iter = wsgi_app(sub_environ, start_response)
                try:
                    for chunk in result_iter:
                        if chunk:
                            body_chunks.append(chunk)
                finally:
                    if hasattr(result_iter, "close"):
                        result_iter.close()
        except Exception:
            append_runtime_log(int(svc["id"]), "ERROR", "http", traceback.format_exc())
            static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir, allow_spa_fallback=False)
            if static_resp is not None:
                return static_resp
            raise
        finally:
            for p in added_paths:
                if p in sys.path:
                    sys.path.remove(p)

        raw_body = b"".join(body_chunks)
        status_str = captured.get("status", "200 OK")
        status_code = int(status_str.split(" ", 1)[0])

        # Only serve static asset if main.py returned 404 AND an actual static file matches (never hijack API 404/500!)
        if status_code == 404 and clean_sub:
            static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir, allow_spa_fallback=False)
            if static_resp is not None:
                return static_resp

        resp_headers = []
        is_html_resp = False
        is_css_resp = False
        is_js_resp = False
        cookie_prefix = f"{script_name.rstrip('/')}/" if script_name else "/"
        for k, v in captured.get("headers", []):
            low_k = k.lower()
            if low_k in ("content-length", "transfer-encoding"):
                continue
            if low_k == "content-type":
                low_v = v.lower()
                is_html_resp = "text/html" in low_v
                is_css_resp = "text/css" in low_v
                is_js_resp = "javascript" in low_v
            if low_k == "location" and script_name and v.startswith("/") and not v.startswith("//"):
                prefix = script_name.rstrip("/")
                if v != prefix and not v.startswith(prefix + "/"):
                    v = f"{prefix}{v}"
            if low_k == "set-cookie" and script_name:
                v = re.sub(r"Path=/(;|$)", f"Path={cookie_prefix}\\1", v, flags=re.IGNORECASE)
            resp_headers.append((k, v))

        if script_name:
            if is_html_resp:
                raw_body = _inject_subpath_support(raw_body, script_name)
            elif is_css_resp:
                raw_body = _rewrite_css_subpath(raw_body, script_name)
            elif is_js_resp:
                raw_body = _rewrite_js_subpath(raw_body, script_name)

        return Response(raw_body, status=status_code, headers=resp_headers)

    static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir, allow_spa_fallback=True)
    if static_resp is not None:
        return static_resp

    files = list_service_files(service_dir)
    main_source = ""
    if entry_rel and os.path.isfile(os.path.join(service_dir, entry_rel)):
        with open(os.path.join(service_dir, entry_rel), "r", encoding="utf-8", errors="ignore") as f:
            main_source = f.read(32768)

    fallback_html = """<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8" /><title>{{ name }} - Live</title>
<style>body{font-family:system-ui,sans-serif;margin:0;padding:24px;background:#f8fafc;color:#0f172a}.card{max-width:900px;margin:0 auto;background:#fff;border:1px solid #cbd5e1;border-radius:10px;padding:24px}pre{background:#0f172a;color:#e2e8f0;padding:14px;border-radius:8px;overflow:auto}</style>
</head><body><div class="card">
<h1>{{ name }}</h1><p>URL: <strong>{{ service_url }}</strong> · Repo: {{ repo_url }}</p>
{% if load_error %}<p style="color:#b91c1c;background:#fef2f2;padding:10px;border-radius:6px;">{{ load_error }}</p>{% endif %}
{% if main_source %}<h3>{{ entry_rel }}</h3><pre>{{ main_source }}</pre>{% endif %}
<h3>Files ({{ files|length }})</h3><ul>{% for f in files %}<li><a href="{{ base_prefix }}{{ f }}">{{ f }}</a></li>{% endfor %}</ul>
</div></body></html>"""
    return render_template_string(
        fallback_html,
        name=svc["name"],
        service_url=svc.get("service_url") or f"https://{slug}.com/",
        repo_url=svc.get("repo_url") or "",
        entry_rel=entry_rel,
        load_error=load_error,
        main_source=main_source,
        files=files,
        base_prefix=f"{script_name}/" if script_name else "/",
    )


def find_deployed_service_by_slug(slug: str) -> dict | None:
    clean_slug = slugify_service_name(slug)
    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE kind = 'web_service' AND (lower(name) = ? OR service_uid = ?) ORDER BY id DESC LIMIT 1",
            (clean_slug, slug.strip()),
        ).fetchone()
        if row:
            return dict(row)
        rows = conn.execute("SELECT * FROM projects WHERE kind = 'web_service' ORDER BY id DESC").fetchall()
    for r in rows:
        for d in normalize_custom_domains(r["custom_domain"] or "", r["name"] or ""):
            base = (d[4:] if d.startswith("www.") else d).split(".")[0]
            if base == clean_slug or d == slug.lower().strip():
                return dict(r)
    return None


def find_deployed_service_by_host(host: str, allow_slug_fallback: bool = True) -> dict | None:
    clean_host = normalize_domain_token(host)
    if not clean_host:
        return None
    no_www = clean_host[4:] if clean_host.startswith("www.") else clean_host
    with get_db() as conn:
        rows = conn.execute("SELECT * FROM projects WHERE kind = 'web_service' ORDER BY id DESC").fetchall()
    services = [dict(r) for r in rows]

    for svc in services:
        domains = normalize_custom_domains(svc.get("custom_domain") or "", svc.get("name") or "")
        svc_url_host = normalize_domain_token(svc.get("service_url") or "")
        if svc_url_host and svc_url_host not in domains:
            domains.append(svc_url_host)
        for d in domains:
            d_no_www = d[4:] if d.startswith("www.") else d
            if clean_host == d or no_www == d_no_www:
                return svc

    if no_www.endswith(".localhost"):
        sub = no_www[:-len(".localhost")]
        if sub:
            for svc in services:
                if slugify_service_name(svc.get("name") or "") == sub:
                    return svc
                for d in normalize_custom_domains(svc.get("custom_domain") or "", svc.get("name") or ""):
                    if (d[4:] if d.startswith("www.") else d).split(".")[0] == sub:
                        return svc

    if allow_slug_fallback and "." in no_www:
        base_label = no_www.rsplit(".", 1)[0]
        for svc in services:
            if slugify_service_name(svc.get("name") or "") == base_label:
                return svc
    return None


def fetch_github_latest_commit(repo_url: str, branch: str) -> str:
    gh = parse_github_owner_repo(repo_url)
    if not gh:
        return ""
    owner, repo, _ = gh
    api_url = f"https://api.github.com/repos/{quote(owner)}/{quote(repo)}/commits/{quote(branch or 'main')}"
    try:
        headers = {"User-Agent": "Tanjona-Deployer/2.0", "Accept": "application/vnd.github+json"}
        gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
        if gh_token:
            headers["Authorization"] = f"Bearer {gh_token}"
        req = urllib.request.Request(api_url, headers=headers)
        with urllib.request.urlopen(req, timeout=8) as resp:
            return (json.loads(resp.read().decode("utf-8", errors="ignore")).get("sha") or "")[:40]
    except Exception:
        return ""


def run_render_style_deploy_pipeline(
    project_id: int,
    svc_dict: dict,
    trigger_type: str = "Initial deploy",
    clear_cache: bool = False,
    commit_ref: str = "",
) -> tuple[int, str, str, str, float, str]:
    t0 = time.time()
    service_dir = get_service_dir(project_id)
    if clear_cache:
        _safe_rmtree(service_dir)
    branch = (svc_dict.get("branch") or "main").strip() or "main"
    repo_url = (svc_dict.get("repo_url") or "").strip()
    root_dir = (svc_dict.get("root_directory") or "./").strip()
    build_cmd = (svc_dict.get("build_command") or "").strip()
    start_cmd = (svc_dict.get("start_command") or "gunicorn main:app").strip()
    language = (svc_dict.get("language") or "Auto").strip()
    name = slugify_service_name(svc_dict.get("name") or "")
    domains = normalize_custom_domains(svc_dict.get("custom_domain") or "", name)

    file_count, used_branch, logs = fetch_github_repo_files(repo_url, branch, service_dir, commit_ref=commit_ref)
    commit_sha = commit_ref or fetch_github_latest_commit(repo_url, used_branch)
    if commit_sha:
        logs.append(f"[{time.strftime('%H:%M:%S')}] Commit: {commit_sha[:7]} ({used_branch})")

    clean_root = root_dir.strip("/")
    effective_dir = (
        os.path.join(service_dir, clean_root)
        if (clean_root and clean_root != "." and os.path.isdir(os.path.join(service_dir, clean_root)))
        else service_dir
    )
    entry_rel, _ = find_entry_file(effective_dir, start_cmd)
    detected_language = ("Python 3" if entry_rel else "Static HTML") if language == "Auto" else language

    status = "Live"
    req_txt = os.path.join(effective_dir, "requirements.txt")
    if detected_language == "Python 3" and os.path.isfile(req_txt) and build_cmd and "pip install" in build_cmd and os.environ.get("ENABLE_REAL_BUILD", "1") == "1":
        pydeps_dir = os.path.join(service_dir, ".pydeps")
        if clear_cache:
            _safe_rmtree(pydeps_dir)
        try:
            logs.append(f"[{time.strftime('%H:%M:%S')}] Installing requirements into isolated .pydeps...")
            proc = subprocess.run(
                [sys.executable, "-m", "pip", "install", "-r", req_txt, "--target", pydeps_dir, "--disable-pip-version-check"],
                cwd=effective_dir, timeout=180, capture_output=True, text=True,
            )
            if proc.returncode == 0:
                logs.append(f"[{time.strftime('%H:%M:%S')}] Build dependencies installed cleanly.")
            else:
                logs.append(f"[{time.strftime('%H:%M:%S')}] Build note: {(proc.stderr or proc.stdout or '')[:300]}")
        except Exception as build_err:
            logs.append(f"[{time.strftime('%H:%M:%S')}] Build fallback (host env): {build_err}")

    logs.append(f"[{time.strftime('%H:%M:%S')}] Start Command: {start_cmd}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Entry File: {entry_rel or 'index.html (Static Root)'}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Plan: Free Forever (24h/24 Always On · No Sleep)")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Primary URL: https://{domains[0]}/")
    duration = round(time.time() - t0, 2)
    logs.append(f"[{time.strftime('%H:%M:%S')}] {status} in {duration}s")
    full_log = "\n".join(logs)

    append_runtime_log(project_id, "INFO", "deploy", full_log)
    with get_db() as conn:
        conn.execute(
            "INSERT INTO deploy_history (project_id, commit_sha, branch, status, trigger_type, duration_sec, log) VALUES (?, ?, ?, ?, ?, ?, ?)",
            (project_id, commit_sha, used_branch, status, trigger_type, duration, full_log),
        )
        conn.commit()
    record_service_event(project_id, trigger_type, f"{status} ({used_branch}@{(commit_sha or 'HEAD')[:7]}) in {duration}s")
    return file_count, used_branch, detected_language, commit_sha, duration, full_log


def serialize_project_row(row) -> dict:
    item = dict(row)
    raw_env = item.pop("env_vars_json", "[]")
    try:
        parsed_env = json.loads(raw_env or "[]")
        item["env_vars"] = [
            {"key": str(e.get("key") or ""), "value": str(e.get("value") or "")}
            for e in parsed_env
            if isinstance(e, dict) and e.get("key")
        ]
        item["env_keys"] = [e["key"] for e in item["env_vars"]]
    except (ValueError, TypeError):
        item["env_vars"] = []
        item["env_keys"] = []
    if item.get("kind") == "web_service":
        slug = slugify_service_name(item.get("name") or "")
        domains = normalize_custom_domains(item.get("custom_domain") or "", slug)
        item["custom_domain"] = ", ".join(domains)
        item["service_url"] = f"https://{domains[0]}/"
        item["custom_path"] = f"/custom/{domains[0]}/"
        item["live_path"] = f"/live/{slug}/"
        item["root_live_path"] = f"/{slug}/"
        item["file_count"] = len(list_service_files(get_service_dir(item["id"])))
    return item


def _collect_keepalive_targets() -> list[str]:
    port = (os.environ.get("PORT") or "5000").strip()
    targets: list[str] = []
    for env_key in ("APP_PUBLIC_URL", "KEEPALIVE_URL", "APP_URL"):
        val = (os.environ.get(env_key) or "").strip().rstrip("/")
        if val.startswith(("http://", "https://")):
            targets.append(f"{val}/health")
    with _KEEPALIVE_LOCK:
        for origin in sorted(_OBSERVED_PUBLIC_ORIGINS):
            targets.append(f"{origin.rstrip('/')}/health")
    targets.append(f"http://127.0.0.1:{port}/health")
    return list(dict.fromkeys(targets))


def _warm_active_services() -> None:
    try:
        with get_db() as conn:
            rows = conn.execute(
                "SELECT * FROM projects WHERE kind = 'web_service' AND COALESCE(service_status, 'Live') != 'Suspended'"
            ).fetchall()
    except Exception:
        return
    for row in rows:
        svc = dict(row)
        try:
            service_dir = get_service_dir(svc["id"])
            if not os.path.isdir(service_dir) or not list_service_files(service_dir):
                continue
            if (svc.get("language") or "Auto").strip() != "Static HTML":
                root_dir = (svc.get("root_directory") or "./").strip().strip("/")
                eff = os.path.join(service_dir, root_dir) if (root_dir and root_dir != "." and os.path.isdir(os.path.join(service_dir, root_dir))) else service_dir
                entry_rel, attr_name = find_entry_file(eff, svc.get("start_command") or "gunicorn main:app")
                if entry_rel and eff != service_dir:
                    entry_rel = os.path.relpath(os.path.join(eff, entry_rel), service_dir).replace("\\", "/")
                if entry_rel:
                    load_wsgi_app_from_file(service_dir, entry_rel, attr_name, svc=svc)
        except Exception:
            continue


def start_keepalive_worker() -> None:
    global _KEEPALIVE_STARTED, _KEEPALIVE_THREAD
    if os.environ.get("DISABLE_KEEPALIVE") == "1":
        return
    with _KEEPALIVE_LOCK:
        if _KEEPALIVE_THREAD is not None and _KEEPALIVE_THREAD.is_alive():
            _KEEPALIVE_STARTED = True
            return
        _KEEPALIVE_STARTED = True
        interval = max(30, int(os.environ.get("KEEPALIVE_INTERVAL_SEC", "120") or "120"))
        _KEEPALIVE_STATS["interval_sec"] = interval

        def _worker():
            while True:
                try:
                    for target_url in _collect_keepalive_targets():
                        try:
                            req = urllib.request.Request(target_url, headers={"User-Agent": "Tanjona-Forever-KeepAlive/2.0"})
                            with urllib.request.urlopen(req, timeout=10):
                                _KEEPALIVE_STATS["ping_count"] += 1
                                _KEEPALIVE_STATS["last_ping_at"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
                                _KEEPALIVE_STATS["last_ok_url"] = target_url
                        except Exception:
                            pass
                    _warm_active_services()
                except BaseException:
                    pass
                time.sleep(interval)

        _KEEPALIVE_THREAD = threading.Thread(target=_worker, name="tanjona-forever-keepalive", daemon=True)
        _KEEPALIVE_THREAD.start()


def generate_confirmation_code() -> str:
    return f"{secrets.randbelow(900000) + 100000}"


def hash_confirmation_code(email: str, code: str) -> str:
    secret_bytes = app.secret_key.encode("utf-8") if isinstance(app.secret_key, str) else bytes(app.secret_key)
    return hmac.new(secret_bytes, f"{email}:{code}".encode("utf-8"), hashlib.sha256).hexdigest()


def v_quote(value: str) -> bool:
    return len(value) >= 2 and value[0] == value[-1] and value[0] in ("'", '"')


def load_local_env() -> None:
    for folder in (BASE_DIR, os.getcwd()):
        for filename in (".env", ".env.txt"):
            env_path = os.path.join(folder, filename)
            if not os.path.isfile(env_path):
                continue
            try:
                with open(env_path, "r", encoding="utf-8-sig") as f:
                    for raw_line in f:
                        line = raw_line.strip()
                        if not line or line.startswith("#") or "=" not in line:
                            continue
                        key, value = line.split("=", 1)
                        key, value = key.strip(), value.strip()
                        if v_quote(value):
                            value = value[1:-1]
                        if key and not os.environ.get(key):
                            os.environ[key] = value
                return
            except OSError:
                continue


def send_confirmation_email(recipient_email: str, username: str, code: str) -> None:
    load_local_env()
    smtp_host = (os.environ.get("SMTP_HOST") or "smtp.gmail.com").strip()
    port_raw = (os.environ.get("SMTP_PORT") or "").strip()
    smtp_user = (os.environ.get("SMTP_USER") or "").strip()
    smtp_pass = os.environ.get("SMTP_PASS") or ""
    if "gmail.com" in smtp_host.lower():
        smtp_pass = smtp_pass.replace(" ", "")
    smtp_from = (os.environ.get("SMTP_FROM") or smtp_user).strip()
    if not smtp_user or not smtp_pass:
        raise RuntimeError("Email service is not configured. Set SMTP_USER and SMTP_PASS in .env.")

    msg = EmailMessage()
    msg["Subject"] = "Tanjona - Your Email Confirmation Code"
    msg["From"] = smtp_from if "<" in smtp_from else f"Tanjona <{smtp_from}>"
    msg["To"] = recipient_email
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid(domain=smtp_from.split("@")[-1] if "@" in smtp_from else None)
    msg.set_content(f"Hello {username},\nYour 6-digit Tanjona confirmation code is: {code}\nExpires in 10 minutes.\n")

    tls_ctx = ssl.create_default_context()
    ports = [int(port_raw)] if port_raw.isdigit() else [587, 465]
    last_err = None
    for port in ports:
        try:
            if port == 465:
                with smtplib.SMTP_SSL(smtp_host, port, timeout=15, context=tls_ctx) as server:
                    server.login(smtp_user, smtp_pass)
                    server.send_message(msg)
            else:
                with smtplib.SMTP(smtp_host, port, timeout=15) as server:
                    server.ehlo(); server.starttls(context=tls_ctx); server.ehlo()
                    server.login(smtp_user, smtp_pass); server.send_message(msg)
            return
        except (OSError, smtplib.SMTPException) as err:
            last_err = err
    raise RuntimeError(f"Could not connect to mail server {smtp_host} ({last_err}).")


load_local_env()
init_db()
start_keepalive_worker()


@app.before_request
def route_custom_domain():
    start_keepalive_worker()
    raw_host = (request.headers.get("X-Forwarded-Host") or request.host or "").split(",")[0]
    host = normalize_domain_token(raw_host)
    if host and host not in ("localhost", "127.0.0.1", "0.0.0.0"):
        proto = (request.headers.get("X-Forwarded-Proto") or request.scheme or "https").split(",")[0].strip()
        if proto in ("http", "https"):
            with _KEEPALIVE_LOCK:
                if len(_OBSERVED_PUBLIC_ORIGINS) < 32:
                    _OBSERVED_PUBLIC_ORIGINS.add(f"{proto}://{raw_host.strip()}")

    primary_host = normalize_domain_token(os.environ.get("PRIMARY_HOST") or "")
    if not host or host in ("localhost", "127.0.0.1", "0.0.0.0") or host == primary_host:
        return None

    is_platform_host = any(host.endswith(suf) for suf in PLATFORM_HOSTS_SUFFIXES)
    svc = find_deployed_service_by_host(host, allow_slug_fallback=not is_platform_host)
    if svc:
        return dispatch_deployed_service(svc, request.path.lstrip("/"), script_name="")
    return None


@app.route("/health")
@app.route("/ping")
@app.route("/keepalive")
def health():
    start_keepalive_worker()
    return jsonify({
        "status": "alive",
        "sleep_mode": "disabled_forever",
        "mode": "Free Forever (24h/24)",
        "instance_type": "Free",
        "uptime_seconds": int(time.time() - APP_START_TIME),
        "keepalive": dict(_KEEPALIVE_STATS),
    }), 200


@app.route("/api/keepalive/status")
def api_keepalive_status():
    start_keepalive_worker()
    with _KEEPALIVE_LOCK:
        origins = sorted(_OBSERVED_PUBLIC_ORIGINS)
    return jsonify({
        "ok": True,
        "never_sleeps": True,
        "uptime_seconds": int(time.time() - APP_START_TIME),
        "observed_origins": origins,
        "stats": dict(_KEEPALIVE_STATS),
    }), 200


def _render_tanjona_page(forced_page: int | None = None, forced_tab: str = "project", srv_uid: str = "", section: str = "deploys"):
    current_user = session.get("user_email") or ""
    current_name = session.get("user_name") or ""
    if forced_page is not None:
        initial_page = 0 if (forced_page == 3 and not current_user) else forced_page
    else:
        initial_page = 3 if current_user else 0
    return render_template_string(
        INDEX_HTML,
        initial_page=initial_page,
        initial_tab=forced_tab,
        initial_srv=srv_uid,
        initial_section=section,
        user_email=current_user,
        raw_username=current_name,
        header_initial=current_user[0].upper() if current_user else "?",
    )


@app.route("/_aistudio-iframe.js")
def ignore_aistudio_iframe_js():
    return Response("/* ok */", mimetype="application/javascript; charset=utf-8")


@app.route("/")
def index():
    return _render_tanjona_page(None, "project")


@app.route("/login")
def page_login():
    return _render_tanjona_page(0, "project")


@app.route("/signup")
def page_signup():
    return _render_tanjona_page(1, "project")


@app.route("/verify")
def page_verify():
    return _render_tanjona_page(2, "project")


@app.route("/workspace")
@app.route("/projects")
def page_workspace():
    return _render_tanjona_page(3, "project")


@app.route("/web-service")
def page_web_service():
    return _render_tanjona_page(3, "web_service")


@app.route("/deploys")
def page_deploys():
    return _render_tanjona_page(3, "deploys")


@app.route("/web/<srv_uid>", defaults={"section": "deploys"})
@app.route("/web/<srv_uid>/<section>")
def page_render_service_dashboard(srv_uid: str, section: str):
    valid = section if section in ("deploys", "events", "logs", "environment", "files", "settings") else "deploys"
    return _render_tanjona_page(3, "deploys", srv_uid=srv_uid, section=valid)


@app.route("/live/<slug>", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/live/<slug>/", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/live/<slug>/<path:subpath>", methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
def live_service(slug: str, subpath: str):
    if request.path == f"/live/{slug}" and request.method in ("GET", "HEAD"):
        qs = request.query_string.decode("utf-8", errors="ignore")
        return redirect(f"/live/{slug}/" + (f"?{qs}" if qs else ""), code=302)
    svc = find_deployed_service_by_slug(slug)
    if not svc:
        return jsonify({"ok": False, "error": f"Deployed service '{slug}' not found."}), 404
    return dispatch_deployed_service(svc, subpath, script_name=f"/live/{slug}")


@app.route("/custom/<domain>", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/custom/<domain>/", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/custom/<domain>/<path:subpath>", methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
def custom_domain_route(domain: str, subpath: str):
    if request.path == f"/custom/{domain}" and request.method in ("GET", "HEAD"):
        qs = request.query_string.decode("utf-8", errors="ignore")
        return redirect(f"/custom/{domain}/" + (f"?{qs}" if qs else ""), code=302)
    svc = find_deployed_service_by_host(domain, allow_slug_fallback=True) or find_deployed_service_by_slug(domain)
    if not svc:
        return jsonify({"ok": False, "error": f"Custom domain '{domain}' is not bound to any service."}), 404
    return dispatch_deployed_service(svc, subpath, script_name=f"/custom/{domain}")


@app.route("/api/github/search", methods=["GET"])
def api_github_search():
    if not session.get("user_email"):
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    query = (request.args.get("q") or "").strip()
    if not query:
        return jsonify({"ok": True, "repos": []}), 200
    api_url = f"https://api.github.com/search/repositories?q={quote(query)}&per_page=8"
    headers = {"User-Agent": "Tanjona-Deployer/2.0", "Accept": "application/vnd.github+json"}
    gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
    if gh_token:
        headers["Authorization"] = f"Bearer {gh_token}"
    try:
        with urllib.request.urlopen(urllib.request.Request(api_url, headers=headers), timeout=10) as resp:
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
        repos = [
            {
                "full_name": item.get("full_name") or "",
                "html_url": item.get("html_url") or "",
                "description": item.get("description") or "",
                "default_branch": item.get("default_branch") or "main",
            }
            for item in (payload.get("items") or []) if item.get("html_url")
        ]
        return jsonify({"ok": True, "repos": repos}), 200
    except Exception as err:
        return jsonify({"ok": False, "error": f"GitHub search failed: {err}"}), 502


@app.route("/api/signup", methods=["POST"])
def api_signup():
    data = request.get_json(silent=True) or {}
    username = (data.get("username") or "").strip()
    email = (data.get("email") or "").strip().lower()
    password = data.get("password") or ""
    if len(username) < 2:
        return jsonify({"ok": False, "error": "Please enter a valid username (at least 2 characters)."}), 400
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
        return jsonify({"ok": False, "error": "Please enter a valid email address."}), 400
    if not is_valid_password(password):
        return jsonify({"ok": False, "error": "Password must be at least 5 characters with 4 letters and 1 digit."}), 400

    with get_db() as conn:
        if conn.execute("SELECT id FROM users WHERE email = ?", (email,)).fetchone():
            return jsonify({"ok": False, "error": "An account with this email already exists."}), 409

    code = generate_confirmation_code()
    try:
        send_confirmation_email(email, username, code)
    except Exception as err:
        return jsonify({"ok": False, "error": str(err)}), 500

    with get_db() as conn:
        conn.execute(
            """
            INSERT INTO pending_signups (email, username, password_hash, code_hash, expires_at, attempts)
            VALUES (?, ?, ?, ?, ?, 0)
            ON CONFLICT(email) DO UPDATE SET username=excluded.username, password_hash=excluded.password_hash,
                code_hash=excluded.code_hash, expires_at=excluded.expires_at, attempts=0
            """,
            (email, username, generate_password_hash(password), hash_confirmation_code(email, code), time.time() + 600),
        )
        conn.commit()
    return jsonify({"ok": True, "email": email, "target_index": 2}), 200


@app.route("/api/verify-code", methods=["POST"])
def api_verify_code():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()
    code = (data.get("code") or "").strip()
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email) or not re.match(r"^\d{6}$", code):
        return jsonify({"ok": False, "error": "Invalid email or 6-digit code."}), 400
    with get_db() as conn:
        pending = conn.execute("SELECT * FROM pending_signups WHERE email = ?", (email,)).fetchone()
        if not pending:
            return jsonify({"ok": False, "error": "No pending sign-up found."}), 400
        if time.time() > pending["expires_at"]:
            return jsonify({"ok": False, "error": "Confirmation code expired."}), 400
        if pending["attempts"] >= 5:
            return jsonify({"ok": False, "error": "Too many attempts. Click Resend code."}), 429
        if not secrets.compare_digest(hash_confirmation_code(email, code), pending["code_hash"]):
            conn.execute("UPDATE pending_signups SET attempts = attempts + 1 WHERE email = ?", (email,))
            conn.commit()
            return jsonify({"ok": False, "error": "Invalid confirmation code."}), 400
        conn.execute("INSERT INTO users (username, email, password_hash) VALUES (?, ?, ?)", (pending["username"], pending["email"], pending["password_hash"]))
        conn.execute("DELETE FROM pending_signups WHERE email = ?", (email,))
        conn.commit()
    return jsonify({"ok": True, "username": pending["username"], "email": pending["email"], "target_index": 0}), 201


@app.route("/api/resend-code", methods=["POST"])
def api_resend_code():
    email = ((request.get_json(silent=True) or {}).get("email") or "").strip().lower()
    with get_db() as conn:
        pending = conn.execute("SELECT email, username FROM pending_signups WHERE email = ?", (email,)).fetchone()
    if not pending:
        return jsonify({"ok": False, "error": "No pending sign-up found."}), 400
    new_code = generate_confirmation_code()
    try:
        send_confirmation_email(pending["email"], pending["username"], new_code)
    except Exception as err:
        return jsonify({"ok": False, "error": str(err)}), 500
    with get_db() as conn:
        conn.execute("UPDATE pending_signups SET code_hash = ?, expires_at = ?, attempts = 0 WHERE email = ?", (hash_confirmation_code(pending["email"], new_code), time.time() + 600, pending["email"]))
        conn.commit()
    return jsonify({"ok": True, "email": pending["email"]}), 200


@app.route("/api/login", methods=["POST"])
def api_login():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()
    password = data.get("password") or ""
    if not email or not password or not is_valid_password(password):
        return jsonify({"ok": False, "error": "Please enter a valid email and password."}), 400
    with get_db() as conn:
        user = conn.execute("SELECT id, username, email, password_hash FROM users WHERE email = ?", (email,)).fetchone()
    if not user or not check_password_hash(user["password_hash"], password):
        return jsonify({"ok": False, "error": "Incorrect email or password."}), 401
    session["user_email"] = user["email"]
    session["user_name"] = user["username"] or ""
    return jsonify({"ok": True, "username": user["username"] or "", "email": user["email"], "target_index": 3}), 200


@app.route("/api/logout", methods=["POST"])
def api_logout():
    session.pop("user_email", None)
    session.pop("user_name", None)
    return jsonify({"ok": True, "target_index": 0}), 200


@app.route("/api/projects", methods=["GET", "POST"])
def api_projects():
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    if request.method == "GET":
        with get_db() as conn:
            rows = conn.execute("SELECT * FROM projects WHERE user_email = ? ORDER BY id DESC", (user_email,)).fetchall()
        return jsonify({"ok": True, "projects": [serialize_project_row(r) for r in rows]}), 200

    data = request.get_json(silent=True) or {}
    kind = "web_service" if data.get("kind") == "web_service" else "project"
    repo_url = (data.get("repo_url") or "").strip()
    if re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", repo_url):
        repo_url = f"https://github.com/{repo_url}"
    provider = (data.get("provider") or "").strip()[:40]
    name = (data.get("name") or "").strip()

    service_uid = generate_service_uid() if kind == "web_service" else ""
    service_url, custom_domain_str, language, branch, region = "", "", "Auto", "main", "Oregon"
    build_command, start_command, instance_type, env_vars_json, deploy_log = "", "", "Free", "[]", ""
    root_directory, health_check_path, auto_deploy = "./", "/", "Yes"

    if kind == "web_service":
        parsed = urlparse(repo_url)
        if parsed.scheme not in ("http", "https") or not parsed.netloc or len(repo_url) > 255:
            return jsonify({"ok": False, "error": "Please enter a valid http(s) repository URL."}), 400
        name = slugify_service_name(name) if name else extract_repo_name(repo_url)
        domains = normalize_custom_domains(data.get("custom_domain") or "", name)
        custom_domain_str = ", ".join(domains)
        service_url = f"https://{domains[0]}/"
        language = (data.get("language") or "Auto").strip()[:40] or "Auto"
        branch = (data.get("branch") or "main").strip()[:80] or "main"
        root_directory = (data.get("root_directory") or "./").strip()[:120] or "./"
        health_check_path = (data.get("health_check_path") or "/").strip()[:120] or "/"
        auto_deploy = "No" if str(data.get("auto_deploy") or "Yes").strip().lower() == "no" else "Yes"
        region = (data.get("region") or "Oregon").strip()[:40] or "Oregon"
        build_command = (data.get("build_command") or "pip install -r requirements.txt").strip()[:200]
        start_command = (data.get("start_command") or "gunicorn main:app").strip()[:200]
        clean_env_vars = [
            {"key": str(e.get("key") or "").strip()[:64], "value": str(e.get("value") or "")[:256]}
            for e in (data.get("env_vars") or [])[:30]
            if isinstance(e, dict) and str(e.get("key") or "").strip()
        ]
        env_vars_json = json.dumps(clean_env_vars)
    else:
        if not name or len(name) > 80:
            return jsonify({"ok": False, "error": "Please enter a valid name (1 to 80 characters)."}), 400

    with get_db() as conn:
        cur = conn.execute(
            """
            INSERT INTO projects (
                user_email, name, kind, service_uid, repo_url, provider, service_url, custom_domain,
                language, branch, region, build_command, start_command, instance_type,
                env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy, service_status
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'Live')
            """,
            (
                user_email, name, kind, service_uid, repo_url, provider, service_url, custom_domain_str,
                language, branch, region, build_command, start_command, instance_type,
                env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
            ),
        )
        conn.commit()
        project_id = cur.lastrowid

    if kind == "web_service":
        svc_payload = {
            "id": project_id, "name": name, "repo_url": repo_url, "custom_domain": custom_domain_str,
            "language": language, "branch": branch, "root_directory": root_directory,
            "build_command": build_command, "start_command": start_command,
            "health_check_path": health_check_path, "auto_deploy": auto_deploy,
        }
        _, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
            project_id, svc_payload, trigger_type="Initial deploy", clear_cache=False
        )
        with get_db() as conn:
            conn.execute(
                "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ? WHERE id = ?",
                (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
            )
            conn.commit()

    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(row)}), 201


@app.route("/api/projects/<int:project_id>/domain", methods=["PATCH"])
def api_update_project_domain(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    raw_domain = ((request.get_json(silent=True) or {}).get("custom_domain") or "").strip()
    domains = normalize_custom_domains(raw_domain, row["name"])
    custom_domain_str = ", ".join(domains)
    service_url = f"https://{domains[0]}/"
    with get_db() as conn:
        conn.execute("UPDATE projects SET custom_domain = ?, service_url = ? WHERE id = ?", (custom_domain_str, service_url, project_id))
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    record_service_event(project_id, "Domain updated", f"Primary domain set to {service_url}")
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/domain-status", methods=["GET"])
def api_project_domain_status(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT id, name, custom_domain FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    domains = normalize_custom_domains(row["custom_domain"] or "", row["name"])
    primary = domains[0]
    local_ready, public_ready = False, False
    try:
        ip = socket.gethostbyname(primary)
        local_ready = ip in ("127.0.0.1", "::1", "0.0.0.0")
        public_ready = ip not in ("", "127.0.0.1", "0.0.0.0")
    except OSError:
        pass
    port = os.environ.get("PORT", "5000")
    setup_instructions = (
        f"# 1. DNS A / CNAME record\n{primary} -> <SERVER_IP>\n\n"
        f"# 2. Caddyfile (Automatic HTTPS for https://{primary}/)\n{primary}, www.{primary} {{\n    reverse_proxy 127.0.0.1:{port}\n}}\n\n"
        f"# 3. Local hosts file test\n127.0.0.1  {primary}  www.{primary}"
    )
    return jsonify({"ok": True, "primary_domain": primary, "domains": domains, "local_ready": local_ready, "public_ready": public_ready, "setup_instructions": setup_instructions}), 200


@app.route("/api/projects/<int:project_id>/sync", methods=["POST"])
def api_sync_project(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    file_count, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, dict(row), trigger_type="GitHub sync", clear_cache=False
    )
    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ? WHERE id = ?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    return jsonify({"ok": True, "file_count": file_count, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/files", methods=["GET"])
def api_project_files(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        if not conn.execute("SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone():
            return jsonify({"ok": False, "error": "Web service not found."}), 404
    return jsonify({"ok": True, "files": list_service_files(get_service_dir(project_id))}), 200


@app.route("/api/projects/<int:project_id>/file", methods=["GET"])
def api_project_file_content(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    rel_path = (request.args.get("path") or "").strip().lstrip("/\\")
    if not rel_path:
        return jsonify({"ok": False, "error": "Missing file path."}), 400
    with get_db() as conn:
        if not conn.execute("SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone():
            return jsonify({"ok": False, "error": "Web service not found."}), 404
    service_dir = os.path.realpath(get_service_dir(project_id))
    target_path = os.path.realpath(os.path.join(service_dir, rel_path))
    if not target_path.startswith(service_dir + os.sep) or not os.path.isfile(target_path):
        return jsonify({"ok": False, "error": "File not found."}), 404
    with open(target_path, "rb") as f:
        return jsonify({"ok": True, "path": rel_path, "content": f.read(512 * 1024).decode("utf-8", errors="replace")}), 200


@app.route("/api/projects/<int:project_id>", methods=["DELETE"])
def api_delete_project(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        cur = conn.execute("DELETE FROM projects WHERE id = ? AND user_email = ?", (project_id, user_email))
        conn.execute("DELETE FROM deploy_history WHERE project_id = ?", (project_id,))
        conn.execute("DELETE FROM service_events WHERE project_id = ?", (project_id,))
        conn.commit()
        if cur.rowcount == 0:
            return jsonify({"ok": False, "error": "Project not found."}), 404
    service_dir = get_service_dir(project_id)
    _safe_rmtree(service_dir)
    _LOADED_APPS_CACHE.pop(service_dir, None)
    _purge_service_modules(service_dir)
    return jsonify({"ok": True}), 200


@app.route("/api/projects/<int:project_id>/deploys", methods=["GET"])
def api_project_deploy_history(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        if not conn.execute("SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone():
            return jsonify({"ok": False, "error": "Web service not found."}), 404
        rows = conn.execute("SELECT id, commit_sha, branch, status, trigger_type, duration_sec, created_at FROM deploy_history WHERE project_id = ? ORDER BY id DESC LIMIT 25", (project_id,)).fetchall()
    return jsonify({"ok": True, "deploys": [dict(r) for r in rows]}), 200


@app.route("/api/projects/<int:project_id>/events", methods=["GET"])
def api_project_events(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        if not conn.execute("SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone():
            return jsonify({"ok": False, "error": "Web service not found."}), 404
        rows = conn.execute("SELECT id, event_type, detail, created_at FROM service_events WHERE project_id = ? ORDER BY id DESC LIMIT 30", (project_id,)).fetchall()
    return jsonify({"ok": True, "events": [dict(r) for r in rows]}), 200


@app.route("/api/projects/<int:project_id>/logs", methods=["GET"])
def api_project_logs(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT deploy_log FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    with _LOG_LOCK:
        runtime = list(_SERVICE_RUNTIME_LOGS.get(project_id, []))
    return jsonify({"ok": True, "build_log": row["deploy_log"] or "", "runtime_logs": runtime}), 200


@app.route("/api/projects/<int:project_id>/redeploy", methods=["POST"])
def api_project_redeploy(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    data = request.get_json(silent=True) or {}
    clear_cache = bool(data.get("clear_cache"))
    commit_ref = (data.get("commit_sha") or "").strip()[:80]
    trigger = "Clear cache & deploy" if clear_cache else (f"Manual deploy ({commit_ref[:7]})" if commit_ref else "Manual deploy")
    file_count, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, dict(row), trigger_type=trigger, clear_cache=clear_cache, commit_ref=commit_ref
    )
    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ?, service_status = 'Live' WHERE id = ?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    return jsonify({"ok": True, "file_count": file_count, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/rollback/<int:deploy_id>", methods=["POST"])
def api_project_rollback(project_id: int, deploy_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
        target_deploy = conn.execute("SELECT * FROM deploy_history WHERE id = ? AND project_id = ?", (deploy_id, project_id)).fetchone()
    if not row or not target_deploy:
        return jsonify({"ok": False, "error": "Deploy target not found."}), 404
    sha = (target_deploy["commit_sha"] or "").strip()
    svc_dict = dict(row)
    svc_dict["branch"] = target_deploy["branch"] or svc_dict.get("branch") or "main"
    _, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, svc_dict, trigger_type=f"Rollback to {(sha or 'HEAD')[:7]}", clear_cache=False, commit_ref=sha
    )
    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ?, service_status = 'Live', auto_deploy = 'No' WHERE id = ?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/toggle-suspend", methods=["POST"])
def api_project_toggle_suspend(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT id, service_status FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
        if not row:
            return jsonify({"ok": False, "error": "Web service not found."}), 404
        new_status = "Live" if (row["service_status"] or "Live") == "Suspended" else "Suspended"
        conn.execute("UPDATE projects SET service_status = ? WHERE id = ?", (new_status, project_id))
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    record_service_event(project_id, f"Service {new_status}", f"Service status changed to {new_status}")
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/settings", methods=["PATCH"])
def api_project_update_settings(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'", (project_id, user_email)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    data = request.get_json(silent=True) or {}
    branch = (data.get("branch") or row["branch"] or "main").strip()[:80]
    root_dir = (data.get("root_directory") or row["root_directory"] or "./").strip()[:120] or "./"
    build_cmd = (data.get("build_command") if data.get("build_command") is not None else row["build_command"] or "").strip()[:200]
    start_cmd = (data.get("start_command") if data.get("start_command") is not None else row["start_command"] or "").strip()[:200]
    health_path = (data.get("health_check_path") or row["health_check_path"] or "/").strip()[:120] or "/"
    auto_deploy = "No" if str(data.get("auto_deploy") or "Yes").strip().lower() == "no" else "Yes"

    raw_env_vars = data.get("env_vars")
    clean_env_vars = [
        {"key": str(e.get("key") or "").strip()[:64], "value": str(e.get("value") or "")[:256]}
        for e in (raw_env_vars or [])[:30]
        if isinstance(e, dict) and str(e.get("key") or "").strip()
    ] if isinstance(raw_env_vars, list) else None
    env_vars_json = json.dumps(clean_env_vars) if clean_env_vars is not None else row["env_vars_json"]

    svc_payload = dict(row)
    svc_payload.update({"branch": branch, "root_directory": root_dir, "build_command": build_cmd, "start_command": start_cmd, "health_check_path": health_path, "auto_deploy": auto_deploy})
    _, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, svc_payload, trigger_type="Settings & Env update", clear_cache=False
    )
    _LOADED_APPS_CACHE.pop(get_service_dir(project_id), None)

    with get_db() as conn:
        conn.execute(
            """
            UPDATE projects
            SET branch=?, root_directory=?, build_command=?, start_command=?, health_check_path=?, auto_deploy=?,
                env_vars_json=?, language=?, deploy_log=?, last_commit_sha=?, build_duration_sec=?, service_status='Live'
            WHERE id=?
            """,
            (used_branch, root_dir, build_cmd, start_cmd, health_path, auto_deploy, env_vars_json, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
        updated = conn.execute("SELECT * FROM projects WHERE id = ?", (project_id,)).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/webhooks/github/<int:project_id>", methods=["POST"])
def api_github_webhook(project_id: int):
    with get_db() as conn:
        row = conn.execute("SELECT * FROM projects WHERE id = ? AND kind = 'web_service'", (project_id,)).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    svc = dict(row)
    if (svc.get("auto_deploy") or "Yes") != "Yes":
        return jsonify({"ok": True, "skipped": "Auto-Deploy is disabled."}), 200
    _, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, svc, trigger_type="GitHub Auto-Deploy", clear_cache=False
    )
    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch=?, language=?, deploy_log=?, last_commit_sha=?, build_duration_sec=? WHERE id=?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
    return jsonify({"ok": True, "commit": commit_sha}), 200


@app.route("/<slug>", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/<slug>/", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/<slug>/<path:subpath>", methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
def root_slug_fallback(slug: str, subpath: str):
    reserved = {"api", "live", "custom", "web", "health", "ping", "keepalive", "login", "signup", "verify", "workspace", "projects", "web-service", "deploys", "favicon.ico", "_aistudio-iframe.js"}
    if slug.lower() in reserved:
        return jsonify({"ok": False, "error": "Not found."}), 404
    svc = find_deployed_service_by_slug(slug) or find_deployed_service_by_host(slug, allow_slug_fallback=True)
    if not svc:
        return _render_tanjona_page(None, "project")
    if request.path == f"/{slug}" and request.method in ("GET", "HEAD"):
        qs = request.query_string.decode("utf-8", errors="ignore")
        return redirect(f"/{slug}/" + (f"?{qs}" if qs else ""), code=302)
    return dispatch_deployed_service(svc, subpath, script_name=f"/{slug}")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    is_debug = os.environ.get("FLASK_DEBUG") == "1"
    app.run(host="0.0.0.0", port=port, debug=is_debug, use_reloader=is_debug)
