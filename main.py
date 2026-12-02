# -*- coding: utf-8 -*-
from __future__ import annotations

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
    if len(env_secret) >= 16 and env_secret != "123456":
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
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
DB_PATH = os.path.join(BASE_DIR, "tanjona.db")
DEPLOYMENTS_DIR = os.path.join(BASE_DIR, "deployments")
APP_START_TIME = time.time()

_DEPLOY_LOCK = threading.Lock()
_RUNTIME_LOCK = threading.RLock()
_ENV_LOCK = threading.RLock()
_LOADED_APPS_CACHE = {}
_KEEPALIVE_STARTED = False
_KEEPALIVE_LOCK = threading.Lock()
_KEEPALIVE_THREAD = None
_OBSERVED_PUBLIC_ORIGINS = set()
_KEEPALIVE_STATS = {
    "ping_count": 0,
    "last_ping_at": None,
    "last_ok_url": None,
    "interval_sec": 120,
    "mode": "24h/24 Forever (No Sleep)",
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
    ".onrender.com",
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

INDEX_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=5.0, viewport-fit=cover" />
  <meta name="theme-color" content="#eb943d" />
  <meta name="mobile-web-app-capable" content="yes" />
  <title>Tanjona - Login &amp; Sign Up</title>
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
      --ws-blue: #0078d4;
      --safe-top: env(safe-area-inset-top, 0px);
      --safe-bottom: env(safe-area-inset-bottom, 0px);
      --safe-left: env(safe-area-inset-left, 0px);
      --safe-right: env(safe-area-inset-right, 0px);
    }

    * {
      box-sizing: border-box;
      -webkit-tap-highlight-color: transparent;
    }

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

    .push-button-top:active {
      transform: scale(0.95);
      background: rgba(255, 255, 255, 0.15);
    }

    .account-menu-anchor {
      position: relative;
      max-width: calc(100% - 64px);
    }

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
      -webkit-backdrop-filter: blur(8px);
      transition: background-color 0.15s ease, border-color 0.15s ease;
    }

    .top-account-btn:hover {
      background: rgba(0, 0, 0, 0.62);
      border-color: rgba(255, 255, 255, 0.45);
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

    .avatar-circle.signed-in {
      background-color: #bbf7d0;
      color: #064e3b;
    }

    .top-email-text {
      font-size: clamp(0.8rem, 2.6vw, 0.92rem);
      font-weight: 500;
      color: #ffffff;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }

    .account-popover {
      display: none;
      position: absolute;
      top: calc(100% + 8px);
      right: 0;
      width: min(calc(100vw - 28px), 300px);
      background: #ffffff;
      color: #0f172a;
      border: 1px solid #e2e8f0;
      border-radius: 20px;
      box-shadow: 0 16px 40px rgba(0, 0, 0, 0.35);
      padding: 16px;
      z-index: 50;
      flex-direction: column;
      gap: 12px;
    }

    .account-popover.open {
      display: flex;
      animation: stackFadeIn 0.16s cubic-bezier(0.16, 1, 0.3, 1);
    }

    .popover-profile {
      display: flex;
      flex-direction: column;
      align-items: center;
      text-align: center;
      gap: 6px;
      padding: 10px 8px;
      background: #f8fafc;
      border-radius: 14px;
      border: 1px solid #e2e8f0;
    }

    .popover-avatar-lg {
      width: 52px;
      height: 52px;
      border-radius: 50%;
      background-color: #e2e8f0;
      color: #0f172a;
      font-size: 20px;
      font-weight: 700;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      text-transform: uppercase;
    }

    .popover-avatar-lg.signed-in {
      background-color: #bbf7d0;
      color: #064e3b;
    }

    .popover-name {
      font-size: 1rem;
      font-weight: 700;
      color: #0f172a;
      word-break: break-word;
    }

    .popover-email {
      font-size: 0.82rem;
      color: #475569;
      word-break: break-all;
    }

    .popover-actions {
      display: flex;
      flex-direction: column;
      gap: 8px;
    }

    .popover-btn {
      width: 100%;
      min-height: 44px;
      padding: 10px 14px;
      border-radius: 12px;
      border: 1px solid #cbd5e1;
      background: #ffffff;
      color: #0f172a;
      font-size: 0.9rem;
      font-weight: 600;
      cursor: pointer;
      text-align: center;
      transition: background-color 0.15s ease;
    }

    .popover-btn:hover { background: #f1f5f9; }
    .popover-btn.primary { background: #0f172a; color: #ffffff; border-color: #0f172a; }
    .popover-btn.primary:hover { background: #1e293b; }
    .popover-btn.danger { color: #b91c1c; border-color: #fecaca; background: #fef2f2; }
    .popover-btn.danger:hover { background: #fee2e2; }

    .stacked-widget {
      flex: 1;
      width: 100%;
      max-width: 1120px;
      margin: 0 auto;
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 12px 0;
    }

    .stack-page {
      display: none;
      width: 100%;
      max-width: 720px;
      margin: 0 auto;
      animation: stackFadeIn 0.22s cubic-bezier(0.16, 1, 0.3, 1);
    }

    .stack-page.workspace-page {
      max-width: 1080px;
      align-self: stretch;
    }

    .stack-page.active {
      display: flex;
      flex-direction: column;
      gap: clamp(16px, 3vh, 26px);
    }

    .stack-page.workspace-page.active {
      gap: 12px;
    }

    @keyframes stackFadeIn {
      from { opacity: 0; transform: translateY(6px); }
      to { opacity: 1; transform: translateY(0); }
    }

    .title-box {
      align-self: center;
      width: min(100%, 320px);
      min-height: clamp(56px, 9vh, 71px);
      background-color: var(--glass-bg);
      border: 1px solid var(--glass-border);
      border-radius: 14px;
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 10px 20px;
      backdrop-filter: blur(8px);
      -webkit-backdrop-filter: blur(8px);
    }

    .title-box h1 {
      margin: 0;
      font-size: clamp(1.3rem, 4.4vw, 1.85rem);
      font-weight: 700;
      letter-spacing: 0.05em;
      color: #ffffff;
      text-align: center;
    }

    .form-grid {
      width: 100%;
      display: flex;
      flex-direction: column;
      gap: clamp(14px, 2.5vh, 22px);
      background: rgba(0, 0, 0, 0.22);
      border: 1px solid rgba(255, 255, 255, 0.16);
      border-radius: 16px;
      padding: clamp(16px, 4vw, 28px);
      backdrop-filter: blur(6px);
    }

    .field-row {
      display: grid;
      grid-template-columns: 1fr;
      gap: 8px;
      align-items: center;
    }

    @media (min-width: 600px) {
      .field-row {
        grid-template-columns: minmax(170px, 220px) 1fr;
        gap: 16px;
      }
    }

    .qt-label {
      background: transparent;
      color: var(--label-magenta);
      font-size: clamp(1.05rem, 3.6vw, 1.4rem);
      font-weight: 700;
      text-shadow: 0 1px 4px rgba(0, 0, 0, 0.75);
      line-height: 1.25;
    }

    .qt-line-edit {
      width: 100%;
      min-height: 48px;
      height: clamp(48px, 6.5vh, 54px);
      padding: 10px 14px;
      font-size: 16px;
      color: #111827;
      background: rgba(255, 255, 255, 0.95);
      border: 2px solid rgba(0, 0, 0, 0.25);
      border-radius: 10px;
      outline: none;
      transition: border-color 0.15s ease, box-shadow 0.15s ease;
    }

    .qt-line-edit:focus {
      border-color: rgb(0, 255, 255);
      box-shadow: 0 0 0 3px rgba(0, 255, 255, 0.3);
    }

    .otp-input {
      letter-spacing: 0.35em;
      font-weight: 700;
      text-align: center;
      font-size: 1.25rem;
    }

    .password-wrap {
      position: relative;
      width: 100%;
      display: flex;
      align-items: center;
    }

    .password-wrap .qt-line-edit {
      padding-right: 64px;
    }

    .toggle-pwd {
      position: absolute;
      right: 6px;
      min-height: 36px;
      padding: 4px 10px;
      border: none;
      border-radius: 6px;
      background: rgba(15, 23, 42, 0.1);
      color: #0f172a;
      font-size: 12px;
      font-weight: 600;
      cursor: pointer;
    }

    .pwd-hint {
      font-size: 0.85rem;
      color: rgba(255, 255, 255, 0.88);
      margin-top: 6px;
      line-height: 1.35;
    }

    .pwd-hint.valid {
      color: rgb(0, 255, 140);
      font-weight: 600;
    }

    .verify-subtitle {
      margin: 0;
      text-align: center;
      font-size: clamp(0.95rem, 3vw, 1.05rem);
      color: #ffffff;
      line-height: 1.45;
    }

    .verify-email-highlight {
      color: var(--link-cyan);
      font-weight: 700;
      word-break: break-all;
    }

    .action-row {
      display: grid;
      grid-template-columns: 1fr;
      margin-top: 4px;
    }

    @media (min-width: 600px) {
      .action-row {
        grid-template-columns: minmax(170px, 220px) 1fr;
        gap: 16px;
      }
      .action-row .cmd-btn {
        grid-column: 2;
      }
    }

    .cmd-btn {
      width: 100%;
      min-height: 48px;
      border-radius: 10px;
      border: 3px solid #000000;
      background-color: var(--btn-green);
      color: #000000;
      font-size: clamp(1rem, 3.2vw, 1.15rem);
      font-weight: 700;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      transition: transform 0.12s ease, filter 0.15s ease;
    }

    .cmd-btn:hover { filter: brightness(0.95); }
    .cmd-btn:active { transform: scale(0.985); }
    .cmd-btn:disabled { opacity: 0.65; cursor: wait; }

    .account-footer {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: center;
      gap: 8px 12px;
      padding-top: 6px;
      text-align: center;
    }

    .account-question {
      font-size: clamp(0.95rem, 3vw, 1.15rem);
      color: #ffffff;
      text-shadow: 0 1px 3px rgba(0, 0, 0, 0.75);
    }

    .signup-link-btn {
      min-height: 44px;
      padding: 6px 14px;
      background: transparent;
      border: 1px solid rgba(0, 255, 255, 0.45);
      border-radius: 8px;
      color: var(--link-cyan);
      font-size: clamp(0.95rem, 3vw, 1.15rem);
      font-weight: 700;
      cursor: pointer;
      text-shadow: 0 1px 3px rgba(0, 0, 0, 0.8);
    }

    .feedback-msg {
      display: none;
      padding: 10px 14px;
      border-radius: 10px;
      font-size: 0.92rem;
      font-weight: 600;
      text-align: center;
    }

    .feedback-msg.error {
      display: block;
      background: rgba(220, 38, 38, 0.92);
      color: #ffffff;
      border: 1px solid rgba(255, 255, 255, 0.35);
    }

    .feedback-msg.success {
      display: block;
      background: rgba(22, 163, 74, 0.92);
      color: #ffffff;
      border: 1px solid rgba(255, 255, 255, 0.35);
    }

    /* tanjona2 / tanjona4 / tanjona5 / Deploys workspace */
    .tanjona2-toolbar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 12px;
    }

    .tanjona2-nav-btn {
      min-height: 44px;
      padding: 6px 18px;
      background: #f1f5f9;
      color: #0f172a;
      border: 1px solid #334155;
      border-radius: 6px;
      font-family: "Yu Gothic UI Light", "Segoe UI", Roboto, sans-serif;
      font-size: clamp(1rem, 2.8vw, 1.25rem);
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
    }

    .tanjona2-nav-btn.active {
      background: #ffffff;
      border: 2px solid #000000;
      font-weight: 600;
    }

    .tanjona2-browser {
      width: 100%;
      min-height: min(621px, calc(100dvh - 160px));
      background: #ffffff;
      color: #000000;
      border: 1px solid #000000;
      padding: clamp(16px, 4vw, 28px);
      display: flex;
      flex-direction: column;
      align-items: center;
      gap: 20px;
      box-shadow: 0 12px 32px rgba(0, 0, 0, 0.24);
    }

    .tanjona4-browser,
    .tanjona5-browser,
    .deploys-browser {
      width: 100%;
      min-height: min(621px, calc(100dvh - 160px));
      background: #ffffff;
      color: #0f172a;
      border: 1px solid #000000;
      padding: clamp(18px, 3vw, 28px);
      display: flex;
      flex-direction: column;
      gap: 16px;
      box-shadow: 0 12px 32px rgba(0, 0, 0, 0.24);
    }

    .tanjona5-header {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      padding-bottom: 12px;
      border-bottom: 1px solid #e2e8f0;
    }

    .tanjona5-title {
      margin: 0;
      font-family: "MS Shell Dlg 2", "Segoe UI", sans-serif;
      font-size: 20pt;
      font-weight: 400;
      color: #000000;
      line-height: 1.2;
    }

    .tanjona5-back-btn {
      min-height: 36px;
      padding: 6px 14px;
      border: 1px solid #cbd5e1;
      border-radius: 6px;
      background: #f8fafc;
      color: #0f172a;
      font-size: 0.88rem;
      font-weight: 600;
      cursor: pointer;
    }

    .tanjona5-back-btn:hover {
      background: #e2e8f0;
    }

    .ws-split-grid {
      width: 100%;
      display: grid;
      grid-template-columns: 1fr;
      gap: 24px;
      align-items: start;
    }

    @media (min-width: 768px) {
      .ws-split-grid {
        grid-template-columns: 1fr 1fr;
        gap: 0;
      }
      .ws-col-left {
        padding-right: 24px;
        border-right: 1px solid #e2e8f0;
      }
      .ws-col-right {
        padding-left: 24px;
      }
    }

    .ws-col {
      display: flex;
      flex-direction: column;
      justify-content: flex-start;
      gap: 10px;
      min-width: 0;
    }

    .ws-col-header {
      min-height: 40px;
      display: flex;
      align-items: flex-end;
    }

    .ws-provider-tabs {
      display: flex;
      flex-wrap: wrap;
      align-items: stretch;
      gap: 0;
    }

    .ws-provider-tab {
      min-height: 38px;
      padding: 6px 16px;
      background: #ffffff;
      color: #475569;
      border: 1px solid #e2e8f0;
      font-size: 0.9rem;
      font-weight: 500;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      transition: background-color 0.15s ease, color 0.15s ease;
    }

    .ws-provider-tab:hover {
      background: #f8fafc;
      color: #0f172a;
    }

    .ws-provider-tab.active {
      background: #f8f7ff;
      color: #0f172a;
      font-weight: 600;
      border-bottom: 2px solid #7c3aed;
      position: relative;
      z-index: 1;
    }

    .ws-helper-note {
      margin: 0;
      font-size: 0.88rem;
      color: #6b7280;
      line-height: 1.35;
    }

    .ws-input-box {
      width: 100%;
      min-height: 46px;
      display: flex;
      align-items: center;
      gap: 10px;
      padding: 6px 14px;
      background: #ffffff;
      border: 2px solid var(--ws-blue);
      border-radius: 2px;
      transition: box-shadow 0.15s ease;
    }

    .ws-input-box:focus-within {
      box-shadow: 0 0 0 2px rgba(0, 120, 212, 0.18);
    }

    .ws-input-icon {
      width: 18px;
      height: 18px;
      color: #334155;
      flex-shrink: 0;
      display: inline-flex;
      align-items: center;
      justify-content: center;
    }

    .ws-input-field {
      width: 100%;
      border: none;
      outline: none;
      background: transparent;
      color: #0f172a;
      font-size: 0.94rem;
      line-height: 1.4;
    }

    .ws-input-field::placeholder {
      color: #9ca3af;
    }

    .ws-search-results {
      display: flex;
      flex-direction: column;
      gap: 6px;
      max-height: 260px;
      overflow-y: auto;
    }

    .ws-search-item {
      width: 100%;
      padding: 8px 10px;
      border: 1px solid #cbd5e1;
      border-radius: 6px;
      background: #f8fafc;
      color: #0f172a;
      text-align: left;
      cursor: pointer;
      display: flex;
      flex-direction: column;
      gap: 2px;
      transition: background-color 0.15s ease, border-color 0.15s ease;
    }

    .ws-search-item:hover {
      background: #eff6ff;
      border-color: var(--ws-blue);
    }

    .ws-connect-row {
      display: flex;
      justify-content: flex-end;
      margin-top: 2px;
    }

    .ws-connect-btn {
      min-height: 42px;
      padding: 8px 20px;
      border: none;
      border-radius: 2px;
      background: #eceeef;
      color: #b0b5bc;
      font-size: 0.95rem;
      font-weight: 500;
      cursor: not-allowed;
      display: inline-flex;
      align-items: center;
      gap: 8px;
      transition: background-color 0.15s ease, color 0.15s ease;
    }

    .ws-connect-btn.ready {
      background: var(--ws-blue);
      color: #ffffff;
      cursor: pointer;
    }

    .ws-connect-btn.ready:hover {
      background: #0066b8;
    }

    .ws-connect-btn:disabled {
      opacity: 0.75;
    }

    /* New Web Service Deployment Form (tanjona5) */
    .deploy-repo-banner {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 10px;
      padding: 10px 14px;
      background: #f8fafc;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
      font-size: 0.9rem;
    }

    .deploy-repo-url {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      color: #0f172a;
      font-weight: 600;
      word-break: break-all;
    }

    .deploy-form {
      display: flex;
      flex-direction: column;
      gap: 14px;
    }

    .deploy-grid-2 {
      display: grid;
      grid-template-columns: 1fr;
      gap: 14px;
    }

    @media (min-width: 700px) {
      .deploy-grid-2 {
        grid-template-columns: 1fr 1fr;
      }
    }

    .deploy-field {
      display: flex;
      flex-direction: column;
      gap: 6px;
    }

    .deploy-label {
      font-size: 0.92rem;
      font-weight: 700;
      color: #0f172a;
    }

    .deploy-subtext {
      font-size: 0.8rem;
      color: #64748b;
    }

    .deploy-input,
    .deploy-select {
      width: 100%;
      min-height: 42px;
      padding: 8px 12px;
      border: 1px solid #94a3b8;
      border-radius: 6px;
      font-size: 0.95rem;
      color: #0f172a;
      background: #ffffff;
      outline: none;
    }

    .deploy-input:focus,
    .deploy-select:focus {
      border-color: var(--ws-blue);
      box-shadow: 0 0 0 2px rgba(0, 120, 212, 0.16);
    }

    .deploy-url-preview {
      display: flex;
      flex-direction: column;
      gap: 4px;
      padding: 8px 12px;
      background: #eff6ff;
      border: 1px solid #bfdbfe;
      border-radius: 6px;
      font-size: 0.84rem;
      color: #1e3a8a;
      word-break: break-all;
    }

    .deploy-url-preview strong {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    }

    .instance-free-card {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      padding: 12px 16px;
      border: 2px solid var(--ws-blue);
      border-radius: 8px;
      background: #f0f9ff;
      color: #0f172a;
    }

    .instance-free-badge {
      padding: 4px 12px;
      border-radius: 999px;
      background: #16a34a;
      color: #ffffff;
      font-size: 0.85rem;
      font-weight: 700;
      letter-spacing: 0.02em;
    }

    .env-section {
      display: flex;
      flex-direction: column;
      gap: 10px;
      padding: 14px;
      background: #f8fafc;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
    }

    .env-header {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }

    .env-rows {
      display: flex;
      flex-direction: column;
      gap: 8px;
    }

    .env-row {
      display: grid;
      grid-template-columns: 1fr;
      gap: 8px;
      align-items: center;
    }

    @media (min-width: 640px) {
      .env-row {
        grid-template-columns: 1fr 1.3fr auto;
      }
    }

    .env-small-btn {
      min-height: 36px;
      padding: 6px 12px;
      border: 1px solid #cbd5e1;
      border-radius: 6px;
      background: #ffffff;
      color: #0f172a;
      font-size: 0.84rem;
      font-weight: 600;
      cursor: pointer;
    }

    .env-small-btn:hover {
      background: #f1f5f9;
    }

    .env-small-btn.primary {
      background: var(--ws-blue);
      border-color: var(--ws-blue);
      color: #ffffff;
    }

    .env-small-btn.primary:hover {
      background: #0066b8;
    }

    .env-remove-btn {
      min-height: 38px;
      padding: 6px 10px;
      border: 1px solid #fecaca;
      border-radius: 6px;
      background: #fef2f2;
      color: #b91c1c;
      font-size: 0.84rem;
      font-weight: 600;
      cursor: pointer;
    }

    .deploy-submit-row {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: flex-end;
      gap: 12px;
      padding-top: 4px;
    }

    .deploy-submit-btn {
      min-height: 44px;
      padding: 10px 24px;
      border: none;
      border-radius: 6px;
      background: var(--ws-blue);
      color: #ffffff;
      font-size: 1rem;
      font-weight: 600;
      cursor: pointer;
    }

    .deploy-submit-btn:hover {
      background: #0066b8;
    }

    .deploy-submit-btn:disabled {
      opacity: 0.65;
      cursor: wait;
    }

    /* Deploys tab */
    .deploys-layout {
      display: grid;
      grid-template-columns: 1fr;
      gap: 16px;
    }

    @media (min-width: 820px) {
      .deploys-layout {
        grid-template-columns: 290px 1fr;
        align-items: start;
      }
    }

    .deploys-sidebar {
      display: flex;
      flex-direction: column;
      gap: 10px;
    }

    .deploy-list-card {
      padding: 12px 14px;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
      background: #f8fafc;
      cursor: pointer;
      display: flex;
      flex-direction: column;
      gap: 6px;
      text-align: left;
      transition: border-color 0.15s ease, background-color 0.15s ease;
    }

    .deploy-list-card:hover {
      border-color: #64748b;
      background: #f1f5f9;
    }

    .deploy-list-card.selected {
      border: 2px solid var(--ws-blue);
      background: #eff6ff;
    }

    .deploy-detail-panel {
      display: flex;
      flex-direction: column;
      gap: 14px;
      padding: 16px;
      border: 1px solid #cbd5e1;
      border-radius: 10px;
      background: #ffffff;
      min-width: 0;
    }

    .deploy-live-box {
      display: flex;
      flex-direction: column;
      gap: 12px;
      padding: 14px;
      border-radius: 8px;
      background: #f0fdf4;
      border: 1px solid #86efac;
    }

    .deploy-link-row {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }

    .custom-domain-editor {
      display: flex;
      flex-wrap: wrap;
      gap: 8px;
      align-items: center;
      padding: 10px;
      background: #ffffff;
      border: 1px solid #bbf7d0;
      border-radius: 6px;
    }

    .custom-links-grid {
      display: flex;
      flex-direction: column;
      gap: 8px;
    }

    .custom-link-card {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 8px 10px;
      background: #ffffff;
      border: 1px solid #dcfce7;
      border-radius: 6px;
    }

    .ws-service-link {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.9rem;
      font-weight: 700;
      color: var(--ws-blue);
      text-decoration: underline;
      word-break: break-all;
    }

    .ws-service-tags {
      display: flex;
      flex-wrap: wrap;
      gap: 6px;
      font-size: 0.78rem;
      color: #475569;
    }

    .ws-tag {
      padding: 3px 9px;
      border-radius: 999px;
      background: #e2e8f0;
      color: #0f172a;
      font-weight: 600;
    }

    .ws-tag.free {
      background: #dcfce7;
      color: #166534;
    }

    .ws-tag.always-on {
      background: #dbeafe;
      color: #1e40af;
    }

    .repo-files-box {
      display: flex;
      flex-direction: column;
      gap: 10px;
      padding: 12px;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
      background: #f8fafc;
    }

    .repo-files-grid {
      display: grid;
      grid-template-columns: 1fr;
      gap: 10px;
    }

    @media (min-width: 680px) {
      .repo-files-grid {
        grid-template-columns: 230px 1fr;
      }
    }

    .repo-file-list {
      max-height: 280px;
      overflow-y: auto;
      display: flex;
      flex-direction: column;
      gap: 4px;
      padding-right: 4px;
    }

    .repo-file-btn {
      width: 100%;
      padding: 6px 10px;
      border: 1px solid #e2e8f0;
      border-radius: 6px;
      background: #ffffff;
      color: #0f172a;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.8rem;
      text-align: left;
      cursor: pointer;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }

    .repo-file-btn:hover {
      background: #f1f5f9;
    }

    .repo-file-btn.active {
      background: #eff6ff;
      border-color: var(--ws-blue);
      font-weight: 700;
    }

    .repo-code-viewer {
      margin: 0;
      padding: 12px;
      max-height: 280px;
      overflow: auto;
      border-radius: 6px;
      background: #0f172a;
      color: #e2e8f0;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.8rem;
      line-height: 1.45;
      white-space: pre;
    }

    .deploy-logs-box {
      margin: 0;
      padding: 10px 12px;
      max-height: 160px;
      overflow-y: auto;
      border-radius: 6px;
      background: #111827;
      color: #86efac;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.78rem;
      line-height: 1.45;
      white-space: pre-wrap;
    }

    .live-preview-shell {
      display: flex;
      flex-direction: column;
      gap: 8px;
      border: 1px solid #94a3b8;
      border-radius: 8px;
      background: #f8fafc;
      padding: 8px;
    }

    .live-preview-shell.fullscreen {
      position: fixed;
      inset: 12px;
      z-index: 9999;
      background: #ffffff;
      box-shadow: 0 24px 64px rgba(0, 0, 0, 0.5);
    }

    .live-preview-bar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }

    .live-preview-frame {
      width: 100%;
      height: 560px;
      min-height: 360px;
      resize: vertical;
      border: 1px solid #cbd5e1;
      border-radius: 6px;
      background: #ffffff;
    }

    .live-preview-shell.fullscreen .live-preview-frame {
      height: calc(100% - 46px);
      resize: none;
    }

    .preview-address-bar {
      flex: 1;
      min-width: 200px;
      padding: 6px 12px;
      border-radius: 999px;
      border: 1px solid #cbd5e1;
      background: #ffffff;
      color: #0f172a;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.82rem;
      font-weight: 600;
      display: flex;
      align-items: center;
      gap: 6px;
      overflow: hidden;
      text-overflow: ellipsis;
      white-space: nowrap;
    }

    .render-panel-card {
      display: flex;
      flex-direction: column;
      gap: 10px;
      padding: 12px;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
      background: #f8fafc;
    }

    .render-history-list {
      display: flex;
      flex-direction: column;
      gap: 6px;
      max-height: 180px;
      overflow-y: auto;
    }

    .render-history-item {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 8px 10px;
      border: 1px solid #e2e8f0;
      border-radius: 6px;
      background: #ffffff;
      font-size: 0.82rem;
    }

    .dns-setup-pre {
      margin: 6px 0 0 0;
      padding: 8px 10px;
      border-radius: 6px;
      background: #0f172a;
      color: #e2e8f0;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.76rem;
      overflow-x: auto;
      white-space: pre-wrap;
    }

    .tanjona2-heading {
      margin: 0;
      font-family: "MS Shell Dlg 2", "Segoe UI", sans-serif;
      font-size: clamp(1.35rem, 3.2vw, 1.65rem);
      font-weight: 700;
      color: #000000;
      text-align: center;
    }

    .tanjona2-create-btn {
      width: min(100%, 341px);
      min-height: 151px;
      padding: 18px 24px;
      background: #f3f4f6;
      color: #000000;
      border: 1px solid #9ca3af;
      border-radius: 6px;
      font-size: clamp(1rem, 2.8vw, 1.15rem);
      font-weight: 600;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      text-align: center;
    }

    .tanjona2-create-btn:hover {
      background: #e5e7eb;
      border-color: #000000;
    }

    .tanjona2-create-form {
      width: min(100%, 480px);
      display: flex;
      flex-direction: column;
      gap: 10px;
      padding: 14px;
      background: #f8fafc;
      border: 1px solid #cbd5e1;
      border-radius: 8px;
    }

    .tanjona2-input {
      width: 100%;
      min-height: 44px;
      padding: 8px 12px;
      border: 1px solid #64748b;
      border-radius: 6px;
      font-size: 1rem;
      color: #0f172a;
      background: #ffffff;
    }

    .tanjona2-project-list {
      width: min(100%, 640px);
      display: flex;
      flex-direction: column;
      gap: 8px;
    }

    .tanjona2-project-item {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      padding: 10px 14px;
      border: 1px solid #cbd5e1;
      border-radius: 6px;
      background: #f8fafc;
      color: #0f172a;
    }

    .tanjona2-delete-btn {
      min-height: 36px;
      padding: 4px 10px;
      border: 1px solid #fca5a5;
      border-radius: 6px;
      background: #fef2f2;
      color: #b91c1c;
      font-size: 0.85rem;
      font-weight: 600;
      cursor: pointer;
      flex-shrink: 0;
    }
  </style>
</head>
<body>
  <div class="app-shell">
    <header class="top-bar">
      <button id="pushButton" class="push-button-top" type="button" aria-label="Back" title="Back">←</button>

      <!-- Google-style Account Button: always displays user email at the top -->
      <div class="account-menu-anchor">
        <button
          id="accountMenuBtn"
          class="top-account-btn"
          type="button"
          aria-haspopup="true"
          aria-expanded="false"
          aria-controls="accountPopover"
        >
          <span id="topAvatar" class="avatar-circle {% if user_email %}signed-in{% endif %}">
            {{ header_initial }}
          </span>
          <span id="topEmail" class="top-email-text">
            {{ user_email if user_email else "No account" }}
          </span>
        </button>

        <div id="accountPopover" class="account-popover" role="menu" aria-label="Account menu">
          <div class="popover-profile">
            <span id="popoverAvatar" class="popover-avatar-lg {% if user_email %}signed-in{% endif %}">
              {{ header_initial }}
            </span>
            <div id="popoverName" class="popover-name">
              {{ "Hi, " + raw_username + "!" if raw_username else "No account" }}
            </div>
            <div id="popoverEmail" class="popover-email">
              {{ user_email if user_email else "Not signed in" }}
            </div>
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

    <main id="stackedWidget" class="stacked-widget" data-initial-page="{{ initial_page }}" data-initial-tab="{{ initial_tab|default('project') }}">
      <!-- PAGE 0: LOGIN -->
      <section id="page-login" class="stack-page" data-index="0" aria-label="Login">
        <div class="title-box"><h1>LOGIN</h1></div>

        <form id="loginForm" class="form-grid" novalidate>
          <div id="loginFeedback" class="feedback-msg" role="alert"></div>

          <div class="field-row">
            <label for="lineEdit" class="qt-label">Email:</label>
            <input id="lineEdit" name="email" type="email" inputmode="email" autocomplete="email" class="qt-line-edit" placeholder="name@example.com" required />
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

      <!-- PAGE 1: SIGN UP (always reset to empty) -->
      <section id="page-signup" class="stack-page" data-index="1" aria-label="Sign up">
        <div class="title-box"><h1>Sign up</h1></div>

        <form id="signupForm" class="form-grid" autocomplete="off" novalidate>
          <div id="signupFeedback" class="feedback-msg" role="alert"></div>

          <div class="field-row">
            <label for="signupUsername" class="qt-label">Username:</label>
            <input id="signupUsername" name="username" type="text" autocomplete="off" class="qt-line-edit" placeholder="Enter your username" required />
          </div>

          <div class="field-row">
            <label for="signupEmail" class="qt-label">Email:</label>
            <input id="signupEmail" name="email" type="email" inputmode="email" autocomplete="off" class="qt-line-edit" placeholder="name@example.com" required />
          </div>

          <div class="field-row">
            <label for="signupPassword" class="qt-label">Password:</label>
            <div>
              <div class="password-wrap">
                <input id="signupPassword" name="password" type="password" autocomplete="new-password" class="qt-line-edit" placeholder="e.g. abcd1 (4 letters + 1 digit)" required />
                <button type="button" class="toggle-pwd" data-target="signupPassword">Show</button>
              </div>
              <div id="pwdRuleHint" class="pwd-hint">
                Required: at least 4 letters and 1 digit (minimum 5 characters).
              </div>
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

      <!-- PAGE 2: EMAIL CONFIRMATION CODE -->
      <section id="page-verify" class="stack-page" data-index="2" aria-label="Verify Email">
        <div class="title-box"><h1>Verify Email</h1></div>

        <form id="verifyForm" class="form-grid" novalidate>
          <p class="verify-subtitle">
            We sent a 6-digit confirmation code to
            <span id="verifyTargetEmail" class="verify-email-highlight"></span>.
            Please check your email inbox (and spam folder) and enter the code below.
          </p>

          <div id="verifyFallbackBanner" class="feedback-msg" style="display:none; background: rgba(15, 23, 42, 0.88); color: #fef08a; border: 1px solid rgba(250, 204, 21, 0.65);" role="status"></div>
          <div id="verifyFeedback" class="feedback-msg" role="alert"></div>

          <div class="field-row">
            <label for="verifyCodeInput" class="qt-label">Confirmation code:</label>
            <input
              id="verifyCodeInput"
              name="code"
              type="text"
              inputmode="numeric"
              autocomplete="one-time-code"
              maxlength="6"
              class="qt-line-edit otp-input"
              placeholder="000000"
              required
            />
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

      <!-- PAGE 3: tanjona2, tanjona4, tanjona5 & Deploys WORKSPACE -->
      <section id="page-workspace" class="stack-page workspace-page" data-index="3" aria-label="Project Workspace">
        <div class="tanjona2-toolbar">
          <button id="tanjona2ProjectBtn" type="button" class="tanjona2-nav-btn active">📋Project</button>
          <button id="tanjona2WebServiceBtn" type="button" class="tanjona2-nav-btn">🔗Web service</button>
          <button id="tanjona2DeploysBtn" type="button" class="tanjona2-nav-btn">🚀Deploys</button>
        </div>

        <!-- TAB 1: PROJECT (tanjona2) -->
        <div id="projectPanel" class="tanjona2-browser">
          <h2 id="tanjona2OverviewTitle" class="tanjona2-heading">Overview</h2>

          <button id="createProjectBtn" type="button" class="tanjona2-create-btn">+ Create a new project</button>

          <form id="createProjectForm" class="tanjona2-create-form" style="display: none;">
            <div id="workspaceFeedback" class="feedback-msg" role="alert"></div>
            <input id="newProjectName" type="text" class="tanjona2-input" placeholder="Enter project name" maxlength="80" required />
            <div style="display: flex; gap: 8px; justify-content: flex-end;">
              <button id="cancelCreateBtn" type="button" class="tanjona2-nav-btn" style="min-height: 40px; font-size: 0.95rem;">Cancel</button>
              <button id="saveProjectBtn" type="submit" class="tanjona2-nav-btn active" style="min-height: 40px; font-size: 0.95rem;">Create</button>
            </div>
          </form>

          <h3 id="tanjona2ListTitle" class="tanjona2-heading">List of project</h3>
          <div id="projectListContainer" class="tanjona2-project-list"></div>
        </div>

        <!-- TAB 2A: WEB SERVICE REPO CONNECT (tanjona4) -->
        <div id="webServicePanel" class="tanjona4-browser" style="display: none;" aria-label="Web service">
          <div id="webServiceFeedback" class="feedback-msg" role="alert"></div>

          <div class="ws-split-grid">
            <!-- COLONNE GAUCHE : bouton GitHub + barre Search -->
            <div class="ws-col ws-col-left">
              <div class="ws-col-header">
                <div class="ws-provider-tabs">
                  <button
                    id="wsGithubBtn"
                    type="button"
                    class="ws-provider-tab active"
                    data-provider="GitHub"
                  >GitHub</button>
                </div>
              </div>

              <div class="ws-input-box">
                <span class="ws-input-icon" aria-hidden="true">
                  <svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">
                    <circle cx="11" cy="11" r="7"></circle>
                    <line x1="21" y1="21" x2="16.65" y2="16.65"></line>
                  </svg>
                </span>
                <input
                  id="wsSearchInput"
                  type="search"
                  class="ws-input-field"
                  placeholder="Search GitHub user/repo (e.g. verjolikeyou)"
                  aria-label="Search"
                />
              </div>

              <div id="wsSearchResults" class="ws-search-results"></div>
            </div>

            <!-- COLONNE DROITE : Public Git repository + URL + bouton Connect -> -->
            <form id="wsConnectForm" class="ws-col ws-col-right" novalidate>
              <div class="ws-col-header">
                <div class="ws-provider-tabs">
                  <button
                    id="wsPublicRepoBtn"
                    type="button"
                    class="ws-provider-tab active"
                    data-provider="Public Git repository"
                  >Public Git repository</button>
                </div>
              </div>

              <p class="ws-helper-note">
                Paste a GitHub repository URL or owner/repo (e.g. https://github.com/user/repo)
              </p>

              <div class="ws-input-box">
                <span class="ws-input-icon" aria-hidden="true">
                  <svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">
                    <circle cx="12" cy="12" r="9"></circle>
                    <line x1="3" y1="12" x2="21" y2="12"></line>
                    <path d="M12 3a14 14 0 0 1 0 18"></path>
                    <path d="M12 3a14 14 0 0 0 0 18"></path>
                  </svg>
                </span>
                <input
                  id="wsRepoUrlInput"
                  type="text"
                  class="ws-input-field"
                  placeholder="https://github.com/example/my-app or user/repo"
                  aria-label="Public Git repository URL"
                />
              </div>

              <div class="ws-connect-row">
                <button id="wsConnectBtn" type="submit" class="ws-connect-btn" disabled>
                  <span>Connect</span>
                  <span aria-hidden="true">→</span>
                </button>
              </div>
            </form>
          </div>
        </div>

        <!-- TAB 2B: NEW WEB SERVICE (tanjona5) -->
        <div id="newWebServicePanel" class="tanjona5-browser" style="display: none;" aria-label="New web service">
          <div class="tanjona5-header">
            <h2 id="tanjona5Title" class="tanjona5-title">New web service</h2>
            <button id="wsBackToRepoBtn" type="button" class="tanjona5-back-btn">← Change repository</button>
          </div>

          <div id="newWebServiceFeedback" class="feedback-msg" role="alert"></div>

          <div class="deploy-repo-banner">
            <span><strong>Public Git repository:</strong> <span id="retainedRepoUrlText" class="deploy-repo-url"></span></span>
          </div>

          <form id="newWebServiceForm" class="deploy-form" novalidate>
            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsServiceNameInput" class="deploy-label">Name</label>
                <input
                  id="wsServiceNameInput"
                  type="text"
                  class="deploy-input"
                  placeholder="my-app"
                  maxlength="60"
                  required
                />
                <div class="deploy-url-preview">
                  <div>Deployed URL: <strong id="wsServiceUrlPreview"></strong></div>
                  <div id="wsLocalhostUrlPreview" style="font-size:0.78rem;color:#475569;"></div>
                </div>
              </div>

              <div class="deploy-field">
                <label for="wsCustomDomainInput" class="deploy-label">Custom Domain(s) (Auto: &lt;name&gt;.com)</label>
                <input
                  id="wsCustomDomainInput"
                  type="text"
                  class="deploy-input"
                  placeholder="e.g. verjofreelink.com, www.verjofreelink.com"
                  maxlength="200"
                />
                <span class="deploy-subtext">Auto-syncs to <strong>https://&lt;name&gt;.com</strong> (without .onrender.com). You can add comma-separated domains.</span>
              </div>
            </div>

            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsLanguageSelect" class="deploy-label">Language</label>
                <select id="wsLanguageSelect" class="deploy-select">
                  <option value="Auto" selected>Auto-detect (Python / Static HTML + JS)</option>
                  <option value="Python 3">Python 3</option>
                  <option value="Static HTML">Static HTML / JS / CSS</option>
                  <option value="Node">Node</option>
                  <option value="Go">Go</option>
                  <option value="Ruby">Ruby</option>
                  <option value="Docker">Docker</option>
                </select>
                <span class="deploy-subtext">Auto-detect loads Flask main.py/app.py or all GitHub root HTML/JS/CSS/PDF files.</span>
              </div>

              <div class="deploy-field">
                <label for="wsBranchInput" class="deploy-label">Branch</label>
                <input
                  id="wsBranchInput"
                  type="text"
                  class="deploy-input"
                  value="main"
                  placeholder="main or master"
                  maxlength="80"
                  required
                />
              </div>
            </div>

            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsRootDirInput" class="deploy-label">Root Directory</label>
                <input
                  id="wsRootDirInput"
                  type="text"
                  class="deploy-input"
                  value="./"
                  placeholder="./ or subfolder (e.g. public, docs)"
                  maxlength="120"
                />
              </div>

              <div class="deploy-field">
                <label for="wsHealthCheckInput" class="deploy-label">Health Check Path</label>
                <input
                  id="wsHealthCheckInput"
                  type="text"
                  class="deploy-input"
                  value="/"
                  placeholder="/ or /health"
                  maxlength="120"
                />
              </div>
            </div>

            <div class="deploy-field">
              <label for="wsAutoDeploySelect" class="deploy-label">Auto-Deploy</label>
              <select id="wsAutoDeploySelect" class="deploy-select">
                <option value="Yes" selected>Yes — Automatically redeploy on GitHub push</option>
                <option value="No">No — Manual deploy only</option>
              </select>
            </div>

            <div class="deploy-grid-2">
              <div class="deploy-field">
                <label for="wsRegionSelect" class="deploy-label">Region</label>
                <select id="wsRegionSelect" class="deploy-select">
                  <option value="Oregon" selected>Oregon</option>
                  <option value="Frankfurt">Frankfurt</option>
                  <option value="Virginia">Virginia</option>
                  <option value="Singapore">Singapore</option>
                </select>
              </div>

              <div class="deploy-field">
                <label for="wsBuildCmdInput" class="deploy-label">Build Command</label>
                <input
                  id="wsBuildCmdInput"
                  type="text"
                  class="deploy-input"
                  value="pip install -r requirements.txt"
                  placeholder="pip install -r requirements.txt"
                  maxlength="200"
                />
              </div>
            </div>

            <div class="deploy-field">
              <label for="wsStartCmdInput" class="deploy-label">Start Command</label>
              <input
                id="wsStartCmdInput"
                type="text"
                class="deploy-input"
                value="gunicorn main:app"
                placeholder="gunicorn main:app"
                maxlength="200"
              />
              <span class="deploy-subtext">Loads main.py/app.py from GitHub, or serves index.html + all root JS/CSS assets automatically.</span>
            </div>

            <div class="deploy-field">
              <span class="deploy-label">Instance Type</span>
              <div class="instance-free-card" role="radiogroup" aria-label="Instance Type">
                <div>
                  <strong style="font-size: 1rem;">Free — 24h/24 Always On</strong>
                  <div class="deploy-subtext">Active continuously without sleep timeout</div>
                </div>
                <span class="instance-free-badge">Free</span>
              </div>
              <input id="wsInstanceTypeInput" type="hidden" value="Free" />
            </div>

            <div class="env-section">
              <div class="env-header">
                <div>
                  <span class="deploy-label">Environment Variables</span>
                  <div class="deploy-subtext">Add SMTP_HOST, SMTP_USER, SMTP_PASS and FLASK_SECRET_KEY safely without exposing .env on GitHub.</div>
                </div>
                <div style="display: flex; gap: 8px;">
                  <button id="wsGenerateSecretBtn" type="button" class="env-small-btn">Generate FLASK_SECRET_KEY</button>
                  <button id="wsAddEnvBtn" type="button" class="env-small-btn">+ Add Variable</button>
                </div>
              </div>

              <div id="wsEnvRows" class="env-rows"></div>
            </div>

            <div class="deploy-submit-row">
              <button id="wsCancelDeployBtn" type="button" class="tanjona5-back-btn">Cancel</button>
              <button id="wsDeployBtn" type="submit" class="deploy-submit-btn">Deploy Web Service</button>
            </div>
          </form>
        </div>

        <!-- TAB 3: DEPLOYS -->
        <div id="deploysPanel" class="deploys-browser" style="display: none;" aria-label="Deploys">
          <div class="tanjona5-header">
            <h2 class="tanjona5-title">Deploys</h2>
            <button id="deploysNewBtn" type="button" class="env-small-btn primary">+ New Web Service</button>
          </div>

          <div id="deploysFeedback" class="feedback-msg" role="alert"></div>

          <div id="deploysEmptyState" style="display: none; text-align: center; padding: 36px 16px; color: #475569;">
            <p style="margin: 0 0 12px 0; font-size: 1.05rem;">No web services deployed yet.</p>
            <button id="deploysEmptyConnectBtn" type="button" class="deploy-submit-btn">Connect a GitHub repository</button>
          </div>

          <div id="deploysLayout" class="deploys-layout" style="display: none;">
            <div id="deploysSidebar" class="deploys-sidebar"></div>

            <div id="deployDetailPanel" class="deploy-detail-panel">
              <div class="deploy-live-box">
                <div class="deploy-link-row">
                  <strong id="detailServiceName" style="font-size: 1.15rem;"></strong>
                  <div class="ws-service-tags">
                    <span class="ws-tag free">Free</span>
                    <span id="detailStatusTag" class="ws-tag always-on">Live · 24h/24 Active</span>
                    <span id="detailRuntimeTag" class="ws-tag"></span>
                  </div>
                </div>

                <!-- Render-style Manual Deploy & Lifecycle Controls -->
                <div style="display: flex; flex-wrap: wrap; gap: 8px; align-items: center;">
                  <button id="detailRedeployBtn" type="button" class="env-small-btn primary">↻ Manual Deploy (Latest Commit)</button>
                  <button id="detailClearDeployBtn" type="button" class="env-small-btn">Clear Build Cache &amp; Deploy</button>
                  <button id="detailSuspendBtn" type="button" class="env-small-btn">⏸ Suspend Service</button>
                </div>

                <!-- Custom Domain Editor -->
                <div class="custom-domain-editor">
                  <label for="detailCustomDomainInput" style="font-size: 0.85rem; font-weight: 700; color: #0f172a;">Primary Domain (&lt;nomsaisi&gt;.com):</label>
                  <input
                    id="detailCustomDomainInput"
                    type="text"
                    class="deploy-input"
                    style="flex: 1; min-width: 210px; min-height: 36px; font-size: 0.88rem;"
                    placeholder="e.g. verjofreelink.com, www.verjofreelink.com"
                  />
                  <button id="detailSaveDomainBtn" type="button" class="env-small-btn primary">Save Domain</button>
                </div>

                <div class="custom-links-grid">
                  <div class="custom-link-card">
                    <div style="flex: 1; min-width: 220px;">
                      <div style="font-size: 0.78rem; color: #475569;">Deployed Service URL (Free Forever · 24h/24):</div>
                      <a id="detailComUrl" class="ws-service-link" href="#" target="_blank" rel="noopener noreferrer"></a>
                      <div id="detailDomainDnsNote" style="font-size: 0.76rem; color: #475569; margin-top: 4px;"></div>
                      <details style="margin-top: 6px;">
                        <summary style="font-size: 0.76rem; font-weight: 700; color: #0369a1; cursor: pointer;">DNS / Cloudflare Free / Caddy / Hosts setup for real address bar</summary>
                        <pre id="detailDnsSetupPre" class="dns-setup-pre"></pre>
                      </details>
                    </div>
                    <div style="display: flex; flex-wrap: wrap; gap: 6px;">
                      <button id="detailCopyComBtn" type="button" class="env-small-btn">Copy URL</button>
                      <a id="detailOpenComDirectBtn" class="env-small-btn primary" style="text-decoration: none; display: inline-flex; align-items: center;" href="#" target="_blank" rel="noopener noreferrer">Open App ↗</a>
                      <button id="detailTogglePreviewBtn" type="button" class="env-small-btn">Load App Preview</button>
                    </div>
                  </div>

                  <div class="custom-link-card">
                    <div>
                      <div style="font-size: 0.78rem; color: #475569;">Zero-Config Local Alias &amp; Direct Host Route (works immediately without DNS):</div>
                      <a id="detailLiveUrl" class="ws-service-link" href="#" target="_blank" rel="noopener noreferrer"></a>
                      <div style="margin-top:2px;"><a id="detailLocalhostAliasUrl" class="ws-service-link" style="font-size:0.8rem;" href="#" target="_blank" rel="noopener noreferrer"></a></div>
                    </div>
                    <div style="display: flex; flex-wrap: wrap; gap: 6px;">
                      <button id="detailCopyLiveBtn" type="button" class="env-small-btn">Copy Direct Link</button>
                      <button id="detailCopyLocalhostBtn" type="button" class="env-small-btn">Copy .localhost</button>
                      <a id="detailOpenLiveBtn" class="env-small-btn" style="text-decoration: none; display: inline-flex; align-items: center;" href="#" target="_blank" rel="noopener noreferrer">Open Direct ↗</a>
                    </div>
                  </div>
                </div>
              </div>

              <div id="detailPreviewWrap" class="live-preview-shell" style="display: none;">
                <div class="live-preview-bar">
                  <div class="preview-address-bar" title="Simulated Domain Bar">
                    <span aria-hidden="true">🔒</span>
                    <span id="detailPreviewAddressText">https://verjofreelink.com</span>
                  </div>
                  <div style="display: flex; gap: 6px;">
                    <button id="detailReloadPreviewBtn" type="button" class="env-small-btn">↻ Reload Preview</button>
                    <button id="detailFullscreenPreviewBtn" type="button" class="env-small-btn">⛶ Fullscreen</button>
                    <button id="detailClosePreviewBtn" type="button" class="env-small-btn">✕ Close</button>
                  </div>
                </div>
                <iframe id="detailLiveFrame" class="live-preview-frame" title="Live Service Interface"></iframe>
              </div>

              <!-- Render-style Environment Variables & Settings -->
              <div class="render-panel-card">
                <div class="deploy-link-row">
                  <div>
                    <strong style="font-size: 0.95rem;">Environment Variables &amp; Build Settings</strong>
                    <div id="detailWebhookNote" class="deploy-subtext"></div>
                  </div>
                  <button id="detailAddEnvBtn" type="button" class="env-small-btn">+ Add Env Var</button>
                </div>
                <div id="detailEnvRows" class="env-rows"></div>
                <div class="deploy-grid-2">
                  <div class="deploy-field">
                    <label for="detailBranchInput" class="deploy-label" style="font-size:0.82rem;">Branch</label>
                    <input id="detailBranchInput" type="text" class="deploy-input" style="min-height:36px;font-size:0.85rem;" />
                  </div>
                  <div class="deploy-field">
                    <label for="detailRootDirInput" class="deploy-label" style="font-size:0.82rem;">Root Directory</label>
                    <input id="detailRootDirInput" type="text" class="deploy-input" style="min-height:36px;font-size:0.85rem;" />
                  </div>
                  <div class="deploy-field">
                    <label for="detailBuildCmdInput" class="deploy-label" style="font-size:0.82rem;">Build Command</label>
                    <input id="detailBuildCmdInput" type="text" class="deploy-input" style="min-height:36px;font-size:0.85rem;" />
                  </div>
                  <div class="deploy-field">
                    <label for="detailStartCmdInput" class="deploy-label" style="font-size:0.82rem;">Start Command</label>
                    <input id="detailStartCmdInput" type="text" class="deploy-input" style="min-height:36px;font-size:0.85rem;" />
                  </div>
                  <div class="deploy-field">
                    <label for="detailHealthPathInput" class="deploy-label" style="font-size:0.82rem;">Health Check Path</label>
                    <input id="detailHealthPathInput" type="text" class="deploy-input" style="min-height:36px;font-size:0.85rem;" />
                  </div>
                  <div class="deploy-field">
                    <label for="detailAutoDeploySelect" class="deploy-label" style="font-size:0.82rem;">Auto-Deploy</label>
                    <select id="detailAutoDeploySelect" class="deploy-select" style="min-height:36px;font-size:0.85rem;">
                      <option value="Yes">Yes</option>
                      <option value="No">No</option>
                    </select>
                  </div>
                </div>
                <div style="display:flex;justify-content:flex-end;gap:8px;">
                  <button id="detailSaveSettingsBtn" type="button" class="env-small-btn primary">Save Changes &amp; Redeploy</button>
                </div>
              </div>

              <!-- Render-style Deploy History -->
              <div class="render-panel-card">
                <strong style="font-size: 0.95rem;">Deploy History (Render-style Events)</strong>
                <div id="detailDeployHistory" class="render-history-list"></div>
              </div>

              <div class="repo-files-box">
                <div class="deploy-link-row">
                  <div>
                    <strong style="font-size: 0.95rem;">Repository Files (<span id="detailFileCount">0</span>)</strong>
                    <div id="detailRepoMeta" class="deploy-subtext"></div>
                  </div>
                  <div style="display: flex; gap: 8px;">
                    <button id="detailSyncBtn" type="button" class="env-small-btn">Sync GitHub Files</button>
                    <button id="detailDeleteBtn" type="button" class="tanjona2-delete-btn">Delete Deploy</button>
                  </div>
                </div>

                <input id="detailFileSearch" type="search" class="deploy-input" style="min-height: 36px; font-size: 0.85rem;" placeholder="Filter files across repository..." />

                <div class="repo-files-grid">
                  <div id="detailFileList" class="repo-file-list"></div>
                  <pre id="detailFileViewer" class="repo-code-viewer">Select a file from the repository to inspect its contents.</pre>
                </div>
              </div>

              <div>
                <div style="font-size: 0.88rem; font-weight: 700; margin-bottom: 6px;">Deployment Logs</div>
                <pre id="detailLogsBox" class="deploy-logs-box"></pre>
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
        this.pages.forEach((page, i) => {
          page.classList.toggle("active", i === safeIndex);
        });
        const backBtn = document.getElementById("pushButton");
        backBtn.style.visibility = safeIndex === 0 ? "hidden" : "visible";
      }
    }

    const PAGE_PATHS = {
      0: "/login",
      1: "/signup",
      2: "/verify",
      3: "/workspace"
    };
    const TAB_PATHS = {
      project: "/workspace",
      web_service: "/web-service",
      deploys: "/deploys"
    };

    function syncBrowserUrl(pageIndex, tabName, useReplace = false) {
      try {
        const target = pageIndex === 3 ? (TAB_PATHS[tabName] || "/workspace") : (PAGE_PATHS[pageIndex] || "/");
        if (window.location.pathname !== target) {
          if (useReplace) {
            window.history.replaceState({ pageIndex, tabName }, "", target);
          } else {
            window.history.pushState({ pageIndex, tabName }, "", target);
          }
        }
      } catch (e) {}
    }

    class SyncedStackedWidget extends WebStackedWidget {
      setCurrentIndex(index, skipUrlSync = false) {
        super.setCurrentIndex(index);
        if (!skipUrlSync) {
          syncBrowserUrl(this.currentIndex, typeof workspaceTab !== "undefined" ? workspaceTab : "project", false);
        }
      }
    }

    function switchWorkspaceTab(tabName, skipUrlSync = false) {
      workspaceTab = tabName || "project";
      if (workspaceTab === "web_service") {
        webServiceStep = "select_repo";
      }
      const createForm = document.getElementById("createProjectForm");
      if (createForm) createForm.style.display = "none";
      clearFeedback("workspaceFeedback");
      clearFeedback("webServiceFeedback");
      clearFeedback("newWebServiceFeedback");
      clearFeedback("deploysFeedback");
      renderWorkspace(skipUrlSync);
    }

    window.addEventListener("popstate", () => {
      const p = window.location.pathname || "/";
      if (p === "/signup") {
        stackedWidget.setCurrentIndex(1, true);
      } else if (p === "/verify") {
        stackedWidget.setCurrentIndex(2, true);
      } else if (p === "/login") {
        stackedWidget.setCurrentIndex(0, true);
      } else if (p === "/web-service" || p === "/deploys" || p === "/workspace" || p === "/projects") {
        const t = p === "/web-service" ? "web_service" : (p === "/deploys" ? "deploys" : "project");
        stackedWidget.setCurrentIndex(3, true);
        switchWorkspaceTab(t, true);
      }
    });

    const stackedEl = document.getElementById("stackedWidget");
    const initialPage = Number(stackedEl.dataset.initialPage || "0");
    const initialTab = stackedEl.dataset.initialTab || "project";

    let pendingVerifyEmail = "";
    let workspaceTab = initialTab;
    let customDomainEditedManually = false;

    const stackedWidget = new SyncedStackedWidget("stackedWidget");
    stackedWidget.setCurrentIndex(initialPage, true);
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

    const accountMenuBtn = document.getElementById("accountMenuBtn");
    const accountPopover = document.getElementById("accountPopover");

    function closeAccountMenu() {
      accountPopover.classList.remove("open");
      accountMenuBtn.setAttribute("aria-expanded", "false");
    }

    function toggleAccountMenu() {
      const willOpen = !accountPopover.classList.contains("open");
      accountPopover.classList.toggle("open", willOpen);
      accountMenuBtn.setAttribute("aria-expanded", String(willOpen));
    }

    accountMenuBtn.addEventListener("click", (e) => {
      e.stopPropagation();
      toggleAccountMenu();
    });

    document.addEventListener("click", (e) => {
      if (!accountPopover.contains(e.target) && !accountMenuBtn.contains(e.target)) {
        closeAccountMenu();
      }
    });

    document.addEventListener("keydown", (e) => {
      if (e.key === "Escape") {
        closeAccountMenu();
        document.getElementById("detailPreviewWrap").classList.remove("fullscreen");
      }
    });

    function resetSignupForm() {
      document.getElementById("signupUsername").value = "";
      document.getElementById("signupEmail").value = "";
      document.getElementById("signupPassword").value = "";
      const hint = document.getElementById("pwdRuleHint");
      hint.textContent = "Required: at least 4 letters and 1 digit (minimum 5 characters).";
      hint.className = "pwd-hint";
      clearFeedback("signupFeedback");
    }

    function updateAccountUI(email, username) {
      const cleanEmail = (email || "").trim();
      const cleanName = (username || "").trim();
      const isSignedIn = Boolean(cleanEmail);
      const initial = isSignedIn ? cleanEmail[0].toUpperCase() : "?";

      const topAvatar = document.getElementById("topAvatar");
      const popoverAvatar = document.getElementById("popoverAvatar");
      topAvatar.textContent = initial;
      popoverAvatar.textContent = initial;
      topAvatar.classList.toggle("signed-in", isSignedIn);
      popoverAvatar.classList.toggle("signed-in", isSignedIn);

      document.getElementById("topEmail").textContent = isSignedIn ? cleanEmail : "No account";
      document.getElementById("popoverName").textContent = isSignedIn
        ? (cleanName ? `Hi, ${cleanName}!` : "Signed in")
        : "No account";
      document.getElementById("popoverEmail").textContent = isSignedIn ? cleanEmail : "Not signed in";

      document.getElementById("popoverSignedOutActions").style.display = isSignedIn ? "none" : "flex";
      document.getElementById("popoverSignedInActions").style.display = isSignedIn ? "flex" : "none";
    }

    function validatePasswordRules(password) {
      const letters = (password.match(/[A-Za-z]/g) || []).length;
      const digits = (password.match(/[0-9]/g) || []).length;
      return {
        valid: password.length >= 5 && letters >= 4 && digits >= 1,
        letters,
        digits,
        length: password.length,
      };
    }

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

    function normalizeRepoInput(value) {
      const raw = (value || "").trim();
      if (!raw) return "";
      if (/^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(raw)) {
        return `https://github.com/${raw}`;
      }
      if (/^github\.com\//i.test(raw)) {
        return `https://${raw}`;
      }
      return raw;
    }

    function isValidRepoUrl(value) {
      const normalized = normalizeRepoInput(value);
      try {
        const parsed = new URL(normalized);
        return (parsed.protocol === "https:" || parsed.protocol === "http:") && Boolean(parsed.hostname);
      } catch {
        return false;
      }
    }

    function extractRepoSlug(repoUrl) {
      try {
        const parsed = new URL(normalizeRepoInput(repoUrl));
        const parts = parsed.pathname.replace(/^\/+|\/+$/g, "").split("/").filter(Boolean);
        let raw = "";
        if (parts.length >= 2) {
          raw = parts[1];
        } else if (parts.length === 1) {
          raw = parts[0];
        } else {
          raw = parsed.hostname;
        }
        raw = raw.replace(/\.git$/i, "");
        return slugifyServiceName(raw);
      } catch {
        return "web-service";
      }
    }

    function parseNameAndDomain(rawInput) {
      let cleaned = (rawInput || "").trim().toLowerCase();
      cleaned = cleaned.replace(/^https?:\/\//, "").split("/")[0].split(":")[0];
      let explicitDomain = "";
      let basePart = cleaned;
      if (/^[a-z0-9-]+(\.[a-z0-9-]+)+$/.test(cleaned)) {
        explicitDomain = cleaned.replace(/^www\./, "");
        basePart = explicitDomain.split(".")[0];
      }
      const slug = basePart
        .replace(/[^a-z0-9-]+/g, "-")
        .replace(/-+/g, "-")
        .replace(/^-+|-+$/g, "") || "web-service";
      const defaultDomain = explicitDomain || `${slug}.com`;
      return { slug, defaultDomain };
    }

    function slugifyServiceName(raw) {
      return parseNameAndDomain(raw).slug;
    }

    function parsePrimaryDomain(rawDomains, fallbackSlug) {
      const parts = (rawDomains || "")
        .split(/[\s,;]+/)
        .map((d) => d.trim().toLowerCase().replace(/^https?:\/\//, "").split("/")[0].split(":")[0])
        .filter(Boolean);
      return parts[0] || `${fallbackSlug}.com`;
    }

    function buildLocalhostAlias(domain, fallbackSlug) {
      const clean = (domain || "").toLowerCase().replace(/^www\./, "");
      const base = clean.includes(".") ? clean.split(".")[0] : (clean || fallbackSlug);
      const portPart = window.location.port ? `:${window.location.port}` : "";
      const proto = window.location.protocol === "https:" ? "https:" : "http:";
      return `${proto}//${base}.localhost${portPart}/`;
    }

    function updateServiceUrlPreview() {
      const rawName = document.getElementById("wsServiceNameInput").value;
      const { slug, defaultDomain } = parseNameAndDomain(rawName);
      if (!customDomainEditedManually) {
        document.getElementById("wsCustomDomainInput").value = defaultDomain;
      }
      const customRaw = document.getElementById("wsCustomDomainInput").value;
      const primaryDomain = parsePrimaryDomain(customRaw, slug);

      document.getElementById("wsServiceUrlPreview").textContent = `https://${primaryDomain}`;
      document.getElementById("wsLocalhostUrlPreview").textContent =
        `Direct route fallback: ${window.location.origin}/${slug}/`;
    }

    function addEnvRow(key = "", value = "", placeholder = "Value") {
      const container = document.getElementById("wsEnvRows");
      const row = document.createElement("div");
      row.className = "env-row";

      const keyInput = document.createElement("input");
      keyInput.type = "text";
      keyInput.className = "deploy-input env-key-input";
      keyInput.placeholder = "KEY";
      keyInput.value = key;
      keyInput.maxLength = 64;

      const valInput = document.createElement("input");
      valInput.type = key === "SMTP_PASS" || key === "FLASK_SECRET_KEY" ? "password" : "text";
      valInput.className = "deploy-input env-val-input";
      valInput.placeholder = placeholder;
      valInput.value = value;
      valInput.maxLength = 256;

      const removeBtn = document.createElement("button");
      removeBtn.type = "button";
      removeBtn.className = "env-remove-btn";
      removeBtn.textContent = "Remove";
      removeBtn.addEventListener("click", () => row.remove());

      row.appendChild(keyInput);
      row.appendChild(valInput);
      row.appendChild(removeBtn);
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
      document.getElementById("wsLanguageSelect").value = "Auto";
      document.getElementById("wsBranchInput").value = retainedBranch;
      document.getElementById("wsRootDirInput").value = "./";
      document.getElementById("wsHealthCheckInput").value = "/";
      document.getElementById("wsAutoDeploySelect").value = "Yes";
      document.getElementById("wsRegionSelect").value = "Oregon";
      document.getElementById("wsBuildCmdInput").value = "pip install -r requirements.txt";
      document.getElementById("wsStartCmdInput").value = "gunicorn main:app";
      document.getElementById("wsInstanceTypeInput").value = "Free";
      updateServiceUrlPreview();

      const envRows = document.getElementById("wsEnvRows");
      envRows.innerHTML = "";
      addEnvRow("SMTP_HOST", "smtp.gmail.com", "smtp.gmail.com");
      addEnvRow("SMTP_USER", "", "your-email@gmail.com");
      addEnvRow("SMTP_PASS", "", "16-character App Password");
      addEnvRow("FLASK_SECRET_KEY", "", "Random secret key");

      clearFeedback("newWebServiceFeedback");
    }

    function updateWsConnectButton() {
      const urlVal = document.getElementById("wsRepoUrlInput").value.trim();
      const btn = document.getElementById("wsConnectBtn");
      const ready = isValidRepoUrl(urlVal);
      btn.disabled = !ready;
      btn.classList.toggle("ready", ready);
    }

    async function searchGithubRepositories(query) {
      const resultsBox = document.getElementById("wsSearchResults");
      const q = (query || "").trim();
      if (!q) {
        resultsBox.innerHTML = "";
        return;
      }
      resultsBox.innerHTML = "";
      const loadingNote = document.createElement("div");
      loadingNote.className = "deploy-subtext";
      loadingNote.textContent = `Searching GitHub for "${q}"...`;
      resultsBox.appendChild(loadingNote);
      try {
        const res = await fetch(`/api/github/search?q=${encodeURIComponent(q)}`);
        const data = await res.json();
        resultsBox.innerHTML = "";
        if (!res.ok || !data.ok) {
          const err = document.createElement("div");
          err.className = "deploy-subtext";
          err.textContent = data.error || "GitHub search unavailable.";
          resultsBox.appendChild(err);
          return;
        }
        const items = data.repos || [];
        if (items.length === 0) {
          const empty = document.createElement("div");
          empty.className = "deploy-subtext";
          empty.textContent = "No public repositories found.";
          resultsBox.appendChild(empty);
          return;
        }
        items.forEach((repo) => {
          const btn = document.createElement("button");
          btn.type = "button";
          btn.className = "ws-search-item";

          const title = document.createElement("strong");
          title.style.fontSize = "0.88rem";
          title.textContent = `${repo.full_name} (${repo.default_branch || "main"})`;

          const desc = document.createElement("span");
          desc.className = "deploy-subtext";
          desc.textContent = repo.description || repo.html_url;

          btn.appendChild(title);
          btn.appendChild(desc);
          btn.addEventListener("click", () => {
            selectedProvider = "GitHub";
            document.getElementById("wsRepoUrlInput").value = repo.html_url;
            retainedBranch = repo.default_branch || "main";
            updateWsConnectButton();
            resetNewWebServiceForm(repo.html_url, repo.default_branch || "main");
            webServiceStep = "configure";
            renderWorkspace();
          });
          resultsBox.appendChild(btn);
        });
      } catch {
        resultsBox.innerHTML = `<div class="deploy-subtext">Unable to reach GitHub search API.</div>`;
      }
    }

    async function loadRepoFileContent(serviceId, filePath) {
      selectedFilePath = filePath;
      renderRepoFileList();
      const viewer = document.getElementById("detailFileViewer");
      viewer.textContent = `Loading ${filePath}...`;
      try {
        const res = await fetch(`/api/projects/${serviceId}/file?path=${encodeURIComponent(filePath)}`);
        const data = await res.json();
        if (!res.ok || !data.ok) {
          viewer.textContent = data.error || "Unable to read file.";
        } else {
          viewer.textContent = data.content;
        }
      } catch {
        viewer.textContent = "Error loading file from Flask server.";
      }
    }

    function renderRepoFileList() {
      const listEl = document.getElementById("detailFileList");
      const filterText = (document.getElementById("detailFileSearch").value || "").trim().toLowerCase();
      listEl.innerHTML = "";

      const filtered = currentRepoFiles.filter((f) => f.toLowerCase().includes(filterText));
      document.getElementById("detailFileCount").textContent = String(currentRepoFiles.length);

      if (filtered.length === 0) {
        const msg = document.createElement("div");
        msg.style.fontSize = "0.82rem";
        msg.style.color = "#64748b";
        msg.textContent = currentRepoFiles.length === 0 ? "No files loaded yet. Click Sync GitHub Files." : "No matching files.";
        listEl.appendChild(msg);
        return;
      }

      filtered.forEach((filePath) => {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "repo-file-btn" + (filePath === selectedFilePath ? " active" : "");
        btn.textContent = filePath;
        btn.title = filePath;
        btn.addEventListener("click", () => {
          if (selectedDeployId) {
            loadRepoFileContent(selectedDeployId, filePath);
          }
        });
        listEl.appendChild(btn);
      });
    }

    async function loadRepoFilesForService(serviceId) {
      loadedFilesForServiceId = serviceId;
      currentRepoFiles = [];
      selectedFilePath = "";
      document.getElementById("detailFileViewer").textContent = "Loading repository files...";
      renderRepoFileList();

      try {
        const res = await fetch(`/api/projects/${serviceId}/files`);
        const data = await res.json();
        if (res.ok && data.ok) {
          currentRepoFiles = data.files || [];
          renderRepoFileList();
          const preferred =
            currentRepoFiles.find((f) => f.toLowerCase() === "index.html") ||
            currentRepoFiles.find((f) => f.toLowerCase() === "main.py") ||
            currentRepoFiles.find((f) => f.toLowerCase() === "app.py") ||
            currentRepoFiles.find((f) => f.toLowerCase().endsWith("/index.html")) ||
            currentRepoFiles.find((f) => f.toLowerCase().endsWith("/main.py")) ||
            currentRepoFiles[0];
          if (preferred) {
            loadRepoFileContent(serviceId, preferred);
          } else {
            document.getElementById("detailFileViewer").textContent = "Repository has no files loaded yet.";
          }
        } else {
          document.getElementById("detailFileViewer").textContent = data.error || "Could not load repository files.";
        }
      } catch {
        document.getElementById("detailFileViewer").textContent = "Unable to reach Flask server.";
      }
    }

    async function checkCustomDomainStatus(serviceId) {
      const noteEl = document.getElementById("detailDomainDnsNote");
      const setupPre = document.getElementById("detailDnsSetupPre");
      noteEl.textContent = "Checking domain DNS resolution...";
      try {
        const res = await fetch(`/api/projects/${serviceId}/domain-status`);
        const data = await res.json();
        if (!res.ok || !data.ok) {
          noteEl.textContent = "";
          return;
        }
        setupPre.textContent = data.setup_instructions || "";
        const openBtn = document.getElementById("detailOpenComDirectBtn");
        if (data.local_ready || data.dns_points_here) {
          noteEl.textContent = `✅ Domain active: https://${data.primary_domain} points directly to this server.`;
          noteEl.style.color = "#166534";
          if (openBtn) openBtn.href = `https://${data.primary_domain}`;
        } else {
          noteEl.textContent = `ℹ Format URL: https://${data.primary_domain} (DNS not yet pointed — "Open App" uses the live route below until you add your DNS CNAME/A record).`;
          noteEl.style.color = "#0369a1";
        }
      } catch {
        noteEl.textContent = "";
      }
    }

    function renderDetailEnvRows(envList) {
      const container = document.getElementById("detailEnvRows");
      container.innerHTML = "";
      (envList || []).forEach((item) => {
        addDetailEnvRow(item.key || "", item.value || "");
      });
    }

    function addDetailEnvRow(key = "", value = "") {
      const container = document.getElementById("detailEnvRows");
      const row = document.createElement("div");
      row.className = "env-row";

      const keyInput = document.createElement("input");
      keyInput.type = "text";
      keyInput.className = "deploy-input detail-env-key";
      keyInput.placeholder = "KEY";
      keyInput.value = key;
      keyInput.maxLength = 64;

      const valInput = document.createElement("input");
      valInput.type = key === "SMTP_PASS" || key === "FLASK_SECRET_KEY" ? "password" : "text";
      valInput.className = "deploy-input detail-env-val";
      valInput.placeholder = "Value";
      valInput.value = value;
      valInput.maxLength = 256;

      const removeBtn = document.createElement("button");
      removeBtn.type = "button";
      removeBtn.className = "env-remove-btn";
      removeBtn.textContent = "Remove";
      removeBtn.addEventListener("click", () => row.remove());

      row.appendChild(keyInput);
      row.appendChild(valInput);
      row.appendChild(removeBtn);
      container.appendChild(row);
    }

    async function loadDeployHistory(serviceId) {
      const box = document.getElementById("detailDeployHistory");
      box.innerHTML = '<div class="deploy-subtext">Loading deploy events...</div>';
      try {
        const res = await fetch(`/api/projects/${serviceId}/deploys`);
        const data = await res.json();
        box.innerHTML = "";
        const items = data.deploys || [];
        if (!items.length) {
          box.innerHTML = '<div class="deploy-subtext">No deploy history recorded yet.</div>';
          return;
        }
        items.forEach((ev) => {
          const row = document.createElement("div");
          row.className = "render-history-item";
          const left = document.createElement("div");
          const sha = ev.commit_sha ? ev.commit_sha.slice(0, 7) : "HEAD";
          const strongStatus = document.createElement("strong");
          strongStatus.textContent = ev.status || "Live";
          const midText = document.createTextNode(` · ${ev.trigger_type || "Deploy"} · `);
          const codeEl = document.createElement("code");
          codeEl.textContent = `${ev.branch || "main"}@${sha}`;
          left.appendChild(strongStatus);
          left.appendChild(midText);
          left.appendChild(codeEl);
          const right = document.createElement("span");
          right.className = "deploy-subtext";
          right.textContent = `${ev.duration_sec}s · ${ev.created_at}`;
          row.appendChild(left);
          row.appendChild(right);
          box.appendChild(row);
        });
      } catch {
        box.innerHTML = '<div class="deploy-subtext">Unable to load deploy history.</div>';
      }
    }

    function updateDetailLinksUI(svc) {
      const slug = slugifyServiceName(svc.name);
      const customDomains = svc.custom_domain || `${slug}.com`;
      const primaryDomain = parsePrimaryDomain(customDomains, slug);
      const comUrl = svc.service_url || `https://${primaryDomain}`;
      const livePath = svc.root_live_path || `/${slug}/`;
      const fullLiveUrl = `${window.location.origin}${livePath}`;
      const localhostAliasUrl = buildLocalhostAlias(primaryDomain, slug);

      document.getElementById("detailCustomDomainInput").value = customDomains;
      document.getElementById("detailComUrl").textContent = comUrl;
      document.getElementById("detailComUrl").href = livePath;
      document.getElementById("detailOpenComDirectBtn").href = livePath;
      document.getElementById("detailPreviewAddressText").textContent = comUrl;

      document.getElementById("detailLocalhostAliasUrl").textContent = localhostAliasUrl;
      document.getElementById("detailLocalhostAliasUrl").href = localhostAliasUrl;

      document.getElementById("detailLiveUrl").textContent = fullLiveUrl;
      document.getElementById("detailLiveUrl").href = livePath;
      document.getElementById("detailOpenLiveBtn").href = livePath;
    }

    function selectDeployService(svc, options = {}) {
      const keepPreview = Boolean(options.keepPreview);
      selectedDeployId = svc.id;

      document.getElementById("detailServiceName").textContent = svc.name;
      const isSuspended = (svc.service_status || "Live") === "Suspended";
      const statusEl = document.getElementById("detailStatusTag");
      statusEl.textContent = isSuspended ? "Suspended" : `${svc.service_status || "Live"} · 24h/24 Active`;
      statusEl.style.background = isSuspended ? "#fee2e2" : "#dbeafe";
      statusEl.style.color = isSuspended ? "#b91c1c" : "#1e40af";
      document.getElementById("detailSuspendBtn").textContent = isSuspended ? "▶ Resume Service" : "⏸ Suspend Service";
      document.getElementById("detailRuntimeTag").textContent = `${svc.language || "Auto"} · ${svc.branch || "main"} · ${svc.region || "Oregon"}`;
      updateDetailLinksUI(svc);
      document.getElementById("detailRepoMeta").textContent = `${svc.repo_url} (${svc.start_command || "auto"})`;
      document.getElementById("detailLogsBox").textContent = svc.deploy_log || "Service active 24h/24.";
      document.getElementById("detailBranchInput").value = svc.branch || "main";
      document.getElementById("detailRootDirInput").value = svc.root_directory || "./";
      document.getElementById("detailBuildCmdInput").value = svc.build_command || "";
      document.getElementById("detailStartCmdInput").value = svc.start_command || "";
      document.getElementById("detailHealthPathInput").value = svc.health_check_path || "/";
      document.getElementById("detailAutoDeploySelect").value = svc.auto_deploy || "Yes";
      document.getElementById("detailWebhookNote").textContent = `GitHub Webhook: ${window.location.origin}/api/webhooks/github/${svc.id}`;
      renderDetailEnvRows(svc.env_vars || []);
      loadDeployHistory(svc.id);

      if (!keepPreview) {
        const previewWrap = document.getElementById("detailPreviewWrap");
        previewWrap.style.display = "none";
        previewWrap.classList.remove("fullscreen");
        document.getElementById("detailLiveFrame").src = "about:blank";
        document.getElementById("detailTogglePreviewBtn").textContent = "Load App Preview";
      }

      renderDeploysSidebar();
      loadRepoFilesForService(svc.id);
      checkCustomDomainStatus(svc.id);
    }

    function renderDeploysSidebar() {
      const services = userProjects.filter((item) => item.kind === "web_service");
      const sidebar = document.getElementById("deploysSidebar");
      sidebar.innerHTML = "";

      services.forEach((svc) => {
        const card = document.createElement("button");
        card.type = "button";
        card.className = "deploy-list-card" + (svc.id === selectedDeployId ? " selected" : "");

        const title = document.createElement("strong");
        title.textContent = svc.name;

        const domainSpan = document.createElement("span");
        domainSpan.style.fontSize = "0.84rem";
        domainSpan.style.color = "#0078d4";
        domainSpan.style.fontWeight = "700";
        domainSpan.style.fontFamily = "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace";
        domainSpan.textContent = svc.service_url || `https://${slugifyServiceName(svc.name)}.com`;

        const status = document.createElement("span");
        status.style.fontSize = "0.76rem";
        status.style.color = (svc.service_status || "Live") === "Suspended" ? "#b91c1c" : "#166534";
        status.style.fontWeight = "600";
        status.textContent = (svc.service_status || "Live") === "Suspended"
          ? "● Suspended"
          : "● Live · Free Forever · 24h/24";

        card.appendChild(title);
        card.appendChild(domainSpan);
        card.appendChild(status);
        card.addEventListener("click", () => selectDeployService(svc));
        sidebar.appendChild(card);
      });
    }

    function renderDeploysPanel() {
      const services = userProjects.filter((item) => item.kind === "web_service");
      const emptyBox = document.getElementById("deploysEmptyState");
      const layoutBox = document.getElementById("deploysLayout");

      if (services.length === 0) {
        emptyBox.style.display = "block";
        layoutBox.style.display = "none";
        selectedDeployId = null;
        loadedFilesForServiceId = null;
        return;
      }

      emptyBox.style.display = "none";
      layoutBox.style.display = "grid";

      const current = services.find((s) => s.id === selectedDeployId) || services[0];
      if (!selectedDeployId || current.id !== selectedDeployId || loadedFilesForServiceId !== current.id) {
        selectDeployService(current);
      } else {
        renderDeploysSidebar();
      }
    }

    function renderWorkspace(skipUrlSync = false) {
      const isProject = workspaceTab === "project";
      const isWebService = workspaceTab === "web_service";
      const isDeploys = workspaceTab === "deploys";
      if (stackedWidget.currentIndex === 3 && !skipUrlSync) {
        syncBrowserUrl(3, workspaceTab);
      }

      document.getElementById("tanjona2ProjectBtn").classList.toggle("active", isProject);
      document.getElementById("tanjona2WebServiceBtn").classList.toggle("active", isWebService);
      document.getElementById("tanjona2DeploysBtn").classList.toggle("active", isDeploys);

      document.getElementById("projectPanel").style.display = isProject ? "flex" : "none";
      document.getElementById("webServicePanel").style.display =
        isWebService && webServiceStep === "select_repo" ? "flex" : "none";
      document.getElementById("newWebServicePanel").style.display =
        isWebService && webServiceStep === "configure" ? "flex" : "none";
      document.getElementById("deploysPanel").style.display = isDeploys ? "flex" : "none";

      if (isDeploys) {
        renderDeploysPanel();
        return;
      }

      if (!isProject) return;

      const container = document.getElementById("projectListContainer");
      container.innerHTML = "";
      const filtered = userProjects.filter((item) => item.kind === "project");
      if (filtered.length === 0) {
        const empty = document.createElement("p");
        empty.style.textAlign = "center";
        empty.style.color = "#475569";
        empty.style.margin = "0";
        empty.textContent = "No projects created yet.";
        container.appendChild(empty);
        return;
      }

      filtered.forEach((item) => {
        const row = document.createElement("div");
        row.className = "tanjona2-project-item";

        const label = document.createElement("span");
        label.style.fontWeight = "600";
        label.textContent = item.name;

        const delBtn = document.createElement("button");
        delBtn.type = "button";
        delBtn.className = "tanjona2-delete-btn";
        delBtn.textContent = "Delete";
        delBtn.addEventListener("click", async () => {
          const res = await fetch(`/api/projects/${item.id}`, { method: "DELETE" });
          if (res.ok) {
            userProjects = userProjects.filter((p) => p.id !== item.id);
            renderWorkspace();
          }
        });

        row.appendChild(label);
        row.appendChild(delBtn);
        container.appendChild(row);
      });
    }

    async function loadProjects() {
      try {
        const res = await fetch("/api/projects");
        const data = await res.json();
        if (res.ok && data.ok) {
          userProjects = data.projects || [];
          renderWorkspace();
        }
      } catch {
        // Ignore transient errors
      }
    }

    async function performSignOut() {
      await fetch("/api/logout", { method: "POST" });
      document.getElementById("lineEdit_2").value = "";
      retainedRepoUrl = "";
      retainedBranch = "";
      webServiceStep = "select_repo";
      selectedDeployId = null;
      loadedFilesForServiceId = null;
      currentRepoFiles = [];
      userProjects = [];
      renderWorkspace();
      updateAccountUI("", "");
      closeAccountMenu();
      stackedWidget.setCurrentIndex(0);
    }

    document.getElementById("tanjona2ProjectBtn").addEventListener("click", () => {
      workspaceTab = "project";
      document.getElementById("createProjectForm").style.display = "none";
      clearFeedback("workspaceFeedback");
      clearFeedback("webServiceFeedback");
      clearFeedback("newWebServiceFeedback");
      clearFeedback("deploysFeedback");
      renderWorkspace();
    });

    document.getElementById("tanjona2WebServiceBtn").addEventListener("click", () => {
      workspaceTab = "web_service";
      webServiceStep = "select_repo";
      document.getElementById("createProjectForm").style.display = "none";
      clearFeedback("workspaceFeedback");
      clearFeedback("webServiceFeedback");
      clearFeedback("newWebServiceFeedback");
      clearFeedback("deploysFeedback");
      renderWorkspace();
    });

    document.getElementById("tanjona2DeploysBtn").addEventListener("click", () => {
      workspaceTab = "deploys";
      document.getElementById("createProjectForm").style.display = "none";
      clearFeedback("workspaceFeedback");
      clearFeedback("webServiceFeedback");
      clearFeedback("newWebServiceFeedback");
      clearFeedback("deploysFeedback");
      renderWorkspace();
    });

    document.getElementById("deploysNewBtn").addEventListener("click", () => {
      workspaceTab = "web_service";
      webServiceStep = "select_repo";
      renderWorkspace();
    });

    document.getElementById("deploysEmptyConnectBtn").addEventListener("click", () => {
      workspaceTab = "web_service";
      webServiceStep = "select_repo";
      renderWorkspace();
    });

    document.getElementById("detailFileSearch").addEventListener("input", renderRepoFileList);

    document.getElementById("detailSaveDomainBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const rawDomain = document.getElementById("detailCustomDomainInput").value.trim();
      const btn = document.getElementById("detailSaveDomainBtn");
      btn.disabled = true;
      btn.textContent = "Saving...";
      try {
        const res = await fetch(`/api/projects/${selectedDeployId}/domain`, {
          method: "PATCH",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ custom_domain: rawDomain }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("deploysFeedback", data.error || "Could not update custom domain.", true);
        } else if (data.project) {
          const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
          if (idx !== -1) {
            userProjects[idx] = data.project;
          }
          updateDetailLinksUI(data.project);
          renderDeploysSidebar();
          checkCustomDomainStatus(selectedDeployId);
          showFeedback("deploysFeedback", `Custom domain saved: ${data.project.custom_domain}`, false);
        }
      } catch {
        showFeedback("deploysFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
        btn.textContent = "Save Domain";
      }
    });

    document.getElementById("detailCopyComBtn").addEventListener("click", async () => {
      const urlText = document.getElementById("detailComUrl").textContent;
      try {
        await navigator.clipboard.writeText(urlText);
        showFeedback("deploysFeedback", `Copied ${urlText}`, false);
      } catch {
        showFeedback("deploysFeedback", `Domain link: ${urlText}`, false);
      }
    });

    document.getElementById("detailCopyLocalhostBtn").addEventListener("click", async () => {
      const urlText = document.getElementById("detailLocalhostAliasUrl").textContent;
      try {
        await navigator.clipboard.writeText(urlText);
        showFeedback("deploysFeedback", `Copied ${urlText}`, false);
      } catch {
        showFeedback("deploysFeedback", `Localhost link: ${urlText}`, false);
      }
    });

    document.getElementById("detailCopyLiveBtn").addEventListener("click", async () => {
      const urlText = document.getElementById("detailLiveUrl").textContent;
      try {
        await navigator.clipboard.writeText(urlText);
        showFeedback("deploysFeedback", `Copied Live Link: ${urlText}`, false);
      } catch {
        showFeedback("deploysFeedback", `Live link: ${urlText}`, false);
      }
    });

    function openAppPreview() {
      const wrap = document.getElementById("detailPreviewWrap");
      const frame = document.getElementById("detailLiveFrame");
      const btn = document.getElementById("detailTogglePreviewBtn");
      const livePath = document.getElementById("detailOpenLiveBtn").getAttribute("href");
      frame.src = livePath;
      wrap.style.display = "flex";
      btn.textContent = "Hide App Preview";
    }

    function closeAppPreview() {
      const wrap = document.getElementById("detailPreviewWrap");
      const frame = document.getElementById("detailLiveFrame");
      const btn = document.getElementById("detailTogglePreviewBtn");
      wrap.style.display = "none";
      wrap.classList.remove("fullscreen");
      frame.src = "about:blank";
      btn.textContent = "Load App Preview";
    }

    document.getElementById("detailTogglePreviewBtn").addEventListener("click", () => {
      const wrap = document.getElementById("detailPreviewWrap");
      if (wrap.style.display === "none") {
        openAppPreview();
      } else {
        closeAppPreview();
      }
    });

    document.getElementById("detailReloadPreviewBtn").addEventListener("click", () => {
      const frame = document.getElementById("detailLiveFrame");
      const livePath = document.getElementById("detailOpenLiveBtn").getAttribute("href");
      frame.src = livePath + (livePath.includes("?") ? "&" : "?") + "_t=" + Date.now();
    });

    document.getElementById("detailFullscreenPreviewBtn").addEventListener("click", () => {
      const wrap = document.getElementById("detailPreviewWrap");
      wrap.classList.toggle("fullscreen");
    });

    document.getElementById("detailClosePreviewBtn").addEventListener("click", closeAppPreview);

    document.getElementById("detailSyncBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const btn = document.getElementById("detailSyncBtn");
      btn.disabled = true;
      btn.textContent = "Syncing...";
      try {
        const res = await fetch(`/api/projects/${selectedDeployId}/sync`, { method: "POST" });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("deploysFeedback", data.error || "GitHub sync failed.", true);
        } else {
          const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
          if (idx !== -1 && data.project) {
            userProjects[idx] = data.project;
            document.getElementById("detailLogsBox").textContent = data.project.deploy_log || "";
            document.getElementById("detailRuntimeTag").textContent = `${data.project.language || "Auto"} · ${data.project.branch || "main"} · ${data.project.region || "Oregon"}`;
          }
          await loadRepoFilesForService(selectedDeployId);
          if (document.getElementById("detailPreviewWrap").style.display !== "none") {
            const livePath = document.getElementById("detailOpenLiveBtn").getAttribute("href");
            document.getElementById("detailLiveFrame").src = livePath + "?_t=" + Date.now();
          }
          showFeedback("deploysFeedback", `Loaded ${data.file_count} files from GitHub.`, false);
        }
      } catch {
        showFeedback("deploysFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
        btn.textContent = "Sync GitHub Files";
      }
    });

    document.getElementById("detailDeleteBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      const res = await fetch(`/api/projects/${selectedDeployId}`, { method: "DELETE" });
      if (res.ok) {
        userProjects = userProjects.filter((p) => p.id !== selectedDeployId);
        selectedDeployId = null;
        loadedFilesForServiceId = null;
        currentRepoFiles = [];
        renderWorkspace();
      }
    });

    document.getElementById("wsGithubBtn").addEventListener("click", () => {
      selectedProvider = "GitHub";
      document.getElementById("wsSearchInput").focus();
    });

    document.getElementById("wsSearchInput").addEventListener("input", (e) => {
      clearTimeout(githubSearchTimer);
      const val = e.target.value;
      githubSearchTimer = setTimeout(() => searchGithubRepositories(val), 350);
    });

    document.getElementById("wsPublicRepoBtn").addEventListener("click", () => {
      selectedProvider = "Public Git repository";
      document.getElementById("wsRepoUrlInput").focus();
    });

    document.getElementById("wsRepoUrlInput").addEventListener("input", () => {
      clearFeedback("webServiceFeedback");
      updateWsConnectButton();
    });

    document.getElementById("wsConnectForm").addEventListener("submit", (e) => {
      e.preventDefault();
      clearFeedback("webServiceFeedback");

      const repoUrl = normalizeRepoInput(document.getElementById("wsRepoUrlInput").value);
      if (!isValidRepoUrl(repoUrl)) {
        showFeedback(
          "webServiceFeedback",
          "Please enter a valid repository URL (e.g. https://github.com/example/my-app or owner/repo).",
          true
        );
        return;
      }

      resetNewWebServiceForm(repoUrl, "main");
      webServiceStep = "configure";
      renderWorkspace();
    });

    document.getElementById("wsBackToRepoBtn").addEventListener("click", () => {
      webServiceStep = "select_repo";
      renderWorkspace();
    });

    document.getElementById("wsCancelDeployBtn").addEventListener("click", () => {
      webServiceStep = "select_repo";
      renderWorkspace();
    });

    document.getElementById("wsServiceNameInput").addEventListener("input", updateServiceUrlPreview);
    document.getElementById("wsCustomDomainInput").addEventListener("input", () => {
      customDomainEditedManually = document.getElementById("wsCustomDomainInput").value.trim().length > 0;
      updateServiceUrlPreview();
    });

    document.getElementById("detailAddEnvBtn").addEventListener("click", () => {
      addDetailEnvRow("", "");
    });

    async function triggerRedeploy(clearCache) {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const btn = document.getElementById(clearCache ? "detailClearDeployBtn" : "detailRedeployBtn");
      const origText = btn.textContent;
      btn.disabled = true;
      btn.textContent = clearCache ? "Clearing & Deploying..." : "Deploying...";
      try {
        const res = await fetch(`/api/projects/${selectedDeployId}/redeploy`, {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ clear_cache: Boolean(clearCache) }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("deploysFeedback", data.error || "Redeploy failed.", true);
        } else if (data.project) {
          const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
          if (idx !== -1) userProjects[idx] = data.project;
          selectDeployService(data.project, { keepPreview: true });
          showFeedback("deploysFeedback", `Deploy succeeded (${data.project.service_url})`, false);
        }
      } catch {
        showFeedback("deploysFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
        btn.textContent = origText;
      }
    }

    document.getElementById("detailRedeployBtn").addEventListener("click", () => triggerRedeploy(false));
    document.getElementById("detailClearDeployBtn").addEventListener("click", () => triggerRedeploy(true));

    document.getElementById("detailSuspendBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const res = await fetch(`/api/projects/${selectedDeployId}/toggle-suspend`, { method: "POST" });
      const data = await res.json();
      if (res.ok && data.ok && data.project) {
        const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
        if (idx !== -1) userProjects[idx] = data.project;
        selectDeployService(data.project, { keepPreview: true });
        showFeedback("deploysFeedback", `Service status: ${data.project.service_status}`, false);
      } else {
        showFeedback("deploysFeedback", data.error || "Could not toggle service status.", true);
      }
    });

    document.getElementById("detailSaveSettingsBtn").addEventListener("click", async () => {
      if (!selectedDeployId) return;
      clearFeedback("deploysFeedback");
      const envVars = [];
      document.querySelectorAll("#detailEnvRows .env-row").forEach((row) => {
        const key = (row.querySelector(".detail-env-key")?.value || "").trim();
        const value = row.querySelector(".detail-env-val")?.value || "";
        if (key) envVars.push({ key, value });
      });
      const btn = document.getElementById("detailSaveSettingsBtn");
      btn.disabled = true;
      btn.textContent = "Saving & Redeploying...";
      try {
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
            env_vars: envVars
          }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("deploysFeedback", data.error || "Failed to update settings.", true);
        } else if (data.project) {
          const idx = userProjects.findIndex((p) => p.id === selectedDeployId);
          if (idx !== -1) userProjects[idx] = data.project;
          selectDeployService(data.project, { keepPreview: true });
          showFeedback("deploysFeedback", "Settings & environment variables saved and redeployed.", false);
        }
      } catch {
        showFeedback("deploysFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
        btn.textContent = "Save Changes & Redeploy";
      }
    });

    document.getElementById("wsAddEnvBtn").addEventListener("click", () => {
      addEnvRow("", "", "Value");
    });

    document.getElementById("wsGenerateSecretBtn").addEventListener("click", () => {
      const bytes = new Uint8Array(24);
      window.crypto.getRandomValues(bytes);
      const token = Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");

      const rows = Array.from(document.querySelectorAll("#wsEnvRows .env-row"));
      let targetInput = null;
      for (const row of rows) {
        const keyInput = row.querySelector(".env-key-input");
        if (keyInput && keyInput.value.trim().toUpperCase() === "FLASK_SECRET_KEY") {
          targetInput = row.querySelector(".env-val-input");
          break;
        }
      }
      if (targetInput) {
        targetInput.type = "text";
        targetInput.value = token;
      } else {
        addEnvRow("FLASK_SECRET_KEY", token, "Random secret key");
      }
    });

    document.getElementById("newWebServiceForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("newWebServiceFeedback");

      const serviceName = document.getElementById("wsServiceNameInput").value.trim();
      const slug = slugifyServiceName(serviceName);
      if (!serviceName) {
        showFeedback("newWebServiceFeedback", "Please enter a service name.", true);
        return;
      }

      const envVars = [];
      document.querySelectorAll("#wsEnvRows .env-row").forEach((row) => {
        const key = (row.querySelector(".env-key-input")?.value || "").trim();
        const value = row.querySelector(".env-val-input")?.value || "";
        if (key) {
          envVars.push({ key, value });
        }
      });

      const deployBtn = document.getElementById("wsDeployBtn");
      deployBtn.disabled = true;
      deployBtn.textContent = "Deploying & Loading GitHub...";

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
        if (!res.ok || !data.ok) {
          showFeedback("newWebServiceFeedback", data.error || "Could not deploy web service.", true);
        } else {
          userProjects.unshift(data.project);
          document.getElementById("wsRepoUrlInput").value = "";
          updateWsConnectButton();
          selectedDeployId = data.project.id;
          loadedFilesForServiceId = null;
          currentRepoFiles = [];
          workspaceTab = "deploys";
          webServiceStep = "select_repo";
          renderWorkspace();
          const deployedUrl = data.project.service_url || `https://${slug}.com`;
          showFeedback(
            "deploysFeedback",
            `Deployed ${deployedUrl} (Free Forever · 24h/24) — ${data.project.file_count || 0} GitHub files ready.`,
            false
          );
        }
      } catch {
        showFeedback("newWebServiceFeedback", "Unable to reach the Flask server.", true);
      } finally {
        deployBtn.disabled = false;
        deployBtn.textContent = "Deploy Web Service";
      }
    });

    document.getElementById("createProjectBtn").addEventListener("click", () => {
      const form = document.getElementById("createProjectForm");
      form.style.display = form.style.display === "none" ? "flex" : "none";
      clearFeedback("workspaceFeedback");
      if (form.style.display === "flex") {
        document.getElementById("newProjectName").focus();
      }
    });

    document.getElementById("cancelCreateBtn").addEventListener("click", () => {
      document.getElementById("createProjectForm").style.display = "none";
      document.getElementById("newProjectName").value = "";
      clearFeedback("workspaceFeedback");
    });

    document.getElementById("createProjectForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("workspaceFeedback");
      const name = document.getElementById("newProjectName").value.trim();
      if (!name) {
        showFeedback("workspaceFeedback", "Please enter a name.", true);
        return;
      }

      const res = await fetch("/api/projects", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ name, kind: "project" }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) {
        showFeedback("workspaceFeedback", data.error || "Could not create item.", true);
      } else {
        userProjects.unshift(data.project);
        document.getElementById("newProjectName").value = "";
        document.getElementById("createProjectForm").style.display = "none";
        renderWorkspace();
      }
    });

    document.getElementById("menuLoginBtn").addEventListener("click", () => {
      closeAccountMenu();
      stackedWidget.setCurrentIndex(0);
    });

    document.getElementById("menuSignupBtn").addEventListener("click", () => {
      closeAccountMenu();
      resetSignupForm();
      stackedWidget.setCurrentIndex(1);
    });

    document.getElementById("menuHomeBtn").addEventListener("click", () => {
      closeAccountMenu();
      stackedWidget.setCurrentIndex(3);
    });

    document.getElementById("menuAddAccountBtn").addEventListener("click", () => {
      closeAccountMenu();
      resetSignupForm();
      stackedWidget.setCurrentIndex(1);
    });

    document.getElementById("menuLogoutBtn").addEventListener("click", performSignOut);

    document.getElementById("pushButton_2").addEventListener("click", () => {
      clearFeedback("loginFeedback");
      resetSignupForm();
      stackedWidget.setCurrentIndex(1);
    });

    document.getElementById("goToLoginBtn").addEventListener("click", () => {
      clearFeedback("signupFeedback");
      stackedWidget.setCurrentIndex(0);
    });

    document.getElementById("pushButton").addEventListener("click", () => {
      if (stackedWidget.currentIndex === 2) {
        clearFeedback("verifyFeedback");
        stackedWidget.setCurrentIndex(1);
      } else if (stackedWidget.currentIndex === 3 && workspaceTab === "web_service" && webServiceStep === "configure") {
        webServiceStep = "select_repo";
        renderWorkspace();
      } else {
        stackedWidget.setCurrentIndex(0);
      }
    });

    document.querySelectorAll(".toggle-pwd").forEach((btn) => {
      btn.addEventListener("click", () => {
        const input = document.getElementById(btn.dataset.target);
        const isPwd = input.type === "password";
        input.type = isPwd ? "text" : "password";
        btn.textContent = isPwd ? "Hide" : "Show";
      });
    });

    document.getElementById("signupPassword").addEventListener("input", (e) => {
      const status = validatePasswordRules(e.target.value);
      const hint = document.getElementById("pwdRuleHint");
      hint.textContent = `Letters: ${status.letters}/4 · Digits: ${status.digits}/1 · Length: ${status.length}/5`;
      hint.className = status.valid ? "pwd-hint valid" : "pwd-hint";
    });

    document.getElementById("loginForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("loginFeedback");
      const btn = document.getElementById("commandLinkButton");
      btn.disabled = true;

      try {
        const res = await fetch("/api/login", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: document.getElementById("lineEdit").value,
            password: document.getElementById("lineEdit_2").value,
          }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("loginFeedback", data.error || "Sign-in error.", true);
        } else {
          document.getElementById("lineEdit_2").value = "";
          updateAccountUI(data.email, data.username);
          workspaceTab = "project";
          webServiceStep = "select_repo";
          await loadProjects();
          stackedWidget.setCurrentIndex(data.target_index ?? 3);
        }
      } catch {
        showFeedback("loginFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
      }
    });

    document.getElementById("signupForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("signupFeedback");

      const password = document.getElementById("signupPassword").value;
      const check = validatePasswordRules(password);
      if (!check.valid) {
        showFeedback(
          "signupFeedback",
          "Password must be at least 5 characters long with at least 4 letters and 1 digit.",
          true
        );
        return;
      }

      const btn = document.getElementById("commandLinkButton_2");
      btn.disabled = true;

      try {
        const res = await fetch("/api/signup", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            username: document.getElementById("signupUsername").value,
            email: document.getElementById("signupEmail").value,
            password: password,
          }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("signupFeedback", data.error || "Sign-up error.", true);
        } else {
          pendingVerifyEmail = data.email;
          document.getElementById("verifyTargetEmail").textContent = data.email;
          document.getElementById("verifyCodeInput").value = "";
          const fbBanner = document.getElementById("verifyFallbackBanner");
          if (data.delivery_mode === "fallback" && data.fallback_code) {
            fbBanner.textContent = `Free-host email fallback active (SMTP blocked by host firewall). Use confirmation code: ${data.fallback_code}`;
            fbBanner.style.display = "block";
          } else {
            fbBanner.textContent = "";
            fbBanner.style.display = "none";
          }
          clearFeedback("verifyFeedback");
          stackedWidget.setCurrentIndex(data.target_index ?? 2);
        }
      } catch {
        showFeedback("signupFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
      }
    });

    document.getElementById("verifyForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      clearFeedback("verifyFeedback");

      const code = document.getElementById("verifyCodeInput").value.trim();
      if (!/^\d{6}$/.test(code)) {
        showFeedback("verifyFeedback", "Please enter the 6-digit confirmation code.", true);
        return;
      }

      const btn = document.getElementById("verifySubmitBtn");
      btn.disabled = true;

      try {
        const res = await fetch("/api/verify-code", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ email: pendingVerifyEmail, code }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("verifyFeedback", data.error || "Verification failed.", true);
        } else {
          const verifiedEmail = data.email || pendingVerifyEmail;
          pendingVerifyEmail = "";
          resetSignupForm();
          document.getElementById("lineEdit").value = "";
          document.getElementById("lineEdit_2").value = "";
          stackedWidget.setCurrentIndex(data.target_index ?? 0);
          showFeedback(
            "loginFeedback",
            `Account verified and registered for ${verifiedEmail}. You can now log in.`,
            false
          );
        }
      } catch {
        showFeedback("verifyFeedback", "Unable to reach the Flask server.", true);
      } finally {
        btn.disabled = false;
      }
    });

    document.getElementById("resendCodeBtn").addEventListener("click", async () => {
      clearFeedback("verifyFeedback");
      try {
        const res = await fetch("/api/resend-code", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ email: pendingVerifyEmail }),
        });
        const data = await res.json();
        if (!res.ok || !data.ok) {
          showFeedback("verifyFeedback", data.error || "Could not resend confirmation code.", true);
        } else {
          const fbBanner = document.getElementById("verifyFallbackBanner");
          if (data.delivery_mode === "fallback" && data.fallback_code) {
            fbBanner.textContent = `Free-host email fallback active (SMTP blocked by host firewall). New confirmation code: ${data.fallback_code}`;
            fbBanner.style.display = "block";
            showFeedback("verifyFeedback", "New confirmation code generated below.", false);
          } else {
            fbBanner.textContent = "";
            fbBanner.style.display = "none";
            showFeedback(
              "verifyFeedback",
              "A new confirmation code has been sent to your email. Please check your inbox.",
              false
            );
          }
        }
      } catch {
        showFeedback("verifyFeedback", "Unable to reach the Flask server.", true);
      }
    });

    if (initialPage === 3) {
      loadProjects();
    }
  </script>
</body>
</html>
"""


def get_db():
    conn = sqlite3.connect(DB_PATH, timeout=15.0)
    conn.row_factory = sqlite3.Row
    try:
        conn.execute("PRAGMA busy_timeout = 10000")
    except sqlite3.Error:
        pass
    return conn


def init_db():
    os.makedirs(DEPLOYMENTS_DIR, exist_ok=True)
    with get_db() as conn:
        try:
            conn.execute("PRAGMA journal_mode = WAL")
        except sqlite3.Error:
            pass
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS app_meta (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL DEFAULT ''
            )
            """
        )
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
        existing_cols = {
            row["name"]
            for row in conn.execute("PRAGMA table_info(projects)").fetchall()
        }
        migrations = {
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
        conn.commit()


def is_valid_password(password: str) -> bool:
    if len(password) < 5:
        return False
    letter_count = sum(1 for ch in password if ch.isalpha())
    digit_count = sum(1 for ch in password if ch.isdigit())
    return letter_count >= 4 and digit_count >= 1


def parse_service_name_and_domain(raw_name: str) -> tuple[str, str | None]:
    val = (raw_name or "").strip().lower()
    if "://" in val:
        parsed = urlparse(val)
        val = (parsed.netloc or parsed.path or "").strip().lower()
    val = val.split("/")[0].split(":")[0].strip().rstrip(".")
    explicit_domain = None
    base_part = val
    if re.match(r"^[a-z0-9-]+(\.[a-z0-9-]+)+$", val):
        explicit_domain = val[4:] if val.startswith("www.") else val
        base_part = explicit_domain.split(".")[0]
    cleaned = re.sub(r"[^a-z0-9-]+", "-", base_part)
    cleaned = re.sub(r"-+", "-", cleaned).strip("-")
    slug = (cleaned or "web-service")[:60]
    return slug, explicit_domain


def slugify_service_name(raw_name: str) -> str:
    slug, _ = parse_service_name_and_domain(raw_name)
    return slug


def normalize_domain_token(raw: str) -> str:
    val = (raw or "").strip().lower()
    if not val:
        return ""
    if "://" in val:
        parsed = urlparse(val)
        val = (parsed.netloc or parsed.path or "").strip().lower()
    val = val.split("/")[0].split(":")[0].strip().rstrip(".")
    if not val or " " in val:
        return ""
    if not re.match(r"^[a-z0-9.-]+$", val):
        return ""
    return val


def normalize_custom_domains(raw_domains: str, fallback_slug: str = "") -> list[str]:
    tokens = re.split(r"[\s,;]+", (raw_domains or "").strip())
    result: list[str] = []
    for tok in tokens:
        clean = normalize_domain_token(tok)
        if clean and clean not in result:
            result.append(clean)
    if not result and fallback_slug:
        result.append(f"{slugify_service_name(fallback_slug)}.com")
    return result


def extract_repo_name(repo_url: str) -> str:
    parsed = urlparse(repo_url.strip())
    parts = [p for p in parsed.path.strip("/").split("/") if p]
    if len(parts) >= 2:
        last_part = parts[1]
    elif parts:
        last_part = parts[0]
    else:
        last_part = parsed.netloc or "web-service"
    if last_part.endswith(".git"):
        last_part = last_part[:-4]
    return slugify_service_name(last_part)


def build_direct_com_url(service_name: str, custom_domain: str = "") -> str:
    domains = normalize_custom_domains(custom_domain, service_name)
    return f"https://{domains[0]}"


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
    to_remove = []
    for mod_name, mod_obj in list(sys.modules.items()):
        mod_file = getattr(mod_obj, "__file__", None)
        if mod_file:
            try:
                if os.path.realpath(mod_file).startswith(real_dir + os.sep):
                    to_remove.append(mod_name)
            except OSError:
                pass
    for mod_name in to_remove:
        sys.modules.pop(mod_name, None)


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
            if parts:
                repo = parts[0][:-4] if parts[0].endswith(".git") else parts[0]
                return owner, repo, None
            return owner, f"{owner}.github.io", None

    if "github.com" not in host or len(parts) < 2:
        return None

    owner = parts[0]
    repo = parts[1][:-4] if parts[1].endswith(".git") else parts[1]
    if not owner or not repo:
        return None

    branch_from_url = None
    if len(parts) >= 4 and parts[2] in ("tree", "blob"):
        branch_from_url = parts[3]
    return owner, repo, branch_from_url


def detect_github_default_branch(owner: str, repo: str) -> str | None:
    api_url = f"https://api.github.com/repos/{quote(owner)}/{quote(repo)}"
    try:
        headers = {
            "User-Agent": "Tanjona-Flask-Deployer/1.0",
            "Accept": "application/vnd.github+json",
        }
        gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
        if gh_token:
            headers["Authorization"] = f"Bearer {gh_token}"
        req = urllib.request.Request(api_url, headers=headers)
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
            default_branch = (payload.get("default_branch") or "").strip()
            return default_branch or None
    except Exception:
        return None


def fetch_github_repo_files(repo_url: str, branch: str, service_dir: str) -> tuple[int, str, list[str]]:
    logs = [
        f"[{time.strftime('%H:%M:%S')}] Starting Free 24h/24 deploy for {repo_url}",
        f"[{time.strftime('%H:%M:%S')}] Target branch: {branch}",
    ]
    gh = parse_github_owner_repo(repo_url)
    if not gh:
        os.makedirs(service_dir, exist_ok=True)
        logs.append(f"[{time.strftime('%H:%M:%S')}] Non-GitHub URL recorded; skipping archive download.")
        return 0, branch, logs

    owner, repo, url_branch = gh
    branches_to_try = []
    for candidate in (url_branch, branch, "main", "master", "gh-pages"):
        if candidate and candidate not in branches_to_try:
            branches_to_try.append(candidate)

    detected_default = detect_github_default_branch(owner, repo)
    if detected_default and detected_default not in branches_to_try:
        branches_to_try.insert(1 if url_branch else 0, detected_default)

    zip_bytes = None
    used_branch = branch
    last_err = None

    candidate_urls: list[tuple[str, str]] = []
    for br in branches_to_try:
        encoded_br = quote(br, safe="/")
        candidate_urls.append((br, f"https://github.com/{quote(owner)}/{quote(repo)}/archive/refs/heads/{encoded_br}.zip"))
        candidate_urls.append((br, f"https://api.github.com/repos/{quote(owner)}/{quote(repo)}/zipball/{encoded_br}"))
    candidate_urls.append((detected_default or branch, f"https://github.com/{quote(owner)}/{quote(repo)}/archive/HEAD.zip"))

    for br, archive_url in candidate_urls:
        try:
            headers = {"User-Agent": "Tanjona-Flask-Deployer/1.0"}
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
                    if not inner_parts:
                        continue
                    if any(p in ("", ".", "..") for p in inner_parts):
                        continue
                    if inner_parts[0] == ".git":
                        continue

                    rel_path = os.path.join(*inner_parts)
                    dest_path = os.path.realpath(os.path.join(temp_dir, rel_path))
                    if not dest_path.startswith(os.path.realpath(temp_dir) + os.sep):
                        continue

                    if info.file_size > 10 * 1024 * 1024:
                        continue
                    if total_written + info.file_size > 50 * 1024 * 1024:
                        break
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
    for root, _, filenames in os.walk(service_dir):
        for fname in filenames:
            full = os.path.join(root, fname)
            rel = os.path.relpath(full, service_dir).replace("\\", "/")
            files.append(rel)
    files.sort()
    return files


def parse_start_target(start_command: str) -> tuple[str, str]:
    cmd = (start_command or "").strip()
    for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_./-]*):([A-Za-z_][A-Za-z0-9_]*)", cmd):
        mod_raw = m.group(1)
        attr_name = m.group(2)
        mod_path = mod_raw.replace(".", "/").strip("/")
        if not mod_path.endswith(".py"):
            mod_path += ".py"
        return mod_path, attr_name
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
    ]
    for rel_path, attr in candidates:
        full = os.path.join(service_dir, rel_path)
        if os.path.isfile(full):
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
                    if re.search(r"\bFlask\s*\(", snippet):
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
                        k = k.strip()
                        v = v.strip()
                        if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
                            v = v[1:-1]
                        if k:
                            env_map[k] = v
                break
            except OSError:
                pass

    raw_env = svc.get("env_vars_json") or "[]"
    try:
        parsed = json.loads(raw_env)
        if isinstance(parsed, list):
            for entry in parsed:
                if isinstance(entry, dict):
                    k = str(entry.get("key") or "").strip()
                    v = str(entry.get("value") or "")
                    if k:
                        env_map[k] = v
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


def load_wsgi_app_from_file(service_dir: str, py_rel_path: str, attr_name: str, svc: dict | None = None):
    full_path = os.path.realpath(os.path.join(service_dir, py_rel_path))
    if not full_path.startswith(os.path.realpath(service_dir) + os.sep) or not os.path.isfile(full_path):
        return None, f"Entry file {py_rel_path} not found."

    mtime = os.path.getmtime(full_path)
    env_overrides = _parse_service_env(svc or {}, service_dir)
    env_sig = hashlib.sha256(json.dumps(env_overrides, sort_keys=True).encode("utf-8")).hexdigest()

    cache_entry = _LOADED_APPS_CACHE.get(service_dir)
    if (
        cache_entry
        and cache_entry["path"] == full_path
        and cache_entry["mtime"] == mtime
        and cache_entry.get("env_sig") == env_sig
    ):
        return cache_entry["app"], cache_entry["error"]

    with _DEPLOY_LOCK:
        cache_entry = _LOADED_APPS_CACHE.get(service_dir)
        if (
            cache_entry
            and cache_entry["path"] == full_path
            and cache_entry["mtime"] == mtime
            and cache_entry.get("env_sig") == env_sig
        ):
            return cache_entry["app"], cache_entry["error"]

        _purge_service_modules(service_dir)
        entry_dir = os.path.dirname(full_path)
        added_paths = []
        venv_candidates = []
        venv_dir = os.path.join(service_dir, ".venv")
        if os.path.isdir(venv_dir):
            for root_v, dirs_v, _ in os.walk(venv_dir):
                if os.path.basename(root_v) == "site-packages":
                    venv_candidates.append(root_v)
        for p in [*venv_candidates, entry_dir, service_dir]:
            if p not in sys.path:
                sys.path.insert(0, p)
                added_paths.append(p)

        orig_flask_run = Flask.run
        Flask.run = lambda *args, **kwargs: None

        loaded_app = None
        load_error = None
        mod_name = f"tanjona_deployed_{abs(hash((service_dir, full_path, mtime, env_sig)))}"
        try:
            with _temporary_cwd(entry_dir), _temporary_env(env_overrides):
                spec = importlib.util.spec_from_file_location(mod_name, full_path)
                if spec is None or spec.loader is None:
                    load_error = f"Could not create import spec for {py_rel_path}."
                else:
                    mod = importlib.util.module_from_spec(spec)
                    sys.modules[mod_name] = mod
                    spec.loader.exec_module(mod)
                    candidate = getattr(mod, attr_name, None)
                    if candidate is None:
                        for val in vars(mod).values():
                            if isinstance(val, Flask):
                                candidate = val
                                break
                    if candidate is not None and callable(candidate):
                        if isinstance(candidate, Flask):
                            candidate.root_path = entry_dir
                            candidate.__dict__.pop("jinja_loader", None)
                            try:
                                from jinja2 import ChoiceLoader, FileSystemLoader
                                existing_loader = candidate.jinja_loader
                                fallback_loaders = [FileSystemLoader(entry_dir), FileSystemLoader(service_dir)]
                                if existing_loader is not None:
                                    candidate.jinja_loader = ChoiceLoader([existing_loader] + fallback_loaders)
                                else:
                                    candidate.jinja_loader = ChoiceLoader(fallback_loaders)
                            except Exception:
                                pass
                            if svc and svc.get("id"):
                                candidate.config["SESSION_COOKIE_NAME"] = f"tanjona_svc_{svc['id']}_session"
                            if env_overrides.get("FLASK_SECRET_KEY"):
                                candidate.secret_key = env_overrides["FLASK_SECRET_KEY"]
                        loaded_app = candidate
                    else:
                        load_error = f"No Flask WSGI app '{attr_name}' found inside {py_rel_path}."
        except BaseException as exc:
            sys.modules.pop(mod_name, None)
            load_error = f"{type(exc).__name__}: {exc}"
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
        lead = match.group(1)
        quote_ch = match.group(2) or ""
        rest = match.group(3)
        tail = match.group(4)
        if rest.startswith("/") or rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}{tail}"

    text = re.sub(
        r'(url\(\s*)(["\']?)/(?!/)([^"\')\s]+)\2(\s*\))',
        _rw_css_url,
        text,
        flags=re.IGNORECASE,
    )

    def _rw_css_import(match):
        lead = match.group(1)
        quote_ch = match.group(2)
        rest = match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}"

    text = re.sub(
        r'(@import\s+)(["\'])/(?!/)([^"\']+?)\2',
        _rw_css_import,
        text,
        flags=re.IGNORECASE,
    )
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
        lead = match.group(1)
        quote_ch = match.group(2)
        rest = match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{lead}{quote_ch}{prefix}/{rest}{quote_ch}"

    text = re.sub(
        r'(\b(?:from|import)\s*\(?\s*)(["\'])/(?!/)([^"\'\n]+?)\2',
        _rw_js_import,
        text,
    )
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
        attr = match.group(1)
        quote_char = match.group(2)
        rest = match.group(3)
        if rest.startswith(prefix_no_slash + "/") or rest == prefix_no_slash:
            return match.group(0)
        return f"{attr}{quote_char}{prefix}/{rest}"

    text = re.sub(
        r'(\b(?:href|src|action|poster|data-src|data-href)\s*=\s*)(["\'])/(?!/)([^"\']*)',
        _rewrite_attr,
        text,
        flags=re.IGNORECASE,
    )

    def _rewrite_srcset(match):
        attr = match.group(1)
        quote_char = match.group(2)
        val = match.group(3)
        parts = []
        for item in val.split(","):
            stripped = item.lstrip()
            lead_ws = item[:len(item) - len(stripped)]
            if stripped.startswith("/") and not stripped.startswith("//"):
                url_part = stripped.split(None, 1)[0]
                if not url_part.startswith(prefix + "/") and url_part != prefix:
                    stripped = prefix + stripped
            parts.append(lead_ws + stripped)
        return f"{attr}{quote_char}{','.join(parts)}{quote_char}"

    text = re.sub(
        r'(\bsrcset\s*=\s*)(["\'])([^"\']*)\2',
        _rewrite_srcset,
        text,
        flags=re.IGNORECASE,
    )

    shim = (
        f'<script>(function(){{'
        f'var p={json.dumps(prefix)};'
        f'function rw(u){{'
        f'if(typeof u!=="string")return u;'
        f'if(u.startsWith("/")&&!u.startsWith("//")&&u!==p&&!u.startsWith(p+"/")){{return p+u;}}'
        f'try{{if(u.startsWith(location.origin+"/")){{var pt=u.slice(location.origin.length);if(pt!==p&&!pt.startsWith(p+"/")){{return location.origin+p+pt;}}}}}}catch(e){{}}'
        f'return u;'
        f'}}'
        f'if(window.fetch){{var of=window.fetch;window.fetch=function(i,init){{'
        f'if(typeof i==="string"){{i=rw(i);}}'
        f'else if(i&&typeof i==="object"&&typeof i.url==="string"){{try{{var u=new URL(i.url,location.origin);if(u.origin===location.origin){{i=new Request(rw(u.pathname)+u.search,i);}}}}catch(e){{}}}}'
        f'return of.call(this,i,init);'
        f'}};}}'
        f'if(window.XMLHttpRequest){{var xo=XMLHttpRequest.prototype.open;XMLHttpRequest.prototype.open=function(m,u){{'
        f'var a=Array.prototype.slice.call(arguments);if(typeof a[1]==="string"){{a[1]=rw(a[1]);}}return xo.apply(this,a);'
        f'}};}}'
        f'if(window.open){{var wo=window.open;window.open=function(u,n,f){{return wo.call(this,typeof u==="string"?rw(u):u,n,f);}};}}'
        f'if(window.history){{["pushState","replaceState"].forEach(function(fn){{'
        f'var orig=window.history[fn];if(typeof orig==="function"){{window.history[fn]=function(s,t,u){{return orig.call(this,s,t,typeof u==="string"?rw(u):u);}};}}'
        f'}});}}'
        f'var osa=Element.prototype.setAttribute;'
        f'Element.prototype.setAttribute=function(n,v){{'
        f'if(typeof n==="string"&&/^(src|href|action|poster|data-src|data-href)$/i.test(n)&&typeof v==="string"){{v=rw(v);}}'
        f'return osa.call(this,n,v);'
        f'}};'
        f'function pp(pr,k){{if(!pr)return;var d=Object.getOwnPropertyDescriptor(pr,k);if(!d||!d.set||!d.configurable)return;'
        f'Object.defineProperty(pr,k,{{configurable:true,enumerable:d.enumerable,get:d.get,set:function(v){{return d.set.call(this,rw(v));}}}});}}'
        f'if(window.HTMLScriptElement)pp(HTMLScriptElement.prototype,"src");'
        f'if(window.HTMLImageElement)pp(HTMLImageElement.prototype,"src");'
        f'if(window.HTMLLinkElement)pp(HTMLLinkElement.prototype,"href");'
        f'if(window.HTMLAnchorElement)pp(HTMLAnchorElement.prototype,"href");'
        f'if(window.HTMLFormElement)pp(HTMLFormElement.prototype,"action");'
        f'if(window.HTMLIFrameElement)pp(HTMLIFrameElement.prototype,"src");'
        f'if(window.HTMLSourceElement)pp(HTMLSourceElement.prototype,"src");'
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
    txt = re.sub(r"[_\s'’`\-]+", " ", txt).strip()
    return txt


def _find_static_roots(service_dir: str, root_directory: str = "./") -> list[str]:
    roots = []
    clean_root = (root_directory or "./").strip().strip("/")
    if clean_root and clean_root != ".":
        custom_root = os.path.realpath(os.path.join(service_dir, clean_root))
        if custom_root.startswith(os.path.realpath(service_dir) + os.sep) and os.path.isdir(custom_root):
            roots.append(custom_root)
    roots.append(service_dir)
    for folder in ("pdfs", "pdf", "assets/aistudio", "dist", "build", "public", "docs", "out", "www", "web", "src", "app", "static", "templates"):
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
    target_base = clean_rel.rsplit("/", 1)[-1]
    target_norm = _normalize_loose_name(target_base)
    target_stem, target_ext = os.path.splitext(target_norm)
    for walk_root, _, filenames in os.walk(real_base):
        for fname in filenames:
            if fname.lower() == target_base.lower():
                cand = os.path.realpath(os.path.join(walk_root, fname))
                if cand.startswith(real_base + os.sep):
                    return cand
            fnorm = _normalize_loose_name(fname)
            if fnorm == target_norm:
                cand = os.path.realpath(os.path.join(walk_root, fname))
                if cand.startswith(real_base + os.sep):
                    return cand
            if target_ext == ".pdf" and fnorm.endswith(".pdf"):
                fstem = os.path.splitext(fnorm)[0]
                if fstem == target_stem or (len(target_stem) >= 4 and fstem.startswith(target_stem + " ")):
                    cand = os.path.realpath(os.path.join(walk_root, fname))
                    if cand.startswith(real_base + os.sep):
                        return cand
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


def _serve_static_candidate(service_dir: str, subpath: str, script_name: str, root_directory: str = "./") -> Response | None:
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

        last_seg = clean_sub.rsplit("/", 1)[-1]
        if "." not in last_seg:
            for base in static_roots:
                idx = os.path.join(base, "index.html")
                if os.path.isfile(idx):
                    return _build_static_response(idx, script_name)
        return None

    root_index_path = os.path.join(real_root, "index.html")
    if os.path.isfile(root_index_path):
        try:
            with open(root_index_path, "r", encoding="utf-8", errors="ignore") as rf:
                head_snippet = rf.read(8192)
            if re.search(r"/src/(main|index)\.(tsx|ts|jsx)", head_snippet):
                for built_rel in ("dist/index.html", "build/index.html", "out/index.html"):
                    built_path = os.path.join(real_root, built_rel)
                    if os.path.isfile(built_path):
                        return _build_static_response(built_path, script_name)
        except OSError:
            pass

    for html_rel in (
        "index.html",
        "home.html",
        "app.html",
        "docs/index.html",
        "dist/index.html",
        "build/index.html",
        "public/index.html",
        "out/index.html",
        "www/index.html",
        "web/index.html",
        "src/index.html",
        "templates/index.html",
    ):
        html_path = os.path.join(real_root, html_rel)
        if os.path.isfile(html_path):
            return _build_static_response(html_path, script_name)

    # Fallback: check 1-level subfolders or single root .html file
    try:
        entries = sorted(os.listdir(real_root))
    except OSError:
        entries = []
    for entry in entries:
        sub_idx = os.path.join(real_root, entry, "index.html")
        if os.path.isfile(sub_idx):
            return _build_static_response(sub_idx, script_name)
    root_htmls = [e for e in entries if e.lower().endswith(".html") and os.path.isfile(os.path.join(real_root, e))]
    if len(root_htmls) == 1:
        return _build_static_response(os.path.join(real_root, root_htmls[0]), script_name)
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
    effective_dir = os.path.join(service_dir, clean_root) if (clean_root and clean_root != "." and os.path.isdir(os.path.join(service_dir, clean_root))) else service_dir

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
        if isinstance(wsgi_app, Flask) and script_name:
            wsgi_app.config["SESSION_COOKIE_PATH"] = f"{script_name.rstrip('/')}/"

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
        added_paths = []
        for p in (entry_dir, service_dir):
            if p not in sys.path:
                sys.path.insert(0, p)
                added_paths.append(p)
        try:
            with _temporary_cwd(entry_dir), _temporary_env(env_overrides):
                result_iter = wsgi_app(sub_environ, start_response)
                try:
                    for chunk in result_iter:
                        if chunk:
                            body_chunks.append(chunk)
                finally:
                    if hasattr(result_iter, "close"):
                        result_iter.close()
        except Exception:
            static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir)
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

        if status_code in (404, 405, 500):
            static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir)
            if static_resp is not None:
                return static_resp

        resp_headers = []
        is_html_resp = False
        is_css_resp = False
        is_js_resp = False
        for k, v in captured.get("headers", []):
            low_k = k.lower()
            if low_k in ("content-length", "transfer-encoding"):
                continue
            if low_k == "content-type":
                low_v = v.lower()
                if "text/html" in low_v:
                    is_html_resp = True
                elif "text/css" in low_v:
                    is_css_resp = True
                elif "javascript" in low_v:
                    is_js_resp = True
            if low_k == "location" and script_name and v.startswith("/") and not v.startswith("//"):
                prefix = script_name.rstrip("/")
                if v != prefix and not v.startswith(prefix + "/"):
                    v = f"{prefix}{v}"
            resp_headers.append((k, v))

        if script_name:
            if is_html_resp:
                raw_body = _inject_subpath_support(raw_body, script_name)
            elif is_css_resp:
                raw_body = _rewrite_css_subpath(raw_body, script_name)
            elif is_js_resp:
                raw_body = _rewrite_js_subpath(raw_body, script_name)

        return Response(raw_body, status=status_code, headers=resp_headers)

    static_resp = _serve_static_candidate(service_dir, subpath, script_name, root_directory=root_dir)
    if static_resp is not None:
        return static_resp

    files = list_service_files(service_dir)
    main_source = ""
    if entry_rel:
        entry_full = os.path.join(service_dir, entry_rel)
        if os.path.isfile(entry_full):
            with open(entry_full, "r", encoding="utf-8", errors="ignore") as f:
                main_source = f.read(32768)

    fallback_html = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>{{ name }} - Live 24h/24</title>
  <style>
    body { font-family: "Segoe UI", Roboto, sans-serif; margin: 0; padding: 24px; background: #f8fafc; color: #0f172a; }
    .card { max-width: 900px; margin: 0 auto; background: #ffffff; border: 1px solid #cbd5e1; border-radius: 12px; padding: 24px; box-shadow: 0 8px 24px rgba(0,0,0,0.06); }
    .badge { display: inline-block; padding: 4px 10px; border-radius: 999px; font-size: 12px; font-weight: 700; background: #dcfce7; color: #166534; }
    pre { background: #0f172a; color: #e2e8f0; padding: 14px; border-radius: 8px; overflow: auto; font-size: 13px; }
    ul { columns: 2; gap: 16px; font-family: monospace; font-size: 13px; }
  </style>
</head>
<body>
  <div class="card">
    <span class="badge">Free · 24h/24 Active</span>
    <h1 style="margin: 10px 0 4px 0;">{{ name }}</h1>
    <p style="margin: 0 0 14px 0; color: #475569;">Domain: <strong>{{ service_url }}</strong> · Repo: {{ repo_url }}</p>
    {% if load_error %}
      <p style="padding: 10px 12px; background: #fef2f2; border: 1px solid #fecaca; border-radius: 8px; color: #991b1b;">
        Entry file status ({{ entry_rel or 'main.py' }}): {{ load_error }}
      </p>
    {% endif %}
    {% if main_source %}
      <h3>{{ entry_rel }}</h3>
      <pre>{{ main_source }}</pre>
    {% endif %}
    <h3>Loaded Repository Files ({{ files|length }})</h3>
    <ul>
      {% for f in files %}
        <li><a href="{{ base_prefix }}{{ f }}">{{ f }}</a></li>
      {% endfor %}
    </ul>
  </div>
</body>
</html>"""
    return render_template_string(
        fallback_html,
        name=svc["name"],
        service_url=svc.get("service_url") or f"https://{slug}.com",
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
            """
            SELECT id, user_email, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE kind = 'web_service' AND lower(name) = ?
            ORDER BY id DESC
            LIMIT 1
            """,
            (clean_slug,),
        ).fetchone()
        if row:
            return dict(row)
        rows = conn.execute(
            """
            SELECT id, user_email, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE kind = 'web_service'
            ORDER BY id DESC
            """
        ).fetchall()
    for r in rows:
        domains = normalize_custom_domains(r["custom_domain"] or "", r["name"] or "")
        for d in domains:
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
        rows = conn.execute(
            """
            SELECT id, user_email, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE kind = 'web_service'
            ORDER BY id DESC
            """
        ).fetchall()

    services = [dict(r) for r in rows]

    # 1. Exact match in custom_domain list or service_url host
    for svc in services:
        domains = normalize_custom_domains(svc.get("custom_domain") or "", svc.get("name") or "")
        svc_url_host = normalize_domain_token(svc.get("service_url") or "")
        if svc_url_host and svc_url_host not in domains:
            domains.append(svc_url_host)
        for d in domains:
            d_no_www = d[4:] if d.startswith("www.") else d
            if clean_host == d or no_www == d_no_www:
                return svc

    # 2. Zero-config .localhost alias (e.g. verjolink.localhost or verjofreelink.localhost)
    if no_www.endswith(".localhost"):
        sub = no_www[:-len(".localhost")]
        if sub:
            for svc in services:
                if slugify_service_name(svc.get("name") or "") == sub:
                    return svc
                domains = normalize_custom_domains(svc.get("custom_domain") or "", svc.get("name") or "")
                for d in domains:
                    d_base = (d[4:] if d.startswith("www.") else d).split(".")[0]
                    if d_base == sub:
                        return svc

    # 3. Fallback: match <slug>.<any_tld> to service name
    if allow_slug_fallback and "." in no_www:
        base_label = no_www.rsplit(".", 1)[0]
        if base_label:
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
        headers = {"User-Agent": "Tanjona-Flask-Deployer/1.0", "Accept": "application/vnd.github+json"}
        gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
        if gh_token:
            headers["Authorization"] = f"Bearer {gh_token}"
        req = urllib.request.Request(api_url, headers=headers)
        with urllib.request.urlopen(req, timeout=8) as resp:
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
            return (payload.get("sha") or "")[:40]
    except Exception:
        return ""


def run_render_style_deploy_pipeline(
    project_id: int,
    svc_dict: dict,
    trigger_type: str = "Initial deploy",
    clear_cache: bool = False,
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

    file_count, used_branch, logs = fetch_github_repo_files(repo_url, branch, service_dir)
    commit_sha = fetch_github_latest_commit(repo_url, used_branch)
    if commit_sha:
        logs.append(f"[{time.strftime('%H:%M:%S')}] Commit: {commit_sha[:7]} ({used_branch})")

    clean_root = root_dir.strip("/")
    effective_dir = (
        os.path.join(service_dir, clean_root)
        if (clean_root and clean_root != "." and os.path.isdir(os.path.join(service_dir, clean_root)))
        else service_dir
    )
    entry_rel, _ = find_entry_file(effective_dir, start_cmd)
    detected_language = language
    if language == "Auto":
        detected_language = "Python 3" if entry_rel else "Static HTML"

    status = "Live"
    req_txt = os.path.join(effective_dir, "requirements.txt")
    if (
        detected_language == "Python 3"
        and os.path.isfile(req_txt)
        and build_cmd
        and "pip install" in build_cmd
        and os.environ.get("ENABLE_REAL_BUILD", "1") == "1"
    ):
        venv_dir = os.path.join(service_dir, ".venv")
        if clear_cache:
            _safe_rmtree(venv_dir)
        try:
            if not os.path.isdir(venv_dir):
                logs.append(f"[{time.strftime('%H:%M:%S')}] Creating Python virtualenv...")
                subprocess.run([sys.executable, "-m", "venv", venv_dir], check=True, timeout=60, capture_output=True)
            pip_bin = os.path.join(venv_dir, "Scripts" if os.name == "nt" else "bin", "pip")
            if os.path.isfile(pip_bin):
                logs.append(f"[{time.strftime('%H:%M:%S')}] Running Build Command: {build_cmd}")
                proc = subprocess.run(
                    [pip_bin, "install", "-r", req_txt, "--disable-pip-version-check"],
                    cwd=effective_dir,
                    timeout=180,
                    capture_output=True,
                    text=True,
                )
                if proc.returncode != 0:
                    logs.append(f"[{time.strftime('%H:%M:%S')}] Build warning: {(proc.stderr or proc.stdout or '')[:400]}")
                else:
                    logs.append(f"[{time.strftime('%H:%M:%S')}] Dependencies installed cleanly.")
        except Exception as build_err:
            logs.append(f"[{time.strftime('%H:%M:%S')}] Build skipped/fallback: {build_err}")
    else:
        logs.append(f"[{time.strftime('%H:%M:%S')}] Build Command: {build_cmd or 'Static asset bundle'}")

    logs.append(f"[{time.strftime('%H:%M:%S')}] Root Directory: {root_dir}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Start Command: {start_cmd}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Entry File: {entry_rel or 'index.html (Static Root)'}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Instance Type: Free (24h/24 Always On) · Auto-Deploy: {svc_dict.get('auto_deploy') or 'Yes'}")
    logs.append(f"[{time.strftime('%H:%M:%S')}] Primary URL: https://{domains[0]} (no .onrender.com) | Local Route: /{name}/")

    duration = round(time.time() - t0, 2)
    logs.append(f"[{time.strftime('%H:%M:%S')}] {status} in {duration}s")
    full_log = "\n".join(logs)

    with get_db() as conn:
        conn.execute(
            """
            INSERT INTO deploy_history (project_id, commit_sha, branch, status, trigger_type, duration_sec, log)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (project_id, commit_sha, used_branch, status, trigger_type, duration, full_log),
        )
        conn.commit()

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
        if not item.get("service_url"):
            item["service_url"] = f"https://{domains[0]}"
        item["custom_path"] = f"/custom/{domains[0]}/"
        item["live_path"] = f"/live/{slug}/"
        item["root_live_path"] = f"/{slug}/"
        item["file_count"] = len(list_service_files(get_service_dir(item["id"])))
    return item


def _collect_keepalive_targets() -> list[str]:
    port = (os.environ.get("PORT") or "5000").strip()
    targets: list[str] = []

    for env_key in (
        "APP_PUBLIC_URL",
        "KEEPALIVE_URL",
        "RENDER_EXTERNAL_URL",
        "APP_URL",
    ):
        val = (os.environ.get(env_key) or "").strip().rstrip("/")
        if val.startswith(("http://", "https://")):
            targets.append(f"{val}/health")

    for domain_env in ("RENDER_EXTERNAL_HOSTNAME", "RAILWAY_PUBLIC_DOMAIN", "KOYEB_PUBLIC_DOMAIN"):
        dom = (os.environ.get(domain_env) or "").strip().strip("/")
        if dom:
            targets.append(f"https://{dom}/health")

    try:
        with get_db() as conn:
            row = conn.execute("SELECT value FROM app_meta WHERE key = 'public_origins'").fetchone()
            if row and row["value"]:
                for origin in json.loads(row["value"]):
                    if isinstance(origin, str) and origin.startswith(("http://", "https://")):
                        targets.append(f"{origin.rstrip('/')}/health")
    except Exception:
        pass

    fly_app = (os.environ.get("FLY_APP_NAME") or "").strip()
    if fly_app:
        targets.append(f"https://{fly_app}.fly.dev/health")

    with _KEEPALIVE_LOCK:
        for origin in sorted(_OBSERVED_PUBLIC_ORIGINS):
            targets.append(f"{origin.rstrip('/')}/health")

    targets.append(f"http://127.0.0.1:{port}/health")

    deduped: list[str] = []
    seen = set()
    for url in targets:
        if url not in seen:
            seen.add(url)
            deduped.append(url)
    return deduped


def _warm_active_services() -> None:
    try:
        with get_db() as conn:
            rows = conn.execute(
                """
                SELECT id, name, kind, repo_url, provider, service_url, custom_domain, language,
                       branch, region, build_command, start_command, instance_type, env_vars_json,
                       deploy_log, root_directory, health_check_path, auto_deploy, service_status,
                       last_commit_sha, build_duration_sec, created_at
                FROM projects
                WHERE kind = 'web_service' AND COALESCE(service_status, 'Live') != 'Suspended'
                """
            ).fetchall()
    except Exception:
        return

    for row in rows:
        svc = dict(row)
        try:
            service_dir = get_service_dir(svc["id"])
            if not os.path.isdir(service_dir) or not list_service_files(service_dir):
                if svc.get("repo_url"):
                    fetch_github_repo_files(svc["repo_url"], svc.get("branch") or "main", service_dir)
                if not os.path.isdir(service_dir) or not list_service_files(service_dir):
                    continue
            language = (svc.get("language") or "Auto").strip()
            if language != "Static HTML":
                root_dir = (svc.get("root_directory") or "./").strip()
                clean_root = root_dir.strip("/")
                eff = os.path.join(service_dir, clean_root) if (clean_root and clean_root != "." and os.path.isdir(os.path.join(service_dir, clean_root))) else service_dir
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
                            req = urllib.request.Request(
                                target_url,
                                headers={"User-Agent": "Tanjona-Forever-KeepAlive/2.0"},
                            )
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
    secret_bytes = (
        app.secret_key.encode("utf-8")
        if isinstance(app.secret_key, str)
        else bytes(app.secret_key)
    )
    return hmac.new(secret_bytes, f"{email}:{code}".encode("utf-8"), hashlib.sha256).hexdigest()


def load_local_env() -> None:
    candidate_dirs = [BASE_DIR]
    cwd = os.getcwd()
    if cwd != BASE_DIR:
        candidate_dirs.append(cwd)

    for folder in candidate_dirs:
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
                        key = key.strip()
                        value = value.strip()
                        if len(value) >= 2 and value[0] == value[-1] and v_quote(value):
                            value = value[1:-1]
                        if key and not os.environ.get(key):
                            os.environ[key] = value
                return
            except OSError:
                continue


def v_quote(value: str) -> bool:
    return len(value) >= 2 and value[0] == value[-1] and value[0] in ("'", '"')


def _send_via_https_email_api(recipient_email: str, username: str, code: str, html_body: str, text_body: str) -> bool:
    resend_key = (os.environ.get("RESEND_API_KEY") or "").strip()
    if resend_key:
        from_addr = (os.environ.get("RESEND_FROM") or os.environ.get("SMTP_FROM") or "Tanjona <onboarding@resend.dev>").strip()
        payload = json.dumps({
            "from": from_addr,
            "to": [recipient_email],
            "subject": "Tanjona - Your Email Confirmation Code",
            "html": html_body,
            "text": text_body,
        }).encode("utf-8")
        req = urllib.request.Request(
            "https://api.resend.com/emails",
            data=payload,
            headers={
                "Authorization": f"Bearer {resend_key}",
                "Content-Type": "application/json",
                "User-Agent": "Tanjona-Mailer/1.0",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=12) as resp:
            if 200 <= resp.status < 300:
                return True

    brevo_key = (os.environ.get("BREVO_API_KEY") or "").strip()
    if brevo_key:
        sender_email = (os.environ.get("SMTP_FROM") or os.environ.get("SMTP_USER") or "noreply@tanjona.app").strip()
        payload = json.dumps({
            "sender": {"name": "Tanjona", "email": sender_email},
            "to": [{"email": recipient_email, "name": username}],
            "subject": "Tanjona - Your Email Confirmation Code",
            "htmlContent": html_body,
            "textContent": text_body,
        }).encode("utf-8")
        req = urllib.request.Request(
            "https://api.brevo.com/v3/smtp/email",
            data=payload,
            headers={
                "api-key": brevo_key,
                "Content-Type": "application/json",
                "User-Agent": "Tanjona-Mailer/1.0",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=12) as resp:
            if 200 <= resp.status < 300:
                return True

    return False


def send_confirmation_email(recipient_email: str, username: str, code: str) -> None:
    load_local_env()

    safe_username = html.escape(username)
    text_body = (
        f"Hello {username},\n\n"
        f"Thank you for signing up for Tanjona.\n"
        f"Your 6-digit email confirmation code is: {code}\n\n"
        f"Enter this code on the Verify Email screen to complete your registration and proceed to Log in.\n"
        f"This code will expire in 10 minutes.\n\n"
        f"If you did not request this, you can safely ignore this email.\n"
    )
    html_body = f"""\
<!DOCTYPE html>
<html lang="en">
  <body style="font-family: Arial, sans-serif; background-color: #f8fafc; padding: 24px; color: #0f172a;">
    <div style="max-width: 480px; margin: 0 auto; background: #ffffff; border: 1px solid #e2e8f0; border-radius: 12px; padding: 24px;">
      <h2 style="margin-top: 0; color: #0f172a;">Verify your Tanjona email</h2>
      <p>Hello <strong>{safe_username}</strong>,</p>
      <p>Thank you for signing up for Tanjona. Please use the confirmation code below to complete your registration:</p>
      <div style="margin: 20px 0; padding: 14px; text-align: center; background: #f1f5f9; border-radius: 8px; font-size: 28px; font-weight: 700; letter-spacing: 8px; color: #0f172a;">
        {code}
      </div>
      <p style="font-size: 13px; color: #475569;">This code expires in 10 minutes. Once verified, you will proceed directly to Log in.</p>
    </div>
  </body>
</html>
"""

    try:
        if _send_via_https_email_api(recipient_email, username, code, html_body, text_body):
            return
    except Exception:
        pass

    smtp_host = (os.environ.get("SMTP_HOST") or "smtp.gmail.com").strip()
    port_raw = (os.environ.get("SMTP_PORT") or "").strip()
    smtp_user = (os.environ.get("SMTP_USER") or "").strip()
    smtp_pass = os.environ.get("SMTP_PASS") or ""
    if "gmail.com" in smtp_host.lower():
        smtp_pass = smtp_pass.replace(" ", "")
    smtp_from = (os.environ.get("SMTP_FROM") or smtp_user).strip()

    if not smtp_user or not smtp_pass:
        raise RuntimeError(
            "Email service is not configured. Set SMTP_USER and SMTP_PASS (or RESEND_API_KEY) in environment variables."
        )

    from_header = smtp_from if "<" in smtp_from else f"Tanjona <{smtp_from}>"
    domain = smtp_from.split("@")[-1] if "@" in smtp_from else None

    msg = EmailMessage()
    msg["Subject"] = "Tanjona - Your Email Confirmation Code"
    msg["From"] = from_header
    msg["To"] = recipient_email
    msg["Reply-To"] = smtp_from
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid(domain=domain)
    msg.set_content(text_body)
    msg.add_alternative(html_body, subtype="html")

    tls_ctx = ssl.create_default_context()
    ports_to_try = [int(port_raw)] if port_raw.isdigit() else [587, 465]
    last_conn_error = None

    hosts_to_try = [smtp_host]
    try:
        ipv4_infos = socket.getaddrinfo(smtp_host, ports_to_try[0], socket.AF_INET, socket.SOCK_STREAM)
        if ipv4_infos and ipv4_infos[0][4][0] not in hosts_to_try:
            hosts_to_try.append(ipv4_infos[0][4][0])
    except OSError:
        pass

    for port in ports_to_try:
        for connect_host in hosts_to_try:
            try:
                if port == 465:
                    with smtplib.SMTP_SSL(connect_host, port, timeout=10, context=tls_ctx) as server:
                        server.login(smtp_user, smtp_pass)
                        refused = server.send_message(msg)
                else:
                    with smtplib.SMTP(connect_host, port, timeout=10) as server:
                        server.ehlo()
                        server.starttls(context=tls_ctx)
                        server.ehlo()
                        server.login(smtp_user, smtp_pass)
                        refused = server.send_message(msg)
                if refused:
                    raise RuntimeError(
                        f"The mail server rejected the recipient address ({recipient_email})."
                    )
                return
            except smtplib.SMTPAuthenticationError as auth_err:
                raise RuntimeError(
                    "SMTP login failed. For Gmail, enable 2-Step Verification and use a 16-character App Password in SMTP_PASS."
                ) from auth_err
            except smtplib.SMTPRecipientsRefused as rcpt_err:
                raise RuntimeError(
                    f"Recipient email address was refused by the server: {recipient_email}"
                ) from rcpt_err
            except (OSError, smtplib.SMTPException) as conn_err:
                last_conn_error = conn_err
                continue

    raise RuntimeError(
        f"Could not connect to mail server {smtp_host} ({last_conn_error})."
    )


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
            origin_url = f"{proto}://{raw_host.strip()}"
            is_new_origin = False
            with _KEEPALIVE_LOCK:
                if origin_url not in _OBSERVED_PUBLIC_ORIGINS and len(_OBSERVED_PUBLIC_ORIGINS) < 32:
                    _OBSERVED_PUBLIC_ORIGINS.add(origin_url)
                    is_new_origin = True
            if is_new_origin:
                try:
                    with get_db() as conn:
                        conn.execute(
                            """
                            INSERT INTO app_meta (key, value) VALUES ('public_origins', ?)
                            ON CONFLICT(key) DO UPDATE SET value = excluded.value
                            """,
                            (json.dumps(sorted(_OBSERVED_PUBLIC_ORIGINS)),),
                        )
                        conn.commit()
                except Exception:
                    pass

    primary_host = normalize_domain_token(os.environ.get("PRIMARY_HOST") or "")
    render_host = normalize_domain_token(os.environ.get("RENDER_EXTERNAL_HOSTNAME") or "")
    if not host or host in ("localhost", "127.0.0.1", "0.0.0.0") or host in (primary_host, render_host):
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
        "mode": "24h/24 Forever",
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


def _render_tanjona_page(forced_page: int | None = None, forced_tab: str = "project"):
    current_user = session.get("user_email") or ""
    current_name = session.get("user_name") or ""
    if forced_page is not None:
        if forced_page == 3 and not current_user:
            initial_page = 0
        else:
            initial_page = forced_page
    else:
        initial_page = 3 if current_user else 0
    header_initial = current_user[0].upper() if current_user else "?"
    return render_template_string(
        INDEX_HTML,
        initial_page=initial_page,
        initial_tab=forced_tab,
        user_email=current_user,
        raw_username=current_name,
        header_initial=header_initial,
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


@app.route("/live/<slug>", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/live/<slug>/", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/live/<slug>/<path:subpath>", methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
def live_service(slug: str, subpath: str):
    if request.path == f"/live/{slug}" and request.method in ("GET", "HEAD"):
        qs = request.query_string.decode("utf-8", errors="ignore")
        target = f"/live/{slug}/" + (f"?{qs}" if qs else "")
        return redirect(target, code=302)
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
        target = f"/custom/{domain}/" + (f"?{qs}" if qs else "")
        return redirect(target, code=302)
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
    headers = {
        "User-Agent": "Tanjona-Flask-Deployer/1.0",
        "Accept": "application/vnd.github+json",
    }
    gh_token = (os.environ.get("GITHUB_TOKEN") or "").strip()
    if gh_token:
        headers["Authorization"] = f"Bearer {gh_token}"

    try:
        req = urllib.request.Request(api_url, headers=headers)
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
        repos = [
            {
                "full_name": item.get("full_name") or "",
                "html_url": item.get("html_url") or "",
                "description": item.get("description") or "",
                "default_branch": item.get("default_branch") or "main",
            }
            for item in (payload.get("items") or [])
            if item.get("html_url")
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
        return jsonify({
            "ok": False,
            "error": "Password must be at least 5 characters long with at least 4 letters and 1 digit.",
        }), 400

    with get_db() as conn:
        existing = conn.execute("SELECT id FROM users WHERE email = ?", (email,)).fetchone()
    if existing:
        return jsonify({"ok": False, "error": "An account with this email already exists."}), 409

    code = generate_confirmation_code()
    delivery_mode = "email"
    fallback_reason = ""
    try:
        send_confirmation_email(email, username, code)
    except Exception as err:
        if os.environ.get("STRICT_SMTP") == "1":
            return jsonify({"ok": False, "error": f"Unable to send the confirmation email: {err}"}), 500
        delivery_mode = "fallback"
        fallback_reason = str(err)

    with get_db() as conn:
        conn.execute(
            """
            INSERT INTO pending_signups (email, username, password_hash, code_hash, expires_at, attempts)
            VALUES (?, ?, ?, ?, ?, 0)
            ON CONFLICT(email) DO UPDATE SET
                username = excluded.username,
                password_hash = excluded.password_hash,
                code_hash = excluded.code_hash,
                expires_at = excluded.expires_at,
                attempts = 0
            """,
            (
                email,
                username,
                generate_password_hash(password),
                hash_confirmation_code(email, code),
                time.time() + 600,
            ),
        )
        conn.commit()

    resp_payload = {"ok": True, "email": email, "target_index": 2, "delivery_mode": delivery_mode}
    if delivery_mode == "fallback":
        resp_payload["fallback_code"] = code
        resp_payload["fallback_reason"] = fallback_reason
    return jsonify(resp_payload), 200


@app.route("/api/verify-code", methods=["POST"])
def api_verify_code():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()
    code = (data.get("code") or "").strip()

    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
        return jsonify({"ok": False, "error": "Missing or invalid email address."}), 400
    if not re.match(r"^\d{6}$", code):
        return jsonify({"ok": False, "error": "Please enter the 6-digit confirmation code."}), 400

    with get_db() as conn:
        pending = conn.execute(
            "SELECT email, username, password_hash, code_hash, expires_at, attempts FROM pending_signups WHERE email = ?",
            (email,),
        ).fetchone()

        if not pending:
            return jsonify({"ok": False, "error": "No pending sign-up found for this email. Please sign up first."}), 400

        if time.time() > pending["expires_at"]:
            return jsonify({"ok": False, "error": "Your confirmation code has expired. Please request a new one."}), 400

        if pending["attempts"] >= 5:
            return jsonify({"ok": False, "error": "Too many incorrect attempts. Please click Resend code to receive a new code."}), 429

        if not secrets.compare_digest(hash_confirmation_code(email, code), pending["code_hash"]):
            conn.execute("UPDATE pending_signups SET attempts = attempts + 1 WHERE email = ?", (email,))
            conn.commit()
            return jsonify({"ok": False, "error": "Invalid confirmation code. Please check your email and try again."}), 400

        try:
            conn.execute(
                "INSERT INTO users (username, email, password_hash) VALUES (?, ?, ?)",
                (pending["username"], pending["email"], pending["password_hash"]),
            )
            conn.execute("DELETE FROM pending_signups WHERE email = ?", (email,))
            conn.commit()
        except sqlite3.IntegrityError:
            conn.execute("DELETE FROM pending_signups WHERE email = ?", (email,))
            conn.commit()
            return jsonify({"ok": False, "error": "An account with this email already exists."}), 409

    return jsonify({
        "ok": True,
        "username": pending["username"],
        "email": pending["email"],
        "target_index": 0,
    }), 201


@app.route("/api/resend-code", methods=["POST"])
def api_resend_code():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()

    with get_db() as conn:
        pending = conn.execute(
            "SELECT email, username FROM pending_signups WHERE email = ?",
            (email,),
        ).fetchone()

    if not pending:
        return jsonify({"ok": False, "error": "No pending sign-up found. Please sign up again."}), 400

    new_code = generate_confirmation_code()
    delivery_mode = "email"
    fallback_reason = ""
    try:
        send_confirmation_email(pending["email"], pending["username"], new_code)
    except Exception as err:
        if os.environ.get("STRICT_SMTP") == "1":
            return jsonify({"ok": False, "error": f"Failed to resend confirmation email: {err}"}), 500
        delivery_mode = "fallback"
        fallback_reason = str(err)

    with get_db() as conn:
        conn.execute(
            "UPDATE pending_signups SET code_hash = ?, expires_at = ?, attempts = 0 WHERE email = ?",
            (hash_confirmation_code(pending["email"], new_code), time.time() + 600, pending["email"]),
        )
        conn.commit()

    resp_payload = {"ok": True, "email": pending["email"], "delivery_mode": delivery_mode}
    if delivery_mode == "fallback":
        resp_payload["fallback_code"] = new_code
        resp_payload["fallback_reason"] = fallback_reason
    return jsonify(resp_payload), 200


@app.route("/api/login", methods=["POST"])
def api_login():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()
    password = data.get("password") or ""

    if not email or not password:
        return jsonify({"ok": False, "error": "Please fill in both your email and password."}), 400
    if not is_valid_password(password):
        return jsonify({
            "ok": False,
            "error": "Password must be at least 5 characters long with at least 4 letters and 1 digit.",
        }), 400

    with get_db() as conn:
        user = conn.execute(
            "SELECT id, username, email, password_hash FROM users WHERE email = ?",
            (email,),
        ).fetchone()

    if not user or not check_password_hash(user["password_hash"], password):
        return jsonify({"ok": False, "error": "Incorrect email or password."}), 401

    session["user_email"] = user["email"]
    session["user_name"] = user["username"] or ""
    return jsonify({
        "ok": True,
        "username": user["username"] or "",
        "email": user["email"],
        "target_index": 3,
    }), 200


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
            rows = conn.execute(
                """
                SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                       language, branch, region, build_command, start_command, instance_type,
                       env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                       service_status, last_commit_sha, build_duration_sec, created_at
                FROM projects
                WHERE user_email = ?
                ORDER BY id DESC
                """,
                (user_email,),
            ).fetchall()
        return jsonify({"ok": True, "projects": [serialize_project_row(r) for r in rows]}), 200

    data = request.get_json(silent=True) or {}
    kind = "web_service" if data.get("kind") == "web_service" else "project"
    repo_url = (data.get("repo_url") or "").strip()
    if re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", repo_url):
        repo_url = f"https://github.com/{repo_url}"
    provider = (data.get("provider") or "").strip()[:40]
    name = (data.get("name") or "").strip()

    service_url = ""
    custom_domain_str = ""
    language = "Auto"
    branch = "main"
    region = "Oregon"
    build_command = ""
    start_command = ""
    instance_type = "Free"
    env_vars_json = "[]"
    deploy_log = ""
    root_directory = "./"
    health_check_path = "/"
    auto_deploy = "Yes"

    if kind == "web_service":
        if not repo_url:
            return jsonify({"ok": False, "error": "Please enter a repository URL."}), 400
        parsed = urlparse(repo_url)
        if parsed.scheme not in ("http", "https") or not parsed.netloc or len(repo_url) > 255:
            return jsonify({"ok": False, "error": "Please enter a valid http(s) repository URL."}), 400

        if name:
            name, explicit_dom = parse_service_name_and_domain(name)
        else:
            name = extract_repo_name(repo_url)
            explicit_dom = None
        raw_dom_input = (data.get("custom_domain") or "").strip() or (explicit_dom or "")
        domains = normalize_custom_domains(raw_dom_input, name)
        custom_domain_str = ", ".join(domains)
        service_url = f"https://{domains[0]}"
        language = (data.get("language") or "Auto").strip()[:40] or "Auto"
        branch = (data.get("branch") or "main").strip()[:80] or "main"
        root_directory = (data.get("root_directory") or "./").strip()[:120] or "./"
        health_check_path = (data.get("health_check_path") or "/").strip()[:120] or "/"
        auto_deploy = "No" if str(data.get("auto_deploy") or "Yes").strip().lower() == "no" else "Yes"
        region = (data.get("region") or "Oregon").strip()[:40] or "Oregon"
        build_command = (data.get("build_command") or "pip install -r requirements.txt").strip()[:200]
        start_command = (data.get("start_command") or "gunicorn main:app").strip()[:200]
        instance_type = "Free"

        raw_env_vars = data.get("env_vars")
        clean_env_vars = []
        if isinstance(raw_env_vars, list):
            for entry in raw_env_vars[:30]:
                if not isinstance(entry, dict):
                    continue
                k = str(entry.get("key") or "").strip()[:64]
                v = str(entry.get("value") or "")[:256]
                if k:
                    clean_env_vars.append({"key": k, "value": v})
        env_vars_json = json.dumps(clean_env_vars)
    else:
        if not name or len(name) > 80:
            return jsonify({"ok": False, "error": "Please enter a valid name (1 to 80 characters)."}), 400

    with get_db() as conn:
        cur = conn.execute(
            """
            INSERT INTO projects (
                user_email, name, kind, repo_url, provider, service_url, custom_domain,
                language, branch, region, build_command, start_command,
                instance_type, env_vars_json, deploy_log,
                root_directory, health_check_path, auto_deploy, service_status
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'Live')
            """,
            (
                user_email,
                name,
                kind,
                repo_url,
                provider,
                service_url,
                custom_domain_str,
                language,
                branch,
                region,
                build_command,
                start_command,
                instance_type,
                env_vars_json,
                deploy_log,
                root_directory,
                health_check_path,
                auto_deploy,
            ),
        )
        conn.commit()
        project_id = cur.lastrowid

    if kind == "web_service":
        svc_payload = {
            "id": project_id,
            "name": name,
            "repo_url": repo_url,
            "custom_domain": custom_domain_str,
            "language": language,
            "branch": branch,
            "root_directory": root_directory,
            "build_command": build_command,
            "start_command": start_command,
            "health_check_path": health_check_path,
            "auto_deploy": auto_deploy,
        }
        file_count, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
            project_id, svc_payload, trigger_type="Initial deploy", clear_cache=False
        )
        with get_db() as conn:
            conn.execute(
                "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ? WHERE id = ?",
                (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
            )
            conn.commit()

    with get_db() as conn:
        row = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE id = ?
            """,
            (project_id,),
        ).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(row)}), 201


@app.route("/api/projects/<int:project_id>/domain", methods=["PATCH"])
def api_update_project_domain(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404

    data = request.get_json(silent=True) or {}
    raw_domain = (data.get("custom_domain") or "").strip()
    domains = normalize_custom_domains(raw_domain, row["name"])
    if not domains:
        return jsonify({"ok": False, "error": "Please provide a valid custom domain (e.g. verjolink.com)."}), 400

    custom_domain_str = ", ".join(domains)
    service_url = f"https://{domains[0]}"

    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET custom_domain = ?, service_url = ? WHERE id = ?",
            (custom_domain_str, service_url, project_id),
        )
        conn.commit()
        updated = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE id = ?
            """,
            (project_id,),
        ).fetchone()

    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/domain-status", methods=["GET"])
def api_project_domain_status(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    with get_db() as conn:
        row = conn.execute(
            "SELECT id, name, custom_domain, service_url FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404

    domains = normalize_custom_domains(row["custom_domain"] or "", row["name"])
    primary_domain = domains[0]
    resolved_ip = ""
    local_ready = False
    dns_points_here = False
    try:
        resolved_ip = socket.gethostbyname(primary_domain)
        local_ready = resolved_ip in ("127.0.0.1", "::1", "0.0.0.0")
        server_host = normalize_domain_token(
            os.environ.get("RENDER_EXTERNAL_HOSTNAME") or os.environ.get("PRIMARY_HOST") or ""
        )
        if server_host:
            try:
                server_ip = socket.gethostbyname(server_host)
                dns_points_here = bool(resolved_ip and resolved_ip == server_ip)
            except OSError:
                dns_points_here = False
    except OSError:
        resolved_ip = ""

    port = os.environ.get("PORT", "5000")
    render_cname = os.environ.get("RENDER_EXTERNAL_HOSTNAME") or "free-fcis.onrender.com"
    setup_instructions = (
        f"# 1. DNS Public Gratuit (Cloudflare / Render Custom Domain):\n"
        f"#    CNAME {primary_domain} -> {render_cname}\n"
        f"#    (ou A record vers l'IP de votre VPS)\n\n"
        f"# 2. HTTPS Automatique (Caddyfile sur VPS):\n"
        f"{primary_domain}, www.{primary_domain} {{\n"
        f"    reverse_proxy 127.0.0.1:{port}\n"
        f"}}\n\n"
        f"# 3. Test local sur votre PC (fichier hosts):\n"
        f"127.0.0.1  {primary_domain}  www.{primary_domain}"
    )

    return jsonify({
        "ok": True,
        "primary_domain": primary_domain,
        "domains": domains,
        "local_ready": local_ready,
        "dns_points_here": dns_points_here,
        "public_ready": dns_points_here,
        "setup_instructions": setup_instructions,
    }), 200


@app.route("/api/projects/<int:project_id>/sync", methods=["POST"])
def api_sync_project(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404

    svc = dict(row)
    service_dir = get_service_dir(project_id)
    file_count, used_branch, logs = fetch_github_repo_files(
        svc["repo_url"], svc.get("branch") or "main", service_dir
    )
    entry_rel, _ = find_entry_file(service_dir, svc.get("start_command") or "gunicorn main:app")
    detected_language = svc.get("language") or "Auto"
    if detected_language == "Auto" or not entry_rel:
        detected_language = "Python 3" if entry_rel else "Static HTML"
    logs.append(f"[{time.strftime('%H:%M:%S')}] Sync complete. Entry: {entry_rel or 'index.html (Static Root)'} · 24h/24 Free")
    deploy_log = "\n".join(logs)

    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ? WHERE id = ?",
            (used_branch, detected_language, deploy_log, project_id),
        )
        conn.commit()
        updated = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects
            WHERE id = ?
            """,
            (project_id,),
        ).fetchone()

    return jsonify({"ok": True, "file_count": file_count, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/files", methods=["GET"])
def api_project_files(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    with get_db() as conn:
        row = conn.execute(
            "SELECT id, repo_url, branch FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404

    service_dir = get_service_dir(project_id)
    files = list_service_files(service_dir)
    return jsonify({"ok": True, "files": files}), 200


@app.route("/api/projects/<int:project_id>/file", methods=["GET"])
def api_project_file_content(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    rel_path = (request.args.get("path") or "").strip().lstrip("/\\")
    if not rel_path:
        return jsonify({"ok": False, "error": "Missing file path."}), 400

    with get_db() as conn:
        row = conn.execute(
            "SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404

    service_dir = os.path.realpath(get_service_dir(project_id))
    target_path = os.path.realpath(os.path.join(service_dir, rel_path))
    if not target_path.startswith(service_dir + os.sep) or not os.path.isfile(target_path):
        return jsonify({"ok": False, "error": "File not found."}), 404

    try:
        with open(target_path, "rb") as f:
            raw = f.read(512 * 1024)
        text = raw.decode("utf-8", errors="replace")
        return jsonify({"ok": True, "path": rel_path, "content": text}), 200
    except OSError as err:
        return jsonify({"ok": False, "error": str(err)}), 500


@app.route("/api/projects/<int:project_id>", methods=["DELETE"])
def api_delete_project(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401

    with get_db() as conn:
        cur = conn.execute(
            "DELETE FROM projects WHERE id = ? AND user_email = ?",
            (project_id, user_email),
        )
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
        owner = conn.execute(
            "SELECT id FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
        if not owner:
            return jsonify({"ok": False, "error": "Web service not found."}), 404
        rows = conn.execute(
            "SELECT id, commit_sha, branch, status, trigger_type, duration_sec, created_at FROM deploy_history WHERE project_id = ? ORDER BY id DESC LIMIT 20",
            (project_id,),
        ).fetchall()
    return jsonify({"ok": True, "deploys": [dict(r) for r in rows]}), 200


@app.route("/api/projects/<int:project_id>/redeploy", methods=["POST"])
def api_project_redeploy(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
    if not row:
        return jsonify({"ok": False, "error": "Web service not found."}), 404
    data = request.get_json(silent=True) or {}
    clear_cache = bool(data.get("clear_cache"))
    svc = dict(row)
    trigger = "Clear cache & deploy" if clear_cache else "Manual deploy"
    file_count, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, svc, trigger_type=trigger, clear_cache=clear_cache
    )
    with get_db() as conn:
        conn.execute(
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ?, service_status = 'Live' WHERE id = ?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
        updated = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects WHERE id = ?
            """,
            (project_id,),
        ).fetchone()
    return jsonify({"ok": True, "file_count": file_count, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/toggle-suspend", methods=["POST"])
def api_project_toggle_suspend(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute(
            "SELECT id, service_status FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
        if not row:
            return jsonify({"ok": False, "error": "Web service not found."}), 404
        new_status = "Live" if (row["service_status"] or "Live") == "Suspended" else "Suspended"
        conn.execute("UPDATE projects SET service_status = ? WHERE id = ?", (new_status, project_id))
        conn.commit()
        updated = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects WHERE id = ?
            """,
            (project_id,),
        ).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/projects/<int:project_id>/settings", methods=["PATCH"])
def api_project_update_settings(project_id: int):
    user_email = session.get("user_email")
    if not user_email:
        return jsonify({"ok": False, "error": "Authentication required."}), 401
    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE id = ? AND user_email = ? AND kind = 'web_service'",
            (project_id, user_email),
        ).fetchone()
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
    clean_env_vars = []
    if isinstance(raw_env_vars, list):
        for entry in raw_env_vars[:30]:
            if isinstance(entry, dict):
                k = str(entry.get("key") or "").strip()[:64]
                v = str(entry.get("value") or "")[:256]
                if k:
                    clean_env_vars.append({"key": k, "value": v})
    env_vars_json = json.dumps(clean_env_vars) if raw_env_vars is not None else row["env_vars_json"]

    svc_payload = dict(row)
    svc_payload.update({
        "branch": branch,
        "root_directory": root_dir,
        "build_command": build_cmd,
        "start_command": start_cmd,
        "health_check_path": health_path,
        "auto_deploy": auto_deploy,
    })
    _, used_branch, detected_language, commit_sha, duration, deploy_log = run_render_style_deploy_pipeline(
        project_id, svc_payload, trigger_type="Settings & Env update", clear_cache=False
    )
    _LOADED_APPS_CACHE.pop(get_service_dir(project_id), None)

    with get_db() as conn:
        conn.execute(
            """
            UPDATE projects
            SET branch = ?, root_directory = ?, build_command = ?, start_command = ?,
                health_check_path = ?, auto_deploy = ?, env_vars_json = ?,
                language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ?, service_status = 'Live'
            WHERE id = ?
            """,
            (
                used_branch, root_dir, build_cmd, start_cmd, health_path, auto_deploy,
                env_vars_json, detected_language, deploy_log, commit_sha, duration, project_id,
            ),
        )
        conn.commit()
        updated = conn.execute(
            """
            SELECT id, name, kind, repo_url, provider, service_url, custom_domain,
                   language, branch, region, build_command, start_command, instance_type,
                   env_vars_json, deploy_log, root_directory, health_check_path, auto_deploy,
                   service_status, last_commit_sha, build_duration_sec, created_at
            FROM projects WHERE id = ?
            """,
            (project_id,),
        ).fetchone()
    return jsonify({"ok": True, "project": serialize_project_row(updated)}), 200


@app.route("/api/webhooks/github/<int:project_id>", methods=["POST"])
def api_github_webhook(project_id: int):
    with get_db() as conn:
        row = conn.execute(
            "SELECT * FROM projects WHERE id = ? AND kind = 'web_service'",
            (project_id,),
        ).fetchone()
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
            "UPDATE projects SET branch = ?, language = ?, deploy_log = ?, last_commit_sha = ?, build_duration_sec = ? WHERE id = ?",
            (used_branch, detected_language, deploy_log, commit_sha, duration, project_id),
        )
        conn.commit()
    return jsonify({"ok": True, "commit": commit_sha}), 200


@app.route("/<slug>", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/<slug>/", defaults={"subpath": ""}, methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
@app.route("/<slug>/<path:subpath>", methods=["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"])
def root_slug_fallback(slug: str, subpath: str):
    reserved = {"api", "live", "custom", "health", "ping", "login", "signup", "verify", "workspace", "projects", "web-service", "deploys", "favicon.ico", "_aistudio-iframe.js"}
    if slug.lower() in reserved:
        return jsonify({"ok": False, "error": "Not found."}), 404
    svc = find_deployed_service_by_slug(slug) or find_deployed_service_by_host(slug, allow_slug_fallback=True)
    if not svc:
        return _render_tanjona_page(None, "project")
    if request.path == f"/{slug}" and request.method in ("GET", "HEAD"):
        qs = request.query_string.decode("utf-8", errors="ignore")
        target = f"/{slug}/" + (f"?{qs}" if qs else "")
        return redirect(target, code=302)
    return dispatch_deployed_service(svc, subpath, script_name=f"/{slug}")

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    debug_mode = os.environ.get("FLASK_DEBUG", "0") == "1"
    app.run(host="0.0.0.0", port=port, debug=debug_mode)
