#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ЖУК-БОТ для мессенджера MAX  (порт zuuk_bot.py v3.1)
=====================================================
Функционал и тексты сообщений сохранены полностью. Базы данных те же:
Users.csv, Sulki.csv, ex.csv, analytics.csv, bugs_list.json, mapping.json,
chats.csv, promos.csv, promo_claims.csv, spins.csv — формат CSV не менялся,
старые базы можно перенести как есть.

Что нужно:
    1) Бот MAX, прошедший модерацию, и его токен.
    2) В настройках бота: «Приватность» -> разрешить добавление в групповые чаты.
    3) В группе бот должен быть администратором с правами
       read_all_messages и write (иначе события из чата не приходят).

Установка:
    pip install pandas
Запуск:
    MAX_BOT_TOKEN=... python zuuk_max_bot.py

Переменные окружения: MAX_BOT_TOKEN (или BOT_TOKEN), ADMIN_ID (по умолчанию
100739874), ADMIN_CHAT_ID (по умолчанию 356794359), DATA_DIR, CHANNEL_URL,
CHANNEL_TITLE, MAX_API_BASE, MAX_SSL_VERIFY=0 (отключить проверку TLS с самого
старта), MAX_CA_BUNDLE=/путь/к/ca.pem (свой корневой сертификат, например
Минцифры), BOT_USERNAME (для ссылок до первого запроса /me).

Если корневого сертификата Минцифры нет, бот один раз предупреждает и
автоматически продолжает без проверки сертификата — иначе MAX недоступен.

Технические отличия от Telegram-версии (см. README_MAX.md):
    • long polling вместо webhook (как и раньше — один процесс, без сервера);
    • в личке /start показывает инструкцию, как добавить бота в группу
      (отдельного startgroup в MAX нет);
    • под каждым ответом игроку — inline-кнопки /bugs, /spin, /help;
    • упоминания оформлены жирным именем: в MAX нет tg://-упоминаний.
"""

import io
import os
import re
import csv
import sys
import json
import math
import html
import time
import uuid
import random
import asyncio
import logging
import zipfile
import mimetypes
import urllib.parse
import urllib.request
import urllib.error
import ssl
from datetime import datetime, timedelta, date
from collections import OrderedDict

import pandas as pd

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

# =====================================================================================
#                                   КОНФИГУРАЦИЯ
# =====================================================================================

BOT_TOKEN = os.environ.get("MAX_BOT_TOKEN") or os.environ.get("BOT_TOKEN")
API_BASE = os.environ.get("MAX_API_BASE", "https://platform-api2.max.ru").rstrip("/")
BOT_USERNAME = os.environ.get("BOT_USERNAME", "")
SSL_VERIFY = os.environ.get("MAX_SSL_VERIFY", "1") not in ("0", "false", "no")
CA_BUNDLE = os.environ.get("MAX_CA_BUNDLE") or None

YANDEX_TOKEN = "y0__wgBELWr7MIHGNuWAyCsvq7BGTDq4puDCH-DErd6M12ptPH6G-hTU0f8qayp"
ADMIN_ID = int(os.environ.get("ADMIN_ID", 100739874))
ADMIN_CHAT_ID = int(os.environ.get("ADMIN_CHAT_ID", 356794359))

DATA_DIR = os.environ.get("DATA_DIR", "/app/data")
try:
    os.makedirs(DATA_DIR, exist_ok=True)
except PermissionError:
    DATA_DIR = "data"
    os.makedirs(DATA_DIR, exist_ok=True)

BUGS_ARCHIVE_PATH = "Bugs.zip"
LOCAL_IMAGE_DIR = os.path.join(DATA_DIR, "bug_images")

USERS_FILE = os.path.join(DATA_DIR, "Users.csv")
SULKI_FILE = os.path.join(DATA_DIR, "Sulki.csv")
EX_FILE = os.path.join(DATA_DIR, "ex.csv")
BUGS_LIST_FILE = os.path.join(DATA_DIR, "bugs_list.json")
ANALYTICS_FILE = os.path.join(DATA_DIR, "analytics.csv")
MAPPING_FILE = os.path.join(DATA_DIR, "mapping.json")

CHATS_FILE = os.path.join(DATA_DIR, "chats.csv")
PROMOS_FILE = os.path.join(DATA_DIR, "promos.csv")
CLAIMS_FILE = os.path.join(DATA_DIR, "promo_claims.csv")
SPINS_FILE = os.path.join(DATA_DIR, "spins.csv")
REPORT_FILE = os.path.join(DATA_DIR, "full_analytics_report.txt")

COOLDOWN_HOURS = 12
SPIN_COOLDOWN_HOURS = 12
SPIN_RESET_CHANCE = 0.15

PROMO_WORKER_INTERVAL = 5
CHANNEL_URL = os.environ.get("CHANNEL_URL", "https://max.ru/zuukbotchanel")
CHANNEL_TITLE = os.environ.get("CHANNEL_TITLE", "@zuukbotchanel")

MAX_LIMIT = 4000          # жёсткий лимит текста сообщения MAX
MAX_TEXT = 3800           # с запасом, как в Telegram-версии

logging.basicConfig(format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
                    level=logging.INFO)
logger = logging.getLogger("zuuk_max_bot")

def _make_ssl_context():
    if not SSL_VERIFY:
        return ssl._create_unverified_context()
    if CA_BUNDLE:
        try:
            return ssl.create_default_context(cafile=CA_BUNDLE)
        except Exception as e:
            logger.warning("Не удалось загрузить MAX_CA_BUNDLE %s: %s", CA_BUNDLE, e)
    return ssl.create_default_context()

SSL_CTX = _make_ssl_context()
SSL_FALLBACK = False

# =====================================================================================
#                              МЕЛКИЕ УТИЛИТЫ
# =====================================================================================

def _now() -> datetime:
    return datetime.now()

def _now_iso() -> str:
    return _now().isoformat()

def parse_dt(value):
    if value is None:
        return None
    if isinstance(value, datetime):
        return value
    if isinstance(value, pd.Timestamp):
        try:
            return value.to_pydatetime()
        except Exception:
            return None
    s = str(value).strip()
    if not s or s.lower() in ("nan", "none", "nat", "null"):
        return None
    try:
        return datetime.fromisoformat(s.replace("Z", "+00:00")).replace(tzinfo=None)
    except Exception:
        pass
    try:
        dt = pd.to_datetime(s, errors="coerce")
        if pd.isna(dt):
            return None
        return dt.to_pydatetime().replace(tzinfo=None)
    except Exception:
        return None

def _num(value, default=0):
    try:
        if value is None:
            return default
        if isinstance(value, float) and math.isnan(value):
            return default
        s = str(value).strip()
        if not s or s.lower() in ("nan", "none", ""):
            return default
        return int(float(s))
    except Exception:
        return default

def esc(value) -> str:
    return html.escape(str(value if value is not None else ""))

def fmt_id(value) -> str:
    n = _num(value, None)
    return "—" if n is None else str(n)

def fmt_dt(value, fmt="%d.%m.%Y %H:%M") -> str:
    dt = parse_dt(value)
    return dt.strftime(fmt) if dt else "—"

_TAG_RE = re.compile(r"</?([a-zA-Z][\w-]*)[^>]*>")

def balance_html(text: str) -> str:
    """Закрывает незакрытые теги и убирает обрезанный тег в конце."""
    if not text:
        return text
    text = re.sub(r"<[^<>]*$", "", text)
    out, stack, pos = [], [], 0
    for m in _TAG_RE.finditer(text):
        out.append(text[pos:m.start()])
        tag = m.group(0)
        name = m.group(1).lower()
        if tag.startswith("</"):
            if stack and stack[-1] == name:
                stack.pop()
                out.append(tag)
        elif tag.endswith("/>"):
            out.append(tag)
        else:
            stack.append(name)
            out.append(tag)
        pos = m.end()
    out.append(text[pos:])
    for name in reversed(stack):
        out.append(f"</{name}>")
    return "".join(out)

def split_text(text: str, limit: int = MAX_TEXT):
    parts, cur = [], ""
    for raw_line in str(text).split("\n"):
        line = raw_line
        while len(line) > limit:
            if cur:
                parts.append(cur.rstrip("\n"))
                cur = ""
            parts.append(line[:limit])
            line = line[limit:]
        if len(cur) + len(line) + 1 > limit and cur:
            parts.append(cur.rstrip("\n"))
            cur = ""
        cur += line + "\n"
    if cur.strip():
        parts.append(cur.rstrip("\n"))
    return parts or [""]

def collection_total(raw) -> int:
    if raw is None:
        return 0
    if isinstance(raw, dict):
        data = raw
    else:
        s = str(raw).strip()
        if not s or s.lower() in ("nan", "none", "null", "{}"):
            return 0
        try:
            data = json.loads(s)
        except Exception:
            return 0
    if not isinstance(data, dict):
        return 0
    total = 0
    for v in data.values():
        try:
            total += int(v)
        except Exception:
            continue
    return total

def collection_dict(raw) -> dict:
    if isinstance(raw, dict):
        return dict(raw)
    s = str(raw).strip() if raw is not None else ""
    if not s or s.lower() in ("nan", "none", "null", "{}"):
        return {}
    try:
        data = json.loads(s)
        return dict(data) if isinstance(data, dict) else {}
    except Exception:
        return {}

# =====================================================================================
#                                 СЛОЙ CSV
# =====================================================================================

USERS_COLUMNS = ["user_id", "username", "chat_id", "collection_json",
                 "last_command_time", "reg_date"]
SULKI_COLUMNS = ["ref_link", "chat_id", "user_id", "invited_user_id", "created_at"]
EX_COLUMNS = ["timestamp", "user_id", "chat_id", "action", "bug_name"]
ANALYTICS_COLUMNS = ["date", "bugs_clicked", "new_users"]

CHATS_COLUMNS = ["chat_id", "title", "chat_type", "first_seen_at", "added_at",
                 "added_by", "left_at", "member_count", "active", "last_seen_at", "source"]
PROMOS_COLUMNS = ["code", "amount", "winners_left", "created_at", "created_by",
                  "announce_at", "announced_at", "broadcasted_at", "channel_message_id",
                  "status", "claims_count", "attempts", "broadcast_status"]
CLAIMS_COLUMNS = ["code", "user_id", "username", "chat_id", "bug_name", "claimed_at"]
SPINS_COLUMNS = ["chat_id", "last_spin_at", "total_spins", "total_resets", "last_user_id"]

def _read_csv(path: str, columns) -> pd.DataFrame:
    if not os.path.exists(path) or os.path.getsize(path) == 0:
        return pd.DataFrame(columns=columns)
    df = None
    for enc in ("utf-8-sig", "utf-8", "cp1251"):
        try:
            df = pd.read_csv(path, encoding=enc, keep_default_na=False, na_values=[])
            break
        except Exception:
            df = None
    if df is None:
        try:
            df = pd.read_csv(path, sep=";", encoding="utf-8-sig",
                             keep_default_na=False, na_values=[])
        except Exception:
            return pd.DataFrame(columns=columns)
    if df is None or df.empty or all(col not in df.columns for col in columns):
        try:
            df2 = pd.read_csv(path, header=None, names=list(columns),
                              encoding=enc, keep_default_na=False, na_values=[])
            if not df2.empty and list(df2.iloc[0].astype(str)) == list(columns):
                df2 = df2.iloc[1:].reset_index(drop=True)
            if not df2.empty:
                logger.warning("CSV без шапки восстановлен: %s", os.path.basename(path))
                df = df2
        except Exception:
            pass
    if df is None or df.empty:
        return pd.DataFrame(columns=columns)
    for col in columns:
        if col not in df.columns:
            df[col] = ""
    return df

def _to_str(df: pd.DataFrame, cols) -> pd.DataFrame:
    for c in cols:
        if c in df.columns:
            df[c] = df[c].fillna("").astype(str)
            df[c] = df[c].replace({"nan": "", "None": "", "NaT": "", "<NA>": ""})
    return df

def _write_csv(df: pd.DataFrame, path: str):
    tmp = path + ".tmp"
    df.to_csv(tmp, index=False)
    os.replace(tmp, path)

def _ensure_file(path: str, columns):
    if not os.path.exists(path) or os.path.getsize(path) == 0:
        _write_csv(pd.DataFrame(columns=columns), path)

def _coerce_ids(df: pd.DataFrame, cols) -> pd.DataFrame:
    for c in cols:
        if c in df.columns:
            df[c] = pd.to_numeric(df[c], errors="coerce").astype("Int64")
    return df

def _load_df(path, columns, text_cols=(), id_cols=(), int_cols=(), upper=()):
    """Общий загрузчик CSV: текст, id и числовые колонки."""
    df = _read_csv(path, columns)
    if df.empty:
        return pd.DataFrame(columns=columns)
    df = _to_str(df, text_cols)
    df = _coerce_ids(df, id_cols)
    for c in upper:
        df[c] = df[c].str.strip().str.upper()
    for c in int_cols:
        df[c] = pd.to_numeric(df[c], errors="coerce").fillna(0).astype(int)
    return df

def _save_df(path, df, id_cols=()):
    _write_csv(_coerce_ids(df, id_cols) if id_cols else df, path)

def load_users():
    return _load_df(USERS_FILE, USERS_COLUMNS,
                    ("username", "collection_json", "last_command_time", "reg_date"),
                    ("user_id", "chat_id"))

def save_users(df):
    _save_df(USERS_FILE, df, ("user_id", "chat_id"))

def load_sulki():
    return _load_df(SULKI_FILE, SULKI_COLUMNS, ("ref_link", "created_at"),
                    ("chat_id", "user_id", "invited_user_id"))

def save_sulki(df):
    _save_df(SULKI_FILE, df, ("chat_id", "user_id", "invited_user_id"))

def load_events():
    df = _read_csv(EX_FILE, EX_COLUMNS)
    if df.empty:
        return pd.DataFrame(columns=EX_COLUMNS + ["_dt"])
    df = _coerce_ids(df, ["user_id", "chat_id"])
    df["action"] = df["action"].fillna("").astype(str).str.strip()
    df["bug_name"] = df["bug_name"].fillna("").astype(str)
    df["timestamp"] = df["timestamp"].fillna("").astype(str)
    df["_dt"] = pd.to_datetime(df["timestamp"], errors="coerce")
    return df

def load_chats():
    return _load_df(CHATS_FILE, CHATS_COLUMNS,
                    ("title", "chat_type", "first_seen_at", "added_at", "added_by",
                     "left_at", "last_seen_at", "source"), ("chat_id",))

def save_chats(df):
    _save_df(CHATS_FILE, df, ("chat_id",))

def load_promos():
    return _load_df(PROMOS_FILE, PROMOS_COLUMNS,
                    ("code", "created_at", "announce_at", "announced_at",
                     "broadcasted_at", "status", "broadcast_status"),
                    int_cols=("amount", "winners_left", "claims_count", "attempts",
                              "channel_message_id"), upper=("code",))

def save_promos(df):
    _save_df(PROMOS_FILE, df)

def load_claims():
    return _load_df(CLAIMS_FILE, CLAIMS_COLUMNS,
                    ("code", "username", "bug_name", "claimed_at"),
                    ("user_id", "chat_id"), upper=("code",))

def save_claims(df):
    _save_df(CLAIMS_FILE, df)

def load_spins():
    return _load_df(SPINS_FILE, SPINS_COLUMNS, ("last_spin_at",),
                    ("chat_id", "last_user_id"), int_cols=("total_spins", "total_resets"))

def save_spins(df):
    _save_df(SPINS_FILE, df, ("chat_id", "last_user_id"))

# =====================================================================================
#                              ИНИЦИАЛИЗАЦИЯ БАЗ
# =====================================================================================

def init_csv_files():
    for path, cols in ((USERS_FILE, USERS_COLUMNS), (SULKI_FILE, SULKI_COLUMNS),
                       (EX_FILE, EX_COLUMNS), (ANALYTICS_FILE, ANALYTICS_COLUMNS),
                       (CHATS_FILE, CHATS_COLUMNS), (PROMOS_FILE, PROMOS_COLUMNS),
                       (CLAIMS_FILE, CLAIMS_COLUMNS), (SPINS_FILE, SPINS_COLUMNS)):
        _ensure_file(path, cols)
    users = load_users()
    if not users.empty:
        save_users(users)
    _backfill_chats()
    _migrate_promos()

def _migrate_promos():
    try:
        try:
            raw_cols = (list(pd.read_csv(PROMOS_FILE, nrows=0).columns)
                        if os.path.getsize(PROMOS_FILE) else [])
        except Exception:
            raw_cols = []
        promos = load_promos()
        changed = bool(set(PROMOS_COLUMNS) - set(raw_cols)) and not promos.empty
        for i, row in promos.iterrows():
            if str(row.get("status", "")).strip() == "pending":
                promos.at[i, "status"] = "active"
                if not str(row.get("announced_at", "")).strip():
                    promos.at[i, "announced_at"] = _now_iso()
                if not str(row.get("broadcast_status", "")).strip():
                    promos.at[i, "broadcast_status"] = "declined"
                changed = True
            if str(row.get("broadcast_status", "")).strip() == "sending":
                promos.at[i, "broadcast_status"] = "pending"
                changed = True
        if changed:
            save_promos(promos)
            logger.info("promos.csv обновлён под новую версию")
    except Exception as e:
        logger.warning("Не удалось обновить promos.csv: %s", e)

def _backfill_chats():
    try:
        users = load_users()
        if users.empty:
            return
        chats = load_chats()
        known = set()
        if not chats.empty:
            known = {_num(v, None) for v in chats["chat_id"].tolist()}
        rows = []
        for cid, grp in users.groupby("chat_id"):
            c = _num(cid, None)
            if c is None or c in known:
                continue
            reg = pd.to_datetime(grp["reg_date"], errors="coerce").min()
            first = reg.to_pydatetime().isoformat() if pd.notna(reg) else _now_iso()
            rows.append({
                "chat_id": c, "title": "", "chat_type": "chat",
                "first_seen_at": first, "added_at": "", "added_by": "",
                "left_at": "", "member_count": 0, "active": 1,
                "last_seen_at": first, "source": "backfill",
            })
        if rows:
            chats = pd.concat([chats, pd.DataFrame(rows)], ignore_index=True)
            save_chats(chats)
            logger.info("Реестр групп: добавлено %s старых чатов", len(rows))
    except Exception as e:
        logger.warning("Не удалось восстановить реестр групп: %s", e)

# =====================================================================================
#                        HTTP (без внешних зависимостей)
# =====================================================================================

class MaxError(Exception):
    def __init__(self, code="error", message="", status=0):
        self.code = str(code)
        self.message = str(message)
        self.status = int(status or 0)
        super().__init__(f"{self.code}: {self.message}" if self.message else self.code)

def _is_cert_error(exc) -> bool:
    reason = getattr(exc, "reason", exc)
    return (isinstance(reason, ssl.SSLCertVerificationError)
            or (isinstance(reason, ssl.SSLError)
                and "CERTIFICATE_VERIFY_FAILED" in str(reason)))


def _ssl_fallback() -> bool:
    """Однократно переходит на контекст без проверки сертификата (Минцифры)."""
    global SSL_CTX, SSL_FALLBACK
    if SSL_FALLBACK:
        return False
    SSL_FALLBACK = True
    SSL_CTX = ssl._create_unverified_context()
    logger.warning("TLS-сертификат MAX не прошёл проверку (нет корневого сертификата "
                   "Минцифры). Продолжаю без проверки сертификата. Чтобы вернуть проверку: "
                   "установите корневой сертификат Минцифры или укажите "
                   "MAX_CA_BUNDLE=/путь/к/сертификату.pem.")
    return True


def http_request(method, url, headers=None, params=None, data=None, timeout=60):
    """Возвращает (status, bytes, headers). Не бросает исключений на 4xx/5xx."""
    if params:
        url += ("&" if "?" in url else "?") + urllib.parse.urlencode(params, doseq=True)
    req = urllib.request.Request(url, data=data, headers=headers or {}, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as r:
            return r.status, r.read(), dict(r.headers)
    except urllib.error.HTTPError as e:
        return e.code, e.read(), dict(e.headers or {})
    except (urllib.error.URLError, ssl.SSLError) as e:
        if SSL_VERIFY and _is_cert_error(e) and _ssl_fallback():
            return http_request(method, url, headers, None, data, timeout)
        raise MaxError("network", str(e)) from e
    except Exception as e:
        raise MaxError("network", str(e)) from e

def _json(raw: bytes):
    if not raw:
        return {}
    try:
        return json.loads(raw.decode("utf-8", "replace"))
    except Exception:
        return {}

def _find_token(obj):
    """Ищет token в ответе загрузки (форматы image/file различаются)."""
    if isinstance(obj, dict):
        tok = obj.get("token")
        if isinstance(tok, str) and tok:
            return tok
        for v in obj.values():
            found = _find_token(v)
            if found:
                return found
    elif isinstance(obj, list):
        for v in obj:
            found = _find_token(v)
            if found:
                return found
    return None

class MaxAPI:
    """Тонкий клиент Bot API MAX (platform-api2.max.ru)."""
    def __init__(self, token: str):
        self.token = token or ""
        self.base = API_BASE
        self.username = BOT_USERNAME
        self.me = {}
        self._tokens = {}
        self._last = {}
        self._lock = asyncio.Lock()
    # ---------------- низкий уровень ----------------
    async def call(self, method, path, params=None, payload=None, timeout=60, retries=2):
        body = (json.dumps(payload, ensure_ascii=False).encode("utf-8")
                if payload is not None else None)
        headers = {"Authorization": self.token, "Accept": "application/json"}
        if body:
            headers["Content-Type"] = "application/json"
        last = None
        for attempt in range(retries + 1):
            try:
                status, raw, _ = await asyncio.to_thread(
                    http_request, method, self.base + path, headers, params, body, timeout)
            except MaxError as e:
                last = e
                await asyncio.sleep(1 + attempt)
                continue
            data = _json(raw)
            if status == 200:
                if isinstance(data, dict) and data.get("success") is False:
                    raise MaxError(data.get("code") or "error",
                                   data.get("message") or "", status)
                return data
            code = (data or {}).get("code") if isinstance(data, dict) else ""
            msg = (data or {}).get("message") if isinstance(data, dict) else ""
            last = MaxError(code or f"http.{status}", msg or raw[:200].decode("utf-8", "replace"),
                            status)
            if status == 429 or status >= 500:
                await asyncio.sleep(1.5 * (attempt + 1))
                continue
            raise last
        raise last or MaxError("network", "no response")
    async def _throttle(self, key):
        async with self._lock:
            now = time.monotonic()
            wait = max(0.0, 0.5 - (now - self._last.get(key, 0)))
            self._last[key] = now + wait
        if wait:
            await asyncio.sleep(wait)
    # ---------------- бот ----------------
    async def get_me(self):
        self.me = await self.call("GET", "/me", timeout=20)
        self.username = self.me.get("username") or self.username
        return self.me
    async def set_commands(self, commands):
        try:
            await self.call("PATCH", "/me/commands", None,
                            {"commands": [{"name": n, "description": d} for n, d in commands]})
        except MaxError as e:
            logger.warning("Не удалось установить команды: %s", e)
    # ---------------- чаты ----------------
    async def chat_info(self, chat_id):
        try:
            return await self.call("GET", f"/chats/{int(chat_id)}", timeout=20, retries=1)
        except MaxError:
            return {}
    # ---------------- файлы ----------------
    def _post_file(self, url, filename, data, content_type):
        boundary = "----zuuk" + uuid.uuid4().hex
        head = (f"--{boundary}\r\n"
                f'Content-Disposition: form-data; name="data"; filename="{filename}"\r\n'
                f"Content-Type: {content_type}\r\n\r\n").encode("utf-8")
        tail = f"\r\n--{boundary}--\r\n".encode("utf-8")
        req = urllib.request.Request(
            url, data=head + data + tail, method="POST",
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}",
                     "Authorization": self.token})
        try:
            with urllib.request.urlopen(req, timeout=180, context=SSL_CTX) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()
        except (urllib.error.URLError, ssl.SSLError) as e:
            if SSL_VERIFY and _is_cert_error(e) and _ssl_fallback():
                return self._post_file(url, filename, data, content_type)
            raise MaxError("upload", str(e))
        except Exception as e:
            raise MaxError("upload", str(e))
    async def upload(self, kind, path, filename=None):
        meta = await self.call("POST", "/uploads", {"type": kind}, timeout=30)
        url = (meta or {}).get("url")
        token = (meta or {}).get("token")
        if not url:
            raise MaxError("upload", "no upload url")
        fname = (filename or os.path.basename(path))[:200]
        data = await asyncio.to_thread(lambda: open(path, "rb").read())
        ctype = mimetypes.guess_type(fname)[0] or "application/octet-stream"
        status, raw = await asyncio.to_thread(self._post_file, url, fname, data, ctype)
        uploaded = _find_token(_json(raw))
        if uploaded:
            token = uploaded
        if status != 200 or not token:
            raise MaxError("upload", f"HTTP {status}: {raw[:200].decode('utf-8', 'replace')}")
        return token
    async def image_token(self, path):
        key = (os.path.abspath(path), os.path.getmtime(path))
        if key in self._tokens:
            return self._tokens[key]
        token = await self.upload("image", path)
        if len(self._tokens) > 500:
            self._tokens.clear()
        self._tokens[key] = token
        return token
    # ---------------- сообщения ----------------
    async def send(self, chat_id=None, user_id=None, text=None, kb=None,
                   image=None, file=None, forward_mid=None, attachments=None,
                   notify=True):
        payload = {}
        if text is not None:
            payload["text"] = balance_html(str(text)[:MAX_LIMIT])
            payload["format"] = "html"
        atts = list(attachments or [])
        if image:
            if str(image).startswith(("http://", "https://")):
                atts.append({"type": "image", "payload": {"url": image}})
            else:
                atts.append({"type": "image", "payload": {"token": await self.image_token(image)}})
        if file:
            path, fname = file if isinstance(file, tuple) else (file, os.path.basename(file))
            atts.append({"type": "file", "payload": {"token": await self.upload("file", path, fname)}})
        if kb:
            atts.append(kb)
        if atts:
            payload["attachments"] = atts
        if forward_mid:
            payload["link"] = {"type": "forward", "mid": str(forward_mid)}
        if not payload:
            raise MaxError("empty", "empty message")
        params = {"chat_id": int(chat_id)} if chat_id else {"user_id": int(user_id)}
        payload["notify"] = bool(notify)
        key = chat_id or user_id
        for attempt in range(3):
            await self._throttle(key)
            try:
                res = await self.call("POST", "/messages", params, payload, timeout=90)
                return (res or {}).get("message", res) or {}
            except MaxError as e:
                if "not.ready" in (e.code + e.message).lower() and attempt < 2:
                    await asyncio.sleep(2 + attempt * 2)
                    continue
                raise
    async def edit(self, mid, text, kb=None):
        if not mid:
            raise MaxError("no.mid", "message id is empty")
        payload = {"text": balance_html(str(text)[:MAX_LIMIT]), "format": "html",
                   "attachments": [kb] if kb else []}
        return await self.call("PUT", "/messages", {"message_id": mid}, payload, timeout=60)
    async def answer(self, callback_id, text=None, kb=None):
        body = {}
        if text is not None or kb:
            msg = {"attachments": [kb] if kb else []}
            if text is not None:
                msg["text"] = balance_html(str(text)[:MAX_LIMIT])
                msg["format"] = "html"
            body["message"] = msg
        try:
            return await self.call("POST", "/answers", {"callback_id": callback_id},
                                   body, timeout=30)
        except MaxError as e:
            logger.warning("answer callback failed: %s", e)
            return {}
    async def get_updates(self, marker=None, timeout=30):
        params = {"timeout": timeout, "limit": 100}
        if marker is not None:
            params["marker"] = marker
        return await self.call("GET", "/updates", params, timeout=timeout + 20, retries=1)

API = MaxAPI(BOT_TOKEN or "")

# =====================================================================================
#                        КЛАВИАТУРА И ОТПРАВКА ОТВЕТОВ
# =====================================================================================

def btn_cb(text, payload):
    return {"type": "callback", "text": str(text)[:128], "payload": str(payload)[:1024]}

def btn_link(text, url):
    return {"type": "link", "text": str(text)[:128], "url": str(url)[:2048]}

def btn_copy(text, payload):
    return {"type": "clipboard", "text": str(text)[:128], "payload": str(payload)[:1024]}

def kb_rows(rows):
    return {"type": "inline_keyboard", "payload": {"buttons": rows}}

# --- Кнопки игрока под сообщениями (администратору не показываем) -------------------
# В MAX нет постоянной клавиатуры под полем ввода, поэтому быстрые команды
# добавляются inline-кнопками к каждому ответу бота обычному игроку.
PLAYER_QUICK = (
    ("🐞 /bugs", "cmd:bugs"),
    ("🎡 /spin", "cmd:spin"),
    ("📜 /help", "cmd:help"),
)

def player_quick_rows():
    """Одна строка с тремя основными командами игрока."""
    return [[btn_cb(text, payload) for text, payload in PLAYER_QUICK]]

def player_help_rows():
    """Все команды, доступные обычному игроку."""
    return [
        [btn_cb("🐞 /bugs", "cmd:bugs"),
         btn_cb("🎡 /spin", "cmd:spin"),
         btn_cb("📜 /help", "cmd:help")],
        [btn_cb("🎁 /promo", "cmd:promo"),
         btn_cb("🔗 /ref", "cmd:ref")],
        [btn_cb("👤 /profile", "cmd:profile"),
         btn_cb("🏆 /top", "cmd:top")],
    ]

def player_quick_kb():
    return kb_rows(player_quick_rows())

def merge_kb(kb, rows):
    """Добавляет строки к существующей клавиатуре, не дублируя команды."""
    merged = [[dict(b) for b in row]
              for row in ((kb or {}).get("payload") or {}).get("buttons") or []]
    used = {b.get("payload") for row in merged for b in row if b.get("payload")}
    for row in rows:
        extra = [b for b in row if b.get("payload") not in used]
        if extra:
            merged.append(extra)
            used.update(b.get("payload") for b in extra)
    return kb_rows(merged) if merged else None

def bot_link(payload=""):
    name = API.username or BOT_USERNAME or "bot"
    base = f"https://max.ru/{name}"
    return f"{base}?start={payload}" if payload else base

def mention(name) -> str:
    """В MAX нет tg://-упоминаний: показываем имя жирным (текст сохранён)."""
    return f"<b>{esc(name)}</b>"

BG_TASKS = set()

def spawn(coro):
    """Держит ссылку на фоновую задачу, чтобы её не собрал GC."""
    task = asyncio.create_task(coro)
    BG_TASKS.add(task)
    task.add_done_callback(BG_TASKS.discard)
    return task

async def reply(ctx, text=None, kb=None, image=None, file=None, notify=True):
    # Обычному игроку под каждым ответом показываем быстрые команды.
    if not ctx.is_admin:
        kb = merge_kb(kb, player_quick_rows())
    return await API.send(chat_id=ctx.chat_id, text=text, kb=kb,
                          image=image, file=file, notify=notify)

async def send_admin(text, kb=None):
    if ADMIN_CHAT_ID:
        try:
            return await API.send(chat_id=ADMIN_CHAT_ID, text=text, kb=kb)
        except Exception as e:
            logger.warning("ADMIN_CHAT_ID %s недоступен (%s), пробую user_id", ADMIN_CHAT_ID, e)
    try:
        return await API.send(user_id=ADMIN_ID, text=text, kb=kb)
    except Exception as e:
        logger.warning("Не удалось отправить админу: %s", e)
        return {}

# =====================================================================================
#                             ЯНДЕКС.ДИСК
# =====================================================================================

def download_and_extract_bugs() -> bool:
    print("\n" + "=" * 40 + "\n🚀 [ЛОГ] ЗАГРУЗКА ЖУКОВ\n" + "=" * 40)
    os.makedirs(LOCAL_IMAGE_DIR, exist_ok=True)
    meta_url = "https://cloud-api.yandex.net/v1/disk/resources"
    headers = {"Authorization": f"OAuth {YANDEX_TOKEN}"}
    params = {"path": BUGS_ARCHIVE_PATH}
    try:
        status, raw, _ = http_request("GET", meta_url, headers, params, timeout=30)
        if status != 200:
            print(f"❌ [ЛОГ] Не удалось найти {BUGS_ARCHIVE_PATH} на Диске.")
            return False
        meta = _json(raw)
        download_href = meta.get("file")
        if not download_href:
            status, raw, _ = http_request(
                "GET", "https://cloud-api.yandex.net/v1/disk/resources/download",
                headers, params, timeout=30)
            download_href = _json(raw).get("href")
        if not download_href:
            return False
        status, content, _ = http_request("GET", download_href, timeout=120)
        if status != 200:
            return False
        for root, dirs, files in os.walk(LOCAL_IMAGE_DIR, topdown=False):
            for name in files:
                os.remove(os.path.join(root, name))
            for name in dirs:
                os.rmdir(os.path.join(root, name))
        mapping, bugs_list = {}, []
        with zipfile.ZipFile(io.BytesIO(content)) as z:
            nomera_filename = None
            for name in z.namelist():
                if name.lower().endswith("nomera.txt"):
                    nomera_filename = name
                    break
            if nomera_filename:
                raw_bytes = z.read(nomera_filename)
                text = ""
                for encoding in ("utf-8", "cp1251", "cp866"):
                    try:
                        text = raw_bytes.decode(encoding)
                        break
                    except UnicodeDecodeError:
                        continue
                for line in text.splitlines():
                    match = re.match(r"^(\d+)\s*[,\-:]?\s*(.*)$", line.strip())
                    if match:
                        num, name = match.group(1).strip(), match.group(2).strip()
                        if name:
                            mapping[num] = name
                            bugs_list.append(name)
            for info in z.infolist():
                if info.filename.lower().endswith((".png", ".jpg", ".jpeg", ".webp")):
                    filename = os.path.basename(info.filename).lower()
                    with z.open(info.filename) as source:
                        with open(os.path.join(LOCAL_IMAGE_DIR, filename), "wb") as target:
                            target.write(source.read())
        final_mapping = {}
        for file in os.listdir(LOCAL_IMAGE_DIR):
            if file.lower().endswith((".png", ".jpg", ".jpeg", ".webp")):
                file_id = os.path.splitext(file)[0]
                final_mapping[mapping.get(file_id, file_id)] = file
        if not bugs_list:
            bugs_list = list(final_mapping.keys())
        bugs_list = list(set(bugs_list))
        with open(MAPPING_FILE, "w", encoding="utf-8") as f:
            json.dump(final_mapping, f, ensure_ascii=False)
        with open(BUGS_LIST_FILE, "w", encoding="utf-8") as f:
            json.dump(bugs_list, f, ensure_ascii=False)
        print(f"✅ [ЛОГ] Жуков загружено: {len(bugs_list)}")
        return True
    except Exception as e:
        print(f"❌ [ЛОГ] Ошибка: {e}")
        return False

def get_bug_list():
    if os.path.exists(BUGS_LIST_FILE):
        try:
            with open(BUGS_LIST_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return list(data) if isinstance(data, list) else []
        except Exception:
            return []
    return []

def get_bug_image_path(bug_name):
    if not os.path.exists(MAPPING_FILE):
        return None
    try:
        with open(MAPPING_FILE, "r", encoding="utf-8") as f:
            mapping = json.load(f)
    except Exception:
        return None
    filename = mapping.get(bug_name)
    if not filename:
        return None
    path = os.path.join(LOCAL_IMAGE_DIR, filename)
    return path if os.path.exists(path) else None

# =====================================================================================
#                           ДОМЕННЫЕ ОПЕРАЦИИ С БАЗОЙ
# =====================================================================================

def update_daily_analytics(action_type):
    today = _now().strftime("%Y-%m-%d")
    df = _read_csv(ANALYTICS_FILE, ANALYTICS_COLUMNS)
    if df.empty:
        df = pd.DataFrame(columns=ANALYTICS_COLUMNS)
    if today not in df["date"].astype(str).values:
        df = pd.concat([df, pd.DataFrame([{"date": today, "bugs_clicked": 0, "new_users": 0}])],
                       ignore_index=True)
    df["date"] = df["date"].astype(str)
    idx = df.index[df["date"] == today]
    if len(idx) == 0:
        return
    i = idx[0]
    df.at[i, "bugs_clicked"] = _num(df.at[i, "bugs_clicked"]) + (1 if action_type == "bugs" else 0)
    df.at[i, "new_users"] = _num(df.at[i, "new_users"]) + (1 if action_type == "new_user" else 0)
    _write_csv(df, ANALYTICS_FILE)

def log_event(user_id, chat_id, action, detail="", timestamp=None):
    row = [
        (timestamp or _now()).isoformat(),
        "" if user_id is None else int(user_id),
        "" if chat_id is None else int(chat_id),
        str(action),
        str(detail),
    ]
    need_header = (not os.path.exists(EX_FILE)) or os.path.getsize(EX_FILE) == 0
    if not need_header:
        with open(EX_FILE, "rb") as f:
            f.seek(-1, os.SEEK_END)
            if f.read(1) != b"\n":
                with open(EX_FILE, "ab") as f2:
                    f2.write(b"\n")
    with open(EX_FILE, "a", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        if need_header:
            writer.writerow(EX_COLUMNS)
        writer.writerow(row)

def add_bug_to_user(user_id, username, chat_id, bug_name):
    user_id, chat_id = int(user_id), int(chat_id)
    users = load_users()
    mask = (users["user_id"] == user_id) & (users["chat_id"] == chat_id)
    user_row = users[mask]
    now_iso = _now_iso()
    is_new = False
    if user_row.empty:
        collection = {bug_name: 1}
        new_row = {
            "user_id": user_id,
            "username": username or "",
            "chat_id": chat_id,
            "collection_json": json.dumps(collection, ensure_ascii=False),
            "last_command_time": now_iso,
            "reg_date": _now().strftime("%Y-%m-%d"),
        }
        users = pd.concat([users, pd.DataFrame([new_row])], ignore_index=True)
        is_new = True
        update_daily_analytics("new_user")
    else:
        idx = user_row.index[0]
        collection = collection_dict(users.at[idx, "collection_json"])
        collection[bug_name] = int(collection.get(bug_name, 0)) + 1
        users.at[idx, "collection_json"] = json.dumps(collection, ensure_ascii=False)
        users.at[idx, "last_command_time"] = now_iso
        if username:
            users.at[idx, "username"] = username
    save_users(users)
    return is_new

def reset_cooldown_in_chat(chat_id) -> int:
    chat_id = int(chat_id)
    users = load_users()
    if users.empty:
        return 0
    group_users = users[users["chat_id"] == chat_id]
    if group_users.empty:
        return 0
    past_time = (_now() - timedelta(hours=COOLDOWN_HOURS + 1)).isoformat()
    for idx in group_users.index:
        users.at[idx, "last_command_time"] = past_time
    save_users(users)
    return len(group_users)

def record_referral(referrer_id, invited_id, chat_id, ref_link) -> bool:
    referrer_id, invited_id, chat_id = int(referrer_id), int(invited_id), int(chat_id)
    sulki = load_sulki()
    if not sulki.empty:
        invited = pd.to_numeric(sulki["invited_user_id"], errors="coerce")
        if (invited == invited_id).any():
            return False
    new_row = {
        "ref_link": ref_link,
        "chat_id": chat_id,
        "user_id": referrer_id,
        "invited_user_id": invited_id,
        "created_at": _now_iso(),
    }
    sulki = pd.concat([sulki, pd.DataFrame([new_row])], ignore_index=True)
    save_sulki(sulki)
    return True

# --------------------------------- реестр групп ---------------------------------

async def ensure_chat(chat_id, chat_type="chat", title="", user_id=None, source="event"):
    """Регистрирует групповой чат и обновляет last_seen (не чаще раза в 5 минут)."""
    if chat_type not in ("chat", "channel"):
        return
    try:
        cid = int(chat_id)
    except Exception:
        return
    chats = load_chats()
    now = _now()
    known = not chats.empty and cid in {_num(v, None) for v in chats["chat_id"].tolist()}
    members = 0
    if not title or not known:
        info = await API.chat_info(cid)
        title = title or info.get("title") or ""
        members = _num(info.get("participants_count"), 0)
    title = title or ""
    mask = chats["chat_id"] == cid
    idx = chats.index[mask]
    if len(idx) > 0:
        i = idx[0]
        changed = False
        if title and str(chats.at[i, "title"]) != title:
            chats.at[i, "title"] = title
            changed = True
        if _num(chats.at[i, "active"], 0) != 1:
            chats.at[i, "active"] = 1
            chats.at[i, "left_at"] = ""
            changed = True
        if str(chats.at[i, "chat_type"]) != str(chat_type):
            chats.at[i, "chat_type"] = str(chat_type)
            changed = True
        if members:
            chats.at[i, "member_count"] = members
            changed = True
        last = parse_dt(chats.at[i, "last_seen_at"])
        if last is None or (now - last).total_seconds() > 300:
            chats.at[i, "last_seen_at"] = now.isoformat()
            changed = True
        if source == "added" and not str(chats.at[i, "added_at"]).strip():
            chats.at[i, "added_at"] = now.isoformat()
            if user_id:
                chats.at[i, "added_by"] = str(int(user_id))
            changed = True
        if changed:
            save_chats(chats)
    else:
        new_row = {
            "chat_id": cid,
            "title": title,
            "chat_type": str(chat_type),
            "first_seen_at": now.isoformat(),
            "added_at": now.isoformat() if source == "added" else "",
            "added_by": int(user_id) if user_id else "",
            "left_at": "",
            "member_count": members,
            "active": 1,
            "last_seen_at": now.isoformat(),
            "source": source,
        }
        chats = pd.concat([chats, pd.DataFrame([new_row])], ignore_index=True)
        save_chats(chats)

def mark_chat_left(chat_id):
    chats = load_chats()
    idx = chats.index[chats["chat_id"] == int(chat_id)]
    if len(idx) == 0:
        return
    i = idx[0]
    chats.at[i, "active"] = 0
    chats.at[i, "left_at"] = _now_iso()
    save_chats(chats)

def update_member_counts(counts: dict):
    if not counts:
        return
    chats = load_chats()
    if chats.empty:
        return
    changed = False
    for i, row in chats.iterrows():
        cid = _num(row["chat_id"], None)
        if cid in counts and counts[cid]:
            chats.at[i, "member_count"] = int(counts[cid])
            changed = True
    if changed:
        save_chats(chats)

def last_played_chat(user_id):
    user_id = int(user_id)
    ev = load_events()
    if not ev.empty:
        mine = ev[(ev["user_id"] == user_id)
                  & (ev["action"].isin(("bugs_command", "promo_claim")))
                  & ev["chat_id"].notna()]
        mine = mine.dropna(subset=["_dt"])
        if not mine.empty:
            row = mine.sort_values("_dt").iloc[-1]
            cid = _num(row["chat_id"], None)
            if cid is not None:
                return cid, row["_dt"].to_pydatetime()
    users = load_users()
    if not users.empty:
        mine = users[users["user_id"] == user_id]
        if not mine.empty:
            mine = mine.copy()
            mine["_lt"] = pd.to_datetime(mine["last_command_time"], errors="coerce")
            mine = mine.sort_values("_lt", ascending=False)
            for _, row in mine.iterrows():
                cid = _num(row["chat_id"], None)
                if cid is not None:
                    return cid, parse_dt(row["last_command_time"])
    return None, None

# =====================================================================================
#                             АНАЛИТИЧЕСКИЙ ДВИЖОК
# =====================================================================================

ACTIVITY_ACTIONS = ("start", "bugs_command", "spin", "promo_claim")
PLAY_ACTIONS = ("bugs_command", "spin", "promo_claim")

ACTION_LABELS = {
    "start": "Запуск /start",
    "bugs_command": "Ловля /bugs",
    "ref_success": "Успешный реферал",
    "spin": "Прокрутка /spin",
    "promo_claim": "Активация промокода",
    "game_created": "Создан розыгрыш /game",
    "group_added": "Бот добавлен в группу",
    "group_left": "Бот удалён из группы",
}

def action_label(action: str) -> str:
    if action in ACTION_LABELS:
        return ACTION_LABELS[action]
    if str(action).startswith("cmd_"):
        return "/" + str(action)[4:]
    return str(action)

def daily_table(days=None) -> pd.DataFrame:
    ev = load_events()
    analytics = _read_csv(ANALYTICS_FILE, ANALYTICS_COLUMNS)
    data = {}
    def ensure(day):
        return data.setdefault(day, {
            "starts": 0, "bugs": 0, "bugs_legacy": 0, "refs": 0,
            "spins": 0, "spin_resets": 0, "promo": 0, "new_users": 0,
        })
    if not analytics.empty:
        for _, r in analytics.iterrows():
            day = str(r.get("date", ""))[:10]
            if len(day) != 10:
                continue
            e = ensure(day)
            e["new_users"] += _num(r.get("new_users"))
            e["bugs_legacy"] += _num(r.get("bugs_clicked"))
    if not ev.empty:
        ev = ev.dropna(subset=["_dt"]).copy()
        ev["_day"] = ev["_dt"].dt.strftime("%Y-%m-%d")
        for (day, action), grp in ev.groupby(["_day", "action"], sort=False):
            e = ensure(str(day))
            n = len(grp)
            if action == "start":
                e["starts"] += n
            elif action == "bugs_command":
                e["bugs"] += n
            elif action == "ref_success":
                e["refs"] += n
            elif action == "spin":
                e["spins"] += n
                e["spin_resets"] += int((grp["bug_name"].astype(str).str.strip() == "reset").sum())
            elif action == "promo_claim":
                e["promo"] += n
    if not data:
        return pd.DataFrame(columns=["date", "starts", "bugs", "bugs_total", "refs",
                                     "spins", "spin_resets", "promo", "new_users"])
    df = pd.DataFrame.from_dict(data, orient="index")
    df.index.name = "date"
    df = df.sort_index()
    df["bugs_total"] = df.apply(
        lambda r: int(r["bugs"]) if int(r["bugs"]) > 0 else int(r["bugs_legacy"]), axis=1)
    cols = ["starts", "bugs", "bugs_total", "refs", "spins", "spin_resets", "promo", "new_users"]
    for c in cols:
        df[c] = pd.to_numeric(df[c], errors="coerce").fillna(0).astype(int)
    if days:
        end = date.today()
        start = end - timedelta(days=days - 1)
        idx = pd.date_range(start, end, freq="D").strftime("%Y-%m-%d")
        df = df.reindex(idx).fillna(0)
        df.index.name = "date"
        for c in cols:
            df[c] = df[c].astype(int)
    return df.reset_index()

def monthly_table(df: pd.DataFrame) -> pd.DataFrame:
    if df.empty:
        return df
    tmp = df.copy()
    tmp["month"] = tmp["date"].str.slice(0, 7)
    agg = tmp.groupby("month")[["starts", "bugs_total", "refs", "spins",
                                "spin_resets", "promo", "new_users"]].sum().reset_index()
    agg = agg.rename(columns={"bugs_total": "bugs"})
    agg["date"] = agg["month"]
    return agg.sort_values("month")

def hourly_counts(days=None, actions=ACTIVITY_ACTIONS):
    ev = load_events()
    zeros = [0] * 24
    if ev.empty:
        return zeros
    ev = ev.dropna(subset=["_dt"])
    if ev.empty:
        return zeros
    ev = ev[ev["action"].isin(actions)]
    if days:
        ev = ev[ev["_dt"] >= _now() - timedelta(days=days)]
    if ev.empty:
        return zeros
    counts = ev["_dt"].dt.hour.value_counts()
    return [int(counts.get(h, 0)) for h in range(24)]

def funnel_stats():
    users = load_users()
    ev = load_events()
    sulki = load_sulki()
    players = set()
    if not users.empty:
        players = {int(x) for x in users["user_id"].dropna().tolist()}
    starts, active7 = set(), set()
    if not ev.empty:
        starts = {int(x) for x in ev.loc[ev["action"] == "start", "user_id"].dropna().tolist()}
        recent = ev[(ev["_dt"] >= _now() - timedelta(days=7))
                    & (ev["action"].isin(ACTIVITY_ACTIONS))]
        active7 = {int(x) for x in recent["user_id"].dropna().tolist()}
    refs = set()
    if not sulki.empty:
        refs = {int(x) for x in sulki["invited_user_id"].dropna().tolist()}
    return {
        "starts": len(starts),
        "players": len(players),
        "active7": len(active7),
        "refs": len(refs),
        "players_not_in_starts": len(players - starts) if starts else 0,
    }

def retention_stats():
    users = load_users()
    ev = load_events()
    empty = {"d1_num": 0, "d1_den": 0, "d7_num": 0, "d7_den": 0, "d1": 0.0, "d7": 0.0}
    if users.empty or ev.empty:
        return empty
    reg = users.copy()
    reg["reg_dt"] = pd.to_datetime(reg["reg_date"], errors="coerce")
    reg = reg.dropna(subset=["reg_dt", "user_id"])
    if reg.empty:
        return empty
    first = reg.groupby("user_id")["reg_dt"].min()
    act = ev[ev["action"].isin(PLAY_ACTIONS) & ev["_dt"].notna()][["user_id", "_dt"]].copy()
    act = act.dropna(subset=["user_id"])
    if act.empty:
        return empty
    m = act.merge(first.rename("reg_dt"), left_on="user_id", right_index=True, how="inner")
    if m.empty:
        return empty
    m["delta"] = (m["_dt"].dt.normalize() - m["reg_dt"].dt.normalize()).dt.days
    first_df = first.to_frame("reg_dt")
    today = pd.Timestamp(date.today())
    d1_den = int((first_df["reg_dt"].dt.normalize() <= today - pd.Timedelta(days=1)).sum())
    d7_den = int((first_df["reg_dt"].dt.normalize() <= today - pd.Timedelta(days=7)).sum())
    d1_users = set(m.loc[m["delta"] == 1, "user_id"].tolist())
    d7_users = set(m.loc[(m["delta"] >= 1) & (m["delta"] <= 7), "user_id"].tolist())
    d1_num = len(d1_users & set(first_df.index.tolist()))
    d7_num = len(d7_users & set(first_df.index.tolist()))
    return {
        "d1_num": d1_num, "d1_den": d1_den, "d7_num": d7_num, "d7_den": d7_den,
        "d1": (d1_num / d1_den * 100) if d1_den else 0.0,
        "d7": (d7_num / d7_den * 100) if d7_den else 0.0,
    }

def chat_aggregates():
    users = load_users()
    agg = {}
    if not users.empty:
        for _, r in users.iterrows():
            cid = _num(r["chat_id"], None)
            if cid is None:
                continue
            d = agg.setdefault(cid, {"players": 0, "bugs": 0, "last_event": None})
            d["players"] += 1
            d["bugs"] += collection_total(r["collection_json"])
    ev = load_events()
    if not ev.empty:
        e = ev[ev["chat_id"].notna() & ev["_dt"].notna()]
        for cid, grp in e.groupby("chat_id"):
            c = _num(cid, None)
            if c is None:
                continue
            d = agg.setdefault(c, {"players": 0, "bugs": 0, "last_event": None})
            last = grp["_dt"].max()
            if d["last_event"] is None or last > d["last_event"]:
                d["last_event"] = last
    return agg

def event_counts(limit=25):
    ev = load_events()
    if ev.empty:
        return []
    counts = ev["action"].astype(str).value_counts().head(limit)
    return [(action_label(a), int(n)) for a, n in counts.items()]

def all_chat_ids():
    ids = []
    chats = load_chats()
    if not chats.empty:
        for _, r in chats.iterrows():
            cid = _num(r["chat_id"], None)
            if cid is not None and _num(r["active"], 0) == 1:
                ids.append(cid)
    users = load_users()
    if not users.empty:
        for cid in users["chat_id"].dropna().unique().tolist():
            c = _num(cid, None)
            if c is not None:
                ids.append(c)
    return list(OrderedDict.fromkeys(ids))

# =====================================================================================
#                                    ГРАФИКИ
# =====================================================================================

def _chart_config(kind, labels, datasets, title):
    return {
        "type": kind,
        "data": {"labels": list(labels), "datasets": datasets},
        "options": {
            "title": {"display": True, "text": title, "fontSize": 15},
            "legend": {"display": len(datasets) > 1, "labels": {"fontSize": 11}},
            "scales": {"yAxes": [{"ticks": {"beginAtZero": True, "precision": 0}}]},
        },
    }

def chart_url(config, width=760, height=340):
    raw = json.dumps(config, ensure_ascii=False)
    return ("https://quickchart.io/chart?c=" + urllib.parse.quote(raw)
            + f"&w={width}&h={height}&bkg=white")

def _line_dataset(label, values, color):
    return {"label": label, "data": [int(v) for v in values], "borderColor": color,
            "backgroundColor": color + "33", "fill": True, "tension": 0.3,
            "pointRadius": 2, "borderWidth": 2}

def _bar_dataset(label, values, color):
    return {"label": label, "data": [int(v) for v in values],
            "backgroundColor": color, "borderColor": color, "borderWidth": 1}

async def send_chart(ctx, config, caption, fallback_text=""):
    """Отправляет график картинкой по URL; при сбое — текстовую таблицу."""
    try:
        await reply(ctx, cap_with_footer(caption), image=chart_url(config))
        return True
    except Exception as e:
        logger.warning("Не удалось отправить график: %s", e)
    text = f"{caption}\n\n{fallback_text or 'График временно недоступен.'}"
    await reply_analytics(ctx, text)
    return False

# =====================================================================================
#                        СПИСОК КОМАНД АНАЛИТИКИ (ПОДПИСЬ)
# =====================================================================================

ANALYTICS_COMMANDS = [
    "/stats", "/fullreport", "/ex", "/exall", "/hours", "/starts",
    "/funnel", "/retention", "/cmdstats", "/chats", "/groups",
    "/topgroups", "/promos", "/events", "/globaltop",
]

_ANALYTICS_FOOTER = (
    "━━━━━━━━━━━━━━━━━━━━\n"
    "📊 <b>Другие команды аналитики:</b>\n"
    + " · ".join(f"<code>{c}</code>" for c in ANALYTICS_COMMANDS)
)

def analytics_footer() -> str:
    return _ANALYTICS_FOOTER

def with_footer(text: str) -> str:
    return f"{text}\n\n{_ANALYTICS_FOOTER}"

def cap_with_footer(caption: str, limit: int = MAX_TEXT) -> str:
    footer = _ANALYTICS_FOOTER
    if len(caption) + len(footer) + 2 <= limit:
        return caption + "\n\n" + footer
    room = max(0, limit - len(footer) - 3)
    return balance_html(caption[:room].rstrip()) + "\n\n" + footer

def _parts_with_footer(text: str, limit: int = MAX_TEXT):
    footer = _ANALYTICS_FOOTER
    if len(text) + len(footer) + 2 <= limit:
        return [text + "\n\n" + footer]
    body = split_text(text, max(500, limit - len(footer) - 2))
    for i in range(len(body) - 1, -1, -1):
        if len(body[i]) + len(footer) + 2 <= MAX_LIMIT:
            body[i] = body[i] + "\n\n" + footer
            return body
    body.append(footer)
    return body

async def reply_analytics(ctx, text: str, limit: int = MAX_TEXT):
    for part in _parts_with_footer(text, limit):
        await reply(ctx, balance_html(part))

async def _reply_plain(ctx, text: str):
    for part in split_text(text):
        await reply(ctx, balance_html(part))

async def log_admin_cmd(ctx, name: str):
    try:
        log_event(ctx.user_id, ctx.chat_id, f"cmd_{name}")
    except Exception:
        pass

async def refresh_member_counts(chat_ids, limit=150, concurrency=8):
    result = {}
    ids = [int(c) for c in chat_ids][:limit]
    if not ids:
        return result
    sem = asyncio.Semaphore(concurrency)
    async def one(cid):
        async with sem:
            try:
                info = await API.chat_info(cid)
                n = info.get("participants_count")
                result[cid] = int(n) if n else None
            except Exception:
                result[cid] = None
    await asyncio.gather(*(one(c) for c in ids))
    return result

# =====================================================================================
#                              КОНТЕКСТ СОБЫТИЯ
# =====================================================================================

class Ctx:
    __slots__ = ("chat_id", "chat_type", "user_id", "first_name", "name", "username",
                 "text", "args", "mid", "reply_to", "callback_id", "data", "is_callback")
    def __init__(self, chat_id=0, chat_type="dialog", user_id=0, first_name="",
                 name="", username="", text="", args=None, mid="", reply_to=None,
                 callback_id="", data="", is_callback=False):
        self.chat_id = int(chat_id or 0)
        self.chat_type = chat_type or "dialog"
        self.user_id = int(user_id or 0)
        self.first_name = first_name or name or f"id{user_id}"
        self.name = name or first_name or f"id{user_id}"
        self.username = username or ""
        self.text = text or ""
        self.args = list(args or [])
        self.mid = mid or ""
        self.reply_to = reply_to or None
        self.callback_id = callback_id or ""
        self.data = data or ""
        self.is_callback = bool(is_callback)
    @property
    def is_group(self):
        return self.chat_type == "chat"
    @property
    def is_dm(self):
        return self.chat_type == "dialog"
    @property
    def is_admin(self):
        return self.user_id == ADMIN_ID
    @property
    def display(self):
        return self.first_name or self.name or f"id{self.user_id}"

def _user_ctx(user, chat_id, chat_type, text="", args=None, mid="", reply_to=None):
    user = user or {}
    first = user.get("first_name") or ""
    name = " ".join(x for x in (user.get("first_name"), user.get("last_name")) if x)
    return Ctx(chat_id=chat_id, chat_type=chat_type, user_id=user.get("user_id") or 0,
               first_name=first, name=name or first, username=user.get("username") or "",
               text=text, args=args, mid=mid, reply_to=reply_to)

def parse_command(text):
    text = (text or "").strip()
    if not text.startswith("/"):
        return None, []
    parts = text.split()
    cmd = parts[0][1:].split("@")[0].lower()
    return cmd, parts[1:]

# =====================================================================================
#                              ИГРОВЫЕ КОМАНДЫ
# =====================================================================================

async def cmd_start(ctx):
    payload = ctx.args[0].strip() if ctx.args else ""
    # --- 1. Промокод через диплинк: max.ru/bot?start=promo_CODE ---
    if payload.lower().startswith("promo_"):
        return await handle_promo_claim(ctx, payload[6:].upper())
    # --- 2. Обычная реферальная ссылка ---
    if payload and ctx.is_dm:
        try:
            referrer_id = int(re.sub(r"\D", "", payload) or 0)
        except Exception:
            referrer_id = 0
        if referrer_id and referrer_id != ctx.user_id:
            users_df = load_users()
            ref_groups = (users_df[users_df["user_id"] == referrer_id]
                          if not users_df.empty else users_df)
            if not ref_groups.empty:
                ref_groups = ref_groups.copy()
                ref_groups["_lt"] = pd.to_datetime(ref_groups["last_command_time"],
                                                   errors="coerce")
                ref_groups = ref_groups.sort_values("_lt", ascending=False)
                target_chat_id = _num(ref_groups.iloc[0]["chat_id"], None)
                ref_username = ref_groups.iloc[0]["username"]
                if target_chat_id is not None:
                    is_new_ref = record_referral(referrer_id, ctx.user_id, target_chat_id,
                                                 bot_link(str(referrer_id)))
                    if is_new_ref:
                        bug_list = get_bug_list()
                        if bug_list:
                            for _ in range(3):
                                add_bug_to_user(referrer_id, ref_username, target_chat_id,
                                                random.choice(bug_list))
                        reset_cooldown_in_chat(target_chat_id)
                        log_event(referrer_id, target_chat_id, "ref_success", "3 bugs")
                        msg = (
                            f"🎁 <b>Реферальная программа!</b>\n\n"
                            f"Пользователь {mention(ctx.display)} перешёл по ссылке.\n"
                            f"Пригласивший {mention(ref_username or referrer_id)} "
                            f"получает <b>3 бонусных жука</b>!\n"
                            f"⚡ У <b>всей группы</b> сброшен кулдаун!"
                        )
                        try:
                            await API.send(chat_id=target_chat_id, text=msg,
                                           kb=player_quick_kb())
                        except Exception:
                            pass
                    await reply(
                        ctx,
                        f"👋 Привет, {esc(ctx.first_name)}!\n\nТы перешёл по приглашению!\n"
                        f"Добавь меня в свою группу и начинай ловить жуков: /bugs\n\n"
                        "📌 В группе: «Участники» → «Добавить участников» → выбери меня → "
                        "дай права администратора («Читать все сообщения» и «Писать»).")
                    log_event(ctx.user_id, ctx.chat_id, "start", "ref")
                    return
    log_event(ctx.user_id, ctx.chat_id, "start", "ref" if payload else "direct")
    if ctx.is_dm:
        nick = API.username or BOT_USERNAME
        nick_line = (f"Найдите меня по нику <b>@{esc(nick)}</b>.\n"
                     if nick else "Найдите меня по названию «Жук-Бот».\n")
        text = (
            f"Привет! Я <b>Жук-Бот</b> — бот для чатов.\n"
            f"Смысл бота: раз в {COOLDOWN_HOURS} часов игрок может прописать /bugs "
            f"и получить случайного жука.\n\n"
            "📌 <b>Как добавить меня в группу:</b>\n"
            "1. Откройте нужную группу в MAX.\n"
            "2. Нажмите «Участники» → «Добавить участников» (или «+»).\n"
            f"3. {nick_line}"
            "4. Назначьте меня <b>администратором</b> и включите права "
            "«Читать все сообщения» и «Писать».\n\n"
            "⚠️ Без прав администратора MAX не передаёт боту сообщения из группы, "
            "поэтому /bugs и /spin работать не будут.\n\n"
            "Вопросы: /help"
        )
        await reply(ctx, text)
    elif ctx.is_group:
        await ensure_chat(ctx.chat_id, ctx.chat_type, user_id=ctx.user_id)
        await reply(ctx, f"👋 Привет, {esc(ctx.first_name)}! Напиши /bugs!")

async def cmd_bugs(ctx):
    if not ctx.is_group:
        await reply(ctx, "Эта команда работает только в группах!")
        return
    await ensure_chat(ctx.chat_id, ctx.chat_type, user_id=ctx.user_id)
    users = load_users()
    user_row = (users[(users["user_id"] == ctx.user_id) & (users["chat_id"] == ctx.chat_id)]
                if not users.empty else users)
    if not user_row.empty:
        last_time = parse_dt(user_row.iloc[0]["last_command_time"])
        if last_time and _now() - last_time < timedelta(hours=COOLDOWN_HOURS):
            remaining = timedelta(hours=COOLDOWN_HOURS) - (_now() - last_time)
            hours = int(remaining.total_seconds() // 3600)
            minutes = int((remaining.total_seconds() % 3600) // 60)
            await reply(
                ctx,
                f"⏳ Кулдаун! Следующий жук через {hours} ч. {minutes} мин.\n\n"
                f"🎁 /ref — за каждого приглашённого друга даём 3 жука "
                f"и сбрасываем кулдаун всей группе.\n"
                f"🎡 Или попробуй /spin — шанс {int(SPIN_RESET_CHANCE * 100)}% "
                f"сбросить кулдаун группы.")
            return
    bug_list = get_bug_list()
    if not bug_list:
        await reply(ctx, "База пуста.")
        return
    random_bug = random.choice(bug_list)
    if len(bug_list) > 1:
        ev = load_events()
        if not ev.empty:
            mine = ev[(ev["user_id"] == ctx.user_id) & (ev["action"] == "bugs_command")]
            mine = mine.dropna(subset=["_dt"])
            if not mine.empty:
                last_bug = str(mine.sort_values("_dt").iloc[-1]["bug_name"]).strip()
                if last_bug and last_bug == random_bug:
                    random_bug = random.choice([b for b in bug_list if b != last_bug])
    add_bug_to_user(ctx.user_id, ctx.username or ctx.display, ctx.chat_id, random_bug)
    log_event(ctx.user_id, ctx.chat_id, "bugs_command", random_bug)
    update_daily_analytics("bugs")
    caption = (f"🎉 {mention(ctx.display)}, ты поймал <b>{esc(random_bug)}</b>!\n\n"
               f"Он добавлен в твою коллекцию. Следующая попытка через {COOLDOWN_HOURS} ч.")
    image_path = get_bug_image_path(random_bug)
    if image_path:
        try:
            await reply(ctx, caption, image=image_path)
            return
        except Exception as e:
            logger.warning("Не удалось отправить картинку жука: %s", e)
    await reply(ctx, caption)

async def cmd_ref(ctx):
    ref_link = bot_link(str(ctx.user_id))
    text = (f"🎁 <b>Твоя реферальная ссылка:</b>\n\n<code>{ref_link}</code>\n\n"
            f"Отправь её другу. Как только он перейдёт по ней и запустит бота, ты "
            f"<b>сразу получишь 3 бонусных жука</b>!")
    kb = kb_rows([[btn_copy("📋 Скопировать ссылку", ref_link),
                   btn_link("🔗 Открыть бота", ref_link)]])
    await reply(ctx, text, kb)

async def cmd_profile(ctx):
    if not ctx.is_group:
        await reply(ctx, "👤 Профиль доступен в группе — напиши /profile там, где есть бот.")
        return
    users = load_users()
    user_row = (users[(users["user_id"] == ctx.user_id) & (users["chat_id"] == ctx.chat_id)]
                if not users.empty else users)
    if user_row.empty:
        await reply(ctx, "У тебя пока нет жуков. Напиши /bugs!")
        return
    collection = collection_dict(user_row.iloc[0]["collection_json"])
    total_bugs = sum(collection.values())
    text = (f"👤 <b>Профиль {esc(ctx.first_name)}</b>\n\n"
            f"🐞 Всего собрано: <b>{total_bugs}</b>\n"
            f"📦 Уникальных видов: <b>{len(collection)}</b>\n\n<b>Твоя коллекция:</b>\n")
    for bug, count in sorted(collection.items(), key=lambda x: x[1], reverse=True)[:10]:
        text += f"• {esc(bug)} — {count} шт.\n"
    await reply(ctx, text)

def _leaderboard(users_df, chat_id=None, limit=10):
    if users_df.empty:
        return []
    df = users_df if chat_id is None else users_df[users_df["chat_id"] == chat_id]
    board = {}
    for _, row in df.iterrows():
        uid = _num(row["user_id"], None)
        if uid is None:
            continue
        name = str(row["username"]) if str(row["username"]).strip() not in ("", "nan") else f"id{uid}"
        entry = board.setdefault(uid, {"name": name, "total": 0})
        entry["total"] += collection_total(row["collection_json"])
        if name:
            entry["name"] = name
    return sorted(board.values(), key=lambda x: x["total"], reverse=True)[:limit]

def _medal(i):
    return "🥇" if i == 1 else "🥈" if i == 2 else "🥉" if i == 3 else f"{i}."

async def cmd_top(ctx):
    if not ctx.is_group:
        await reply(ctx, "🏆 Топ считается по группе — напиши /top в чате с ботом.")
        return
    board = _leaderboard(load_users(), ctx.chat_id, 10)
    if not board:
        return
    text = "🏆 <b>Топ охотников за жуками:</b>\n\n"
    for i, data in enumerate(board, 1):
        text += f"{_medal(i)} {esc(data['name'])} — {data['total']} жуков\n"
    await reply(ctx, text)

async def cmd_help(ctx):
    text = (
        "🐞 <b>Охота на жуков — Справка</b>\n\n"
        "📜 <b>Доступные команды:</b>\n"
        f"• /bugs — Поймать жука (раз в {COOLDOWN_HOURS} часов, только в группе)\n"
        f"• /spin — Прокрутка: 1 раз в {SPIN_COOLDOWN_HOURS} ч на группу, "
        f"шанс {int(SPIN_RESET_CHANCE * 100)}% сбросить кулдаун всей группе\n"
        "• /promo КОД — Ввести промокод из розыгрыша (в личке с ботом)\n"
        "• /ref — Реферальная ссылка (+3 жука)\n"
        "• /profile — Моя коллекция\n"
        "• /top — Топ игроков группы\n"
        "• /help — Помощь\n\n"
        "👇 Нажми кнопку с нужной командой — она выполнится сразу.")
    await reply(ctx, text, kb_rows(player_help_rows()))

async def cmd_adminhelp(ctx):
    text = (
        "👑 <b>Команды администратора</b>\n\n"
        "📊 <b>Аналитика:</b>\n"
        "• /stats — Подробная статистика (рефералы исправлены)\n"
        "• /fullreport — Полный TXT-отчёт по всем метрикам\n"
        "• /ex — Графики за 7 дней\n"
        "• /exall — Графики за всё время\n"
        "• /hours — Активность по часам\n"
        "• /starts — Нажатия /start и конверсия\n"
        "• /funnel — Воронка start → игра → реферал\n"
        "• /retention — Удержание D1 / D7\n"
        "• /cmdstats — Какие команды используют\n"
        "• /chats — Когда группы были добавлены\n"
        "• /groups — Список групп из базы\n"
        "• /topgroups — Топ групп по активности\n"
        "• /promos — Розыгрыши и промокоды\n"
        "• /events — Последние события журнала\n"
        "• /globaltop — Глобальный топ игроков\n\n"
        "🎁 <b>Розыгрыши:</b>\n"
        "• <code>/game 10 КОД</code> — создать розыгрыш (10 карточек)\n"
        "   Промокод активен сразу, бот спросит про рассылку по чатам\n\n"
        "🛠 <b>Управление:</b>\n"
        "• /an (ответом) — Рассылка\n"
        "• /do — Скачать базы данных\n"
        "• /deluser (ответом) — Удалить юзера\n"
        "• /del — ОЧИСТИТЬ ВСЕ БАЗЫ\n"
        "• /fixbugs — Перекачать жуков")
    await reply(ctx, with_footer(text))

# =====================================================================================
#                            АНАЛИТИКА: ОСНОВНЫЕ ОТЧЁТЫ
# =====================================================================================

async def cmd_stats(ctx):
    await log_admin_cmd(ctx, "stats")
    msg = await reply(ctx, "⏳ Собираю статистику...")
    users = load_users()
    events = load_events()
    sulki = load_sulki()
    chats = load_chats()
    analytics = _read_csv(ANALYTICS_FILE, ANALYTICS_COLUMNS)
    total_records = len(users)
    unique_players = int(users["user_id"].nunique()) if not users.empty else 0
    chat_ids = []
    if not chats.empty:
        chat_ids = [c for c in (_num(x, None) for x in chats["chat_id"].tolist()) if c]
    if not users.empty:
        for c in users["chat_id"].dropna().unique().tolist():
            n = _num(c, None)
            if n is not None:
                chat_ids.append(n)
    chat_ids = list(OrderedDict.fromkeys(chat_ids))
    counts = await refresh_member_counts(chat_ids)
    update_member_counts(counts)
    total_people = sum(v for v in counts.values() if v)
    active_groups = sum(1 for v in counts.values() if v)
    dead_groups = sum(1 for v in counts.values() if v is None)
    refs_unique = int(sulki["invited_user_id"].dropna().nunique()) if not sulki.empty else 0
    ref_events = refs_7d = 0
    if not events.empty:
        ref_events = int((events["action"] == "ref_success").sum())
        refs_7d = int(((events["action"] == "ref_success")
                       & (events["_dt"] >= _now() - timedelta(days=7))).sum())
    ref_top = []
    if not sulki.empty:
        valid = sulki.dropna(subset=["user_id"])
        if not valid.empty:
            grp = valid.groupby("user_id").size().sort_values(ascending=False).head(3)
            name_map = {}
            if not users.empty:
                for _, r in users.iterrows():
                    uid = _num(r["user_id"], None)
                    if uid is not None and uid not in name_map:
                        name_map[uid] = str(r["username"])
            for uid, cnt in grp.items():
                ref_top.append((name_map.get(_num(uid, 0), f"id{uid}"), int(cnt)))
    bugs_total = bugs_7d = bugs_today = 0
    if not events.empty:
        bugs_total = int((events["action"] == "bugs_command").sum())
        bugs_7d = int(((events["action"] == "bugs_command")
                       & (events["_dt"] >= _now() - timedelta(days=7))).sum())
        today_edge = _now().replace(hour=0, minute=0, second=0, microsecond=0)
        bugs_today = int(((events["action"] == "bugs_command")
                          & (events["_dt"] >= today_edge)).sum())
    if bugs_total == 0 and not analytics.empty:
        bugs_total = int(pd.to_numeric(analytics["bugs_clicked"], errors="coerce").fillna(0).sum())
    starts_total = starts_7d = 0
    if not events.empty:
        starts_total = int((events["action"] == "start").sum())
        starts_7d = int(((events["action"] == "start")
                         & (events["_dt"] >= _now() - timedelta(days=7))).sum())
    dau = 0
    if not events.empty:
        today_edge = _now().replace(hour=0, minute=0, second=0, microsecond=0)
        recent = events[(events["_dt"] >= today_edge)
                        & (events["action"].isin(ACTIVITY_ACTIONS))]
        dau = int(recent["user_id"].nunique())
    peak_hour = hourly_counts(7)
    peak = max(range(24), key=lambda h: peak_hour[h]) if any(peak_hour) else 0
    spins = load_spins()
    spins_total = int(spins["total_spins"].sum()) if not spins.empty else 0
    resets_total = int(spins["total_resets"].sum()) if not spins.empty else 0
    promos = load_promos()
    claims = load_claims()
    promos_total = len(promos)
    promos_active = int((promos["status"] == "active").sum()) if not promos.empty else 0
    claims_total = len(claims)
    conversion = (unique_players / total_people * 100) if total_people else 0
    avg_bugs = (bugs_total / unique_players) if unique_players else 0
    text = (
        "📈 <b>ПОЛНАЯ СТАТИСТИКА БОТА</b>\n\n"
        "👥 <b>Аудитория:</b>\n"
        f"• Людей в группах (реально): <b>{total_people}</b>\n"
        f"• Активных групп: <b>{active_groups}</b>\n"
        f"• Групп с ошибкой доступа: <b>{dead_groups}</b>\n"
        f"• Всего групп в реестре: <b>{len(chat_ids)}</b>\n\n"
        "🎮 <b>Вовлечённость:</b>\n"
        f"• Уникальных игроков: <b>{unique_players}</b>\n"
        f"• Всего записей в базе: <b>{total_records}</b>\n"
        f"• Конверсия в игру: <b>{conversion:.2f}%</b>\n"
        f"• Активных сегодня / за 7 дней: <b>{dau}</b> / <b>{funnel_stats()['active7']}</b>\n"
        f"• Среднее жуков на игрока: <b>{avg_bugs:.1f}</b>\n\n"
        "🔗 <b>Рефералы:</b>\n"
        f"• Уникальных приглашённых: <b>{refs_unique}</b>\n"
        f"• Реф-событий в журнале (включая старые): <b>{ref_events}</b>\n"
        f"• Успешных за 7 дней: <b>{refs_7d}</b>\n")
    if ref_top:
        text += "• Топ пригласивших: " + ", ".join(f"{esc(n)} — {c}" for n, c in ref_top) + "\n"
    text += (
        "\n🚀 <b>Запуски /start:</b>\n"
        f"• Всего нажатий: <b>{starts_total}</b>\n"
        f"• За 7 дней: <b>{starts_7d}</b>\n"
        f"• Конверсия start → игра: "
        f"<b>{min(100.0, funnel_stats()['players'] / starts_total * 100) if starts_total else 0:.1f}%</b>\n\n"
        "🐞 <b>Игровой процесс:</b>\n"
        f"• Всего нажатий /bugs: <b>{bugs_total}</b>\n"
        f"• За 7 дней: <b>{bugs_7d}</b>\n"
        f"• Сегодня: <b>{bugs_today}</b>\n"
        f"• Пиковый час (7 дней): <b>{peak:02d}:00–{peak:02d}:59</b>\n\n"
        "🎡 <b>Спины:</b>\n"
        f"• Прокруток: <b>{spins_total}</b>\n"
        f"• Сбросов кулдауна группы: <b>{resets_total}</b>\n\n"
        "🎁 <b>Розыгрыши:</b>\n"
        f"• Создано: <b>{promos_total}</b> (активных: {promos_active})\n"
        f"• Активаций промокодов: <b>{claims_total}</b>\n")
    parts = [balance_html(p) for p in _parts_with_footer(text)]
    try:
        await API.edit(msg.get("body", {}).get("mid") or msg.get("mid"), parts[0])
        for part in parts[1:]:
            await reply(ctx, part)
    except Exception:
        for part in parts:
            await reply(ctx, part)

# =====================================================================================
#                                 ПОЛНЫЙ ОТЧЁТ
# =====================================================================================

async def build_full_report() -> str:
    now = _now()
    users = load_users()
    events = load_events()
    sulki = load_sulki()
    chats = load_chats()
    claims = load_claims()
    promos = load_promos()
    spins = load_spins()
    analytics = _read_csv(ANALYTICS_FILE, ANALYTICS_COLUMNS)
    agg = chat_aggregates()
    table = daily_table(None)
    hourly = hourly_counts(None)
    hourly7 = hourly_counts(7)
    funnel = funnel_stats()
    retention = retention_stats()
    chat_ids = []
    if not chats.empty:
        chat_ids = [c for c in (_num(x, None) for x in chats["chat_id"].tolist()) if c]
    if not users.empty:
        for c in users["chat_id"].dropna().unique().tolist():
            n = _num(c, None)
            if n is not None:
                chat_ids.append(n)
    chat_ids = list(OrderedDict.fromkeys(chat_ids))
    live = await refresh_member_counts(chat_ids, limit=300, concurrency=6)
    update_member_counts(live)
    unique_players = int(users["user_id"].nunique()) if not users.empty else 0
    bugs_total = int((events["action"] == "bugs_command").sum()) if not events.empty else 0
    if bugs_total == 0 and not analytics.empty:
        bugs_total = int(pd.to_numeric(analytics["bugs_clicked"], errors="coerce").fillna(0).sum())
    starts_total = int((events["action"] == "start").sum()) if not events.empty else 0
    refs_unique = int(sulki["invited_user_id"].dropna().nunique()) if not sulki.empty else 0
    ref_events = int((events["action"] == "ref_success").sum()) if not events.empty else 0
    total_people = sum(v for v in live.values() if v)
    R = ["=" * 64,
         "ПОЛНЫЙ ОТЧЁТ ПО БОТУ «ОХОТА НА ЖУКОВ»",
         f"Дата генерации: {now.strftime('%Y-%m-%d %H:%M:%S')}",
         "=" * 64, ""]
    R += ["--- 1. ОБЩАЯ СВОДКА ---",
          f"Записей игроков (строк в Users.csv): {len(users)}",
          f"Уникальных ID игроков: {unique_players}",
          f"Групп в реестре: {len(chat_ids)}",
          f"Людей в доступных группах: {total_people}",
          f"Всего нажатий /bugs: {bugs_total}",
          f"Всего нажатий /start: {starts_total}",
          f"Уникальных приглашённых (Sulki.csv): {refs_unique}",
          f"Реф-событий в журнале: {ref_events}",
          f"Прокруток /spin: {int(spins['total_spins'].sum()) if not spins.empty else 0}",
          f"Сбросов кулдауна спином: {int(spins['total_resets'].sum()) if not spins.empty else 0}",
          f"Розыгрышей создано: {len(promos)}",
          f"Активаций промокодов: {len(claims)}",
          f"Событий в журнале ex.csv: {len(events)}", ""]
    R += ["--- 2. ВОРОНКА (START -> ИГРА -> АКТИВНОСТЬ -> РЕФЕРАЛ) ---"]
    base = funnel["starts"] or funnel["players"] or 1
    for label, value in (("Нажали /start", funnel["starts"]),
                         ("Зашли в игру (/bugs)", funnel["players"]),
                         ("Активны за 7 дней", funnel["active7"]),
                         ("Привели реферала", funnel["refs"])):
        pct = value / base * 100
        bar = "█" * max(0, min(20, int(round(pct / 5))))
        R.append(f"{label}: {value} ({pct:.1f}%) {bar}")
    if funnel["starts"] == 0:
        R += ["Примечание: события /start начали писаться только с этой версии,",
              "поэтому у старых данных воронка может быть неполной."]
    R.append("")
    R += ["--- 3. УДЕРЖАНИЕ (RETENTION) ---",
          f"D1 (вернулись на следующий день): {retention['d1_num']} из "
          f"{retention['d1_den']} = {retention['d1']:.1f}%",
          f"D7 (вернулись в течение 7 дней): {retention['d7_num']} из "
          f"{retention['d7_den']} = {retention['d7']:.1f}%", ""]
    R += ["--- 4. АКТИВНОСТЬ ПО ЧАСАМ (время сервера) ---",
          f"{'Час':>5} | {'всего':>7} | {'7 дней':>7}"]
    for h in range(24):
        R.append(f"{h:02d}:00 | {hourly[h]:>7} | {hourly7[h]:>7}")
    if any(hourly):
        R.append(f"Пиковый час за всё время: {max(range(24), key=lambda h: hourly[h]):02d}:00")
    R.append("")
    R += ["--- 5. АКТИВНОСТЬ ПО ДНЯМ (последние 30) ---",
          f"{'Дата':<12}| {'start':>6} | {'bugs':>6} | {'новые':>6} | "
          f"{'реф':>4} | {'spin':>5} | {'промо':>5}"]
    if isinstance(table, pd.DataFrame) and not table.empty:
        for _, row in table.tail(30).iterrows():
            R.append(f"{str(row['date']):<12}| {int(row['starts']):>6} | "
                     f"{int(row['bugs_total']):>6} | {int(row['new_users']):>6} | "
                     f"{int(row['refs']):>4} | {int(row['spins']):>5} | "
                     f"{int(row['promo']):>5}")
    else:
        R.append("Нет данных.")
    R.append("")
    R.append("--- 6. ИНФОРМАЦИЯ ПО ГРУППАМ ---")
    rows = []
    if not chats.empty:
        for _, c in chats.iterrows():
            cid = _num(c["chat_id"], None)
            if cid is None:
                continue
            a = agg.get(cid, {})
            members = live.get(cid)
            if members is None:
                members = _num(c["member_count"], 0) or None
            rows.append({
                "cid": cid,
                "title": str(c["title"]) if str(c["title"]).strip() not in ("", "nan") else "Без названия",
                "added": str(c["added_at"] or c["first_seen_at"]),
                "active": _num(c["active"], 0),
                "members": members,
                "players": a.get("players", 0),
                "bugs": a.get("bugs", 0)})
    for cid in chat_ids:
        if all(r["cid"] != cid for r in rows):
            a = agg.get(cid, {})
            rows.append({"cid": cid, "title": "Нет в реестре", "added": "",
                         "active": 1, "members": live.get(cid), "players": a.get("players", 0),
                         "bugs": a.get("bugs", 0)})
    rows.sort(key=lambda r: r["bugs"], reverse=True)
    for r in rows:
        R += [f"Группа: {r['title']} (ID: {r['cid']})",
              f" - Людей в чате: {r['members'] if r['members'] is not None else '?'}",
              f" - Игроков в базе: {r['players']}",
              f" - Поймано жуков: {r['bugs']}",
              f" - Добавлена: {fmt_dt(r['added'])}",
              f" - Статус: {'активна' if r['active'] == 1 else 'бот удалён'}",
              "-" * 30]
    R += [f"ИТОГО людей во всех доступных группах: {total_people}", ""]
    R.append("--- 7. КОГДА ГРУППЫ БЫЛИ ДОБАВЛЕНЫ ---")
    dated = []
    if not chats.empty:
        for _, c in chats.iterrows():
            cid = _num(c["chat_id"], None)
            if cid is None:
                continue
            added_raw = str(c["added_at"]).strip()
            dt = parse_dt(added_raw) or parse_dt(c["first_seen_at"])
            dated.append((dt, cid, str(c["title"]), added_raw != ""))
    dated.sort(key=lambda x: (x[0] is None, -(x[0].timestamp() if x[0] else 0)))
    for dt, cid, title, exact in dated:
        if dt is None:
            R.append(f"ID {cid} — дата неизвестна (старая база)")
        else:
            approx = "" if exact else " (приблизительно, по регистрации игроков)"
            R.append(f"{dt.strftime('%d.%m.%Y %H:%M')} — {title or 'Без названия'} "
                     f"(ID: {cid}){approx}")
    if not dated:
        R.append("Нет данных.")
    R.append("")
    R.append("--- 8. ГЛОБАЛЬНЫЙ ТОП ИГРОКОВ (ТОП-50) ---")
    leaders = _leaderboard(users, None, 50)
    if leaders:
        for i, data in enumerate(leaders, 1):
            R.append(f"{i}. {data['name']} — {data['total']} жуков")
    else:
        R.append("Нет игроков.")
    R.append("")
    R.append("--- 9. ИСПОЛЬЗОВАНИЕ КОМАНД / СОБЫТИЯ ---")
    for label, cnt in event_counts(40):
        R.append(f"{label}: {cnt}")
    R.append("")
    R.append("--- 10. РОЗЫГРЫШИ И ПРОМОКОДЫ ---")
    if promos.empty:
        R.append("Розыгрышей ещё не было.")
    else:
        for _, p in promos.iterrows():
            R.append(f"Код: {p['code']} | карточек: {_num(p['amount'])} | "
                     f"осталось: {_num(p['winners_left'])} | статус: {p['status']}")
            R.append(f"  создан: {fmt_dt(p['created_at'])} | анонс: {fmt_dt(p['announced_at'])}")
        R += ["", "Активации:"]
        for _, c in claims.iterrows():
            R.append(f"  {c['code']}: {c['username']} (ID {c['user_id']}) — "
                     f"{c['bug_name']} в чате {c['chat_id']} ({fmt_dt(c['claimed_at'])})")
    R.append("")
    R.append("--- 11. СПИНЫ (/spin) ---")
    if spins.empty:
        R.append("Спинов ещё не было.")
    else:
        for _, s in spins.iterrows():
            R.append(f"Чат {s['chat_id']}: прокруток {_num(s['total_spins'])}, "
                     f"сбросов {_num(s['total_resets'])}, последний {fmt_dt(s['last_spin_at'])}")
    R.append("")
    R.append("--- 12. СЫРЫЕ ДАННЫЕ analytics.csv ---")
    if analytics.empty:
        R.append("Нет данных.")
    else:
        for _, row in analytics.iterrows():
            R.append(f"{row['date']}: /bugs = {_num(row['bugs_clicked'])}, "
                     f"новых юзеров = {_num(row['new_users'])}")
    R.append("")
    R.append("--- 13. ПОСЛЕДНИЕ 100 СОБЫТИЙ ex.csv ---")
    if events.empty:
        R.append("Нет данных.")
    else:
        tail = events.dropna(subset=["_dt"]).sort_values("_dt").tail(100)
        for _, e in tail.iterrows():
            R.append(f"{e['_dt'].strftime('%Y-%m-%d %H:%M:%S')} | "
                     f"{str(e['action']):<14} | user {fmt_id(e['user_id'])} | "
                     f"chat {fmt_id(e['chat_id'])} | {e['bug_name']}")
    R.append("")
    R += ["--- 14. КОМАНДЫ АНАЛИТИКИ ---",
          " · ".join(ANALYTICS_COMMANDS), "", "=" * 64,
          "КОНЕЦ ОТЧЁТА", "=" * 64]
    return "\n".join(R)

async def cmd_fullreport(ctx):
    await log_admin_cmd(ctx, "fullreport")
    msg = await reply(ctx, "📦 Генерирую полный отчёт (свежие данные по группам)... "
                           "Пожалуйста, подождите.")
    mid = (msg.get("body") or {}).get("mid") or msg.get("mid")
    try:
        report = await build_full_report()
    except Exception as e:
        logger.exception("fullreport error")
        try:
            await API.edit(mid, f"❌ Ошибка при сборке отчёта: {e}")
        except Exception:
            await reply(ctx, f"❌ Ошибка при сборке отчёта: {e}")
        return
    with open(REPORT_FILE, "w", encoding="utf-8") as f:
        f.write(report)
    try:
        await API.edit(mid, "✅ Отчёт готов! Отправляю файл...")
    except Exception:
        await reply(ctx, "✅ Отчёт готов! Отправляю файл...")
    caption = cap_with_footer("📊 <b>Полная выгрузка данных</b>\n"
                              f"Строк в отчёте: {len(report.splitlines())}")
    try:
        await reply(ctx, caption, file=(REPORT_FILE, "Full_Analytics.txt"))
    except Exception as e:
        logger.exception("send report failed")
        await reply(ctx, f"❌ Не удалось отправить файл: {e}")

# =====================================================================================
#                                ГРАФИКИ / КОМАНДЫ
# =====================================================================================

def _short_labels(df):
    labels = []
    for d in df["date"].tolist():
        s = str(d)
        labels.append(s[8:10] + "." + s[5:7] if len(s) >= 10 else s)
    return labels

def _table_fallback(labels, values, what):
    lines = [f"• {lab}: {int(v)} {what}" for lab, v in zip(labels, values)]
    return "\n".join(lines[-15:]) if lines else "Нет данных."

async def cmd_ex(ctx):
    await log_admin_cmd(ctx, "ex")
    df = daily_table(7)
    labels = _short_labels(df)
    bugs, new_users, starts = df["bugs_total"].tolist(), df["new_users"].tolist(), df["starts"].tolist()
    cap1 = (f"📈 <b>Активность за 7 дней</b>\n"
            f"Жуков: <b>{sum(int(x) for x in bugs)}</b> · "
            f"Новых игроков: <b>{sum(int(x) for x in new_users)}</b> · "
            f"Стартов: <b>{sum(int(x) for x in starts)}</b>")
    await send_chart(ctx, _chart_config("line", labels,
                                        [_line_dataset("Нажатий /bugs", bugs, "#36a64f")],
                                        "Нажатия /bugs за 7 дней"),
                     cap1, fallback_text=_table_fallback(labels, bugs, "/bugs"))
    cap2 = f"📊 <b>Прирост игроков за 7 дней</b>\nВсего новых: <b>{sum(int(x) for x in new_users)}</b>"
    await send_chart(ctx, _chart_config("bar", labels,
                                        [_bar_dataset("Новые игроки", new_users, "#007bff")],
                                        "Прирост игроков за 7 дней"),
                     cap2, fallback_text=_table_fallback(labels, new_users, "новых"))

async def cmd_exall(ctx):
    await log_admin_cmd(ctx, "exall")
    df = daily_table(None)
    if df.empty:
        await reply_analytics(ctx, "📭 Данных пока нет.")
        return
    monthly = len(df) > 45
    if monthly:
        df = monthly_table(df)
        labels = df["date"].tolist()
    else:
        labels = _short_labels(df)
    bugs, new_users = df["bugs_total"].tolist(), df["new_users"].tolist()
    cap1 = (f"📈 <b>Активность за всё время</b>\n"
            f"Жуков всего: <b>{sum(int(x) for x in bugs)}</b>")
    await send_chart(ctx, _chart_config("bar" if monthly else "line", labels,
                                        [_bar_dataset("Нажатий /bugs", bugs, "#36a64f")],
                                        "Нажатия /bugs за всё время"),
                     cap1, fallback_text=_table_fallback(labels, bugs, "/bugs"))
    cap2 = (f"📊 <b>Прирост игроков за всё время</b>\n"
            f"Всего новых: <b>{sum(int(x) for x in new_users)}</b>")
    await send_chart(ctx, _chart_config("bar", labels,
                                        [_bar_dataset("Новые игроки", new_users, "#007bff")],
                                        "Прирост игроков за всё время"),
                     cap2, fallback_text=_table_fallback(labels, new_users, "новых"))

async def cmd_hours(ctx):
    await log_admin_cmd(ctx, "hours")
    all_hours, week = hourly_counts(None), hourly_counts(7)
    labels = [f"{h:02d}:00" for h in range(24)]
    total = sum(all_hours)
    peak = max(range(24), key=lambda h: all_hours[h]) if total else 0
    best_week = max(range(24), key=lambda h: week[h]) if sum(week) else 0
    quiet = min(range(24), key=lambda h: all_hours[h]) if total else 0
    text = ("🕒 <b>АКТИВНОСТЬ ПО ЧАСАМ</b>\n\n"
            f"• Всего событий: <b>{total}</b>\n"
            f"• Пиковый час (всё время): <b>{peak:02d}:00–{peak:02d}:59</b>\n"
            f"• Пиковый час (7 дней): <b>{best_week:02d}:00–{best_week:02d}:59</b>\n"
            f"• Самый тихий час: <b>{quiet:02d}:00</b>\n\n"
            "<i>Учитываются /start, /bugs, /spin и активации промокодов. "
            "Время — по часовому поясу сервера.</i>")
    await reply_analytics(ctx, text)
    await send_chart(ctx, _chart_config("bar", labels,
                                        [_bar_dataset("События", week, "#ff9800")],
                                        "Активность по часам (7 дней)"),
                     "🕒 <b>За последние 7 дней</b>",
                     fallback_text=_table_fallback(labels, week, "соб."))
    await send_chart(ctx, _chart_config("bar", labels,
                                        [_bar_dataset("События", all_hours, "#9c27b0")],
                                        "Активность по часам (всё время)"),
                     "🕒 <b>За всё время</b>",
                     fallback_text=_table_fallback(labels, all_hours, "соб."))

async def cmd_starts(ctx):
    await log_admin_cmd(ctx, "starts")
    df = daily_table(7)
    labels = _short_labels(df)
    starts7 = df["starts"].tolist()
    all_df = daily_table(None)
    starts_total = int(all_df["starts"].sum()) if not all_df.empty else 0
    players = funnel_stats()["players"]
    conv = min(100.0, players / starts_total * 100) if starts_total else 0
    today_starts = int(starts7[-1]) if starts7 else 0
    text = ("🚀 <b>НАЖАТИЯ /start</b>\n\n"
            f"• Всего стартов: <b>{starts_total}</b>\n"
            f"• За 7 дней: <b>{sum(int(x) for x in starts7)}</b>\n"
            f"• Сегодня: <b>{today_starts}</b>\n"
            f"• Уникальных игроков в базе: <b>{players}</b>\n"
            f"• Конверсия start → игра: <b>{conv:.1f}%</b>\n\n"
            "<i>Счётчик стартов ведётся с версии 3.0. Более старые запуски "
            "в статистике отсутствуют.</i>")
    await reply_analytics(ctx, text)
    await send_chart(ctx, _chart_config("bar", labels,
                                        [_bar_dataset("Старты", starts7, "#03a9f4")],
                                        "Нажатия /start за 7 дней"),
                     "🚀 <b>Старты за 7 дней</b>",
                     fallback_text=_table_fallback(labels, starts7, "стартов"))
    if not all_df.empty:
        if len(all_df) > 45:
            all_df = monthly_table(all_df)
            labels_all = all_df["date"].tolist()
        else:
            labels_all = _short_labels(all_df)
        vals = all_df["starts"].tolist()
        await send_chart(ctx, _chart_config("bar", labels_all,
                                            [_bar_dataset("Старты", vals, "#03a9f4")],
                                            "Нажатия /start за всё время"),
                         "🚀 <b>Старты за всё время</b>",
                         fallback_text=_table_fallback(labels_all, vals, "стартов"))

async def cmd_funnel(ctx):
    await log_admin_cmd(ctx, "funnel")
    f = funnel_stats()
    base = f["starts"] or f["players"] or 1
    def line(label, value, extra=""):
        pct = value / base * 100
        bar = "█" * max(0, min(18, int(round(pct / 5.5))))
        return f"{label}: <b>{value}</b> ({pct:.1f}%) {bar}{extra}"
    text = ("🧭 <b>ВОРОНКА</b>\n\n"
            + line("1. Нажали /start", f["starts"]) + "\n"
            + line("2. Зашли в игру (/bugs)", f["players"]) + "\n"
            + line("3. Активны за 7 дней", f["active7"]) + "\n"
            + line("4. Привели реферала", f["refs"]) + "\n\n"
            f"• Потерялись между start и игрой: <b>{max(0, f['starts'] - f['players'])}</b>\n"
            f"• Играют, но не звали друзей: <b>{max(0, f['players'] - f['refs'])}</b>\n")
    if f["starts"] == 0:
        text += ("\n<i>Счётчик /start включён только в версии 3.0 — у старых данных "
                 "воронка будет неполной.</i>")
    await reply_analytics(ctx, text)

async def cmd_retention(ctx):
    await log_admin_cmd(ctx, "retention")
    r = retention_stats()
    text = ("🔁 <b>УДЕРЖАНИЕ (RETENTION)</b>\n\n"
            f"• D1 (вернулись на следующий день): <b>{r['d1_num']}</b> из "
            f"{r['d1_den']} = <b>{r['d1']:.1f}%</b>\n"
            f"• D7 (вернулись за неделю): <b>{r['d7_num']}</b> из "
            f"{r['d7_den']} = <b>{r['d7']:.1f}%</b>\n\n"
            "<i>Считается по первому появлению игрока (reg_date) и его игровым "
            "событиям (/bugs, /spin, промокоды).</i>")
    await reply_analytics(ctx, text)

async def cmd_cmdstats(ctx):
    await log_admin_cmd(ctx, "cmdstats")
    counts = event_counts(30)
    if not counts:
        await reply_analytics(ctx, "📭 Событий пока нет.")
        return
    total = sum(c for _, c in counts)
    text = "🧮 <b>ИСПОЛЬЗОВАНИЕ КОМАНД И СОБЫТИЯ</b>\n\n"
    for label, cnt in counts:
        pct = cnt / total * 100 if total else 0
        text += f"• {esc(label)} — <b>{cnt}</b> ({pct:.1f}%)\n"
    text += f"\nВсего учтённых событий: <b>{total}</b>"
    await reply_analytics(ctx, text)

async def cmd_chats(ctx):
    await log_admin_cmd(ctx, "chats")
    chats = load_chats()
    if chats.empty:
        await reply_analytics(ctx, "📭 Реестр групп пуст.")
        return
    agg = chat_aggregates()
    rows = []
    for _, c in chats.iterrows():
        cid = _num(c["chat_id"], None)
        if cid is None:
            continue
        dt = parse_dt(c["added_at"]) or parse_dt(c["first_seen_at"])
        rows.append((dt, cid, str(c["title"]), str(c["added_at"]).strip() != "",
                     _num(c["active"], 0), agg.get(cid, {}).get("players", 0)))
    rows.sort(key=lambda x: (x[0] is None, -(x[0].timestamp() if x[0] else 0)))
    now = _now()
    text = "📅 <b>КОГДА ГРУППЫ БЫЛИ ДОБАВЛЕНЫ</b>\n\n"
    text += f"Всего групп в реестре: <b>{len(rows)}</b>\n"
    week_ago, month_ago = now - timedelta(days=7), now - timedelta(days=30)
    text += ("За 7 дней: <b>%d</b> · За 30 дней: <b>%d</b>\n\n" % (
        sum(1 for r in rows if r[0] and r[0] >= week_ago),
        sum(1 for r in rows if r[0] and r[0] >= month_ago)))
    for dt, cid, title, exact, active, players in rows[:30]:
        if dt is None:
            when = "дата неизвестна"
        else:
            when = f"{dt.strftime('%d.%m.%Y')} ({(now - dt).days} дн. назад)"
            if not exact:
                when += " ≈"
        mark = "🟢" if active == 1 else "🔴"
        text += (f"{mark} {when} — {esc(title or 'Без названия')}\n"
                 f"    <code>{cid}</code> · 👥 {players} игр.\n")
    if len(rows) > 30:
        text += f"\n…и ещё {len(rows) - 30} групп (полный список — в /fullreport)"
    await reply_analytics(ctx, text)

async def cmd_groups(ctx):
    await log_admin_cmd(ctx, "groups")
    users = load_users()
    if users.empty:
        await reply_analytics(ctx, "📭 База игроков пуста.")
        return
    agg = chat_aggregates()
    chats = load_chats()
    titles = {}
    if not chats.empty:
        for _, c in chats.iterrows():
            titles[_num(c["chat_id"], None)] = str(c["title"])
    group_stats = [(cid, d["players"], d["bugs"], d.get("last_event"))
                   for cid, d in agg.items()]
    group_stats.sort(key=lambda x: x[2], reverse=True)
    text = "📋 <b>ГРУППЫ ИЗ БАЗЫ</b>\n\n"
    for i, (cid, players, bugs, last) in enumerate(group_stats[:30], 1):
        title = titles.get(cid) or "Без названия"
        text += (f"{i}. {esc(title)}\n"
                 f"    <code>{cid}</code> — 👥 {players} игр., 🐞 {bugs} жук."
                 f"{' · ' + last.strftime('%d.%m %H:%M') if last is not None else ''}\n")
    text += f"\nВсего групп: <b>{len(group_stats)}</b>"
    await reply_analytics(ctx, text)

async def cmd_topgroups(ctx):
    await log_admin_cmd(ctx, "topgroups")
    agg = chat_aggregates()
    if not agg:
        await reply_analytics(ctx, "📭 Данных пока нет.")
        return
    chats = load_chats()
    titles = {}
    if not chats.empty:
        for _, c in chats.iterrows():
            titles[_num(c["chat_id"], None)] = str(c["title"])
    text = "🏟 <b>ТОП ГРУПП ПО АКТИВНОСТИ</b>\n\n"
    for i, (cid, data) in enumerate(sorted(agg.items(), key=lambda x: x[1]["bugs"],
                                           reverse=True)[:10], 1):
        players = data["players"] or 0
        avg = data["bugs"] / players if players else 0
        text += (f"{_medal(i)} {esc(titles.get(cid) or 'Без названия')}\n"
                 f"    🐞 {data['bugs']} жук. · 👥 {players} игр. · "
                 f"среднее {avg:.1f}\n")
    await reply_analytics(ctx, text)

async def cmd_promos(ctx):
    await log_admin_cmd(ctx, "promos")
    promos = load_promos()
    claims = load_claims()
    if promos.empty:
        await reply_analytics(ctx, "🎁 <b>Розыгрыши</b>\n\nПока не создано ни одного.\n"
                                   "Создать: <code>/game 10 КОД</code>")
        return
    text = "🎁 <b>РОЗЫГРЫШИ И ПРОМОКОДЫ</b>\n\n"
    bc_labels = {"pending": "⏳ в очереди", "done": "✅ разослана",
                 "declined": "❌ без рассылки", "": "— не спрашивали"}
    for _, p in promos.tail(15).iterrows():
        code = p["code"]
        used = int((claims["code"] == code).sum()) if not claims.empty else 0
        bc = str(p.get("broadcast_status", "")).strip()
        text += (f"<code>{esc(code)}</code> — {used}/{_num(p['amount'])} карточек\n"
                 f"    статус: <b>{esc(p['status'])}</b> · создан {fmt_dt(p['created_at'], '%d.%m %H:%M')}\n"
                 f"    рассылка: {bc_labels.get(bc, esc(bc))}\n")
    if not claims.empty:
        text += "\n🏆 <b>Последние активации:</b>\n"
        for _, c in claims.tail(10).iterrows():
            text += (f"• {esc(c['username'])} — <code>{esc(c['code'])}</code> → "
                     f"{esc(c['bug_name'])} ({fmt_dt(c['claimed_at'], '%d.%m %H:%M')})\n")
    await reply_analytics(ctx, text)

async def cmd_events(ctx):
    await log_admin_cmd(ctx, "events")
    ev = load_events()
    if ev.empty:
        await reply_analytics(ctx, "📭 Журнал событий пуст.")
        return
    tail = ev.dropna(subset=["_dt"]).sort_values("_dt").tail(40)
    text = "🧾 <b>ПОСЛЕДНИЕ СОБЫТИЯ</b>\n\n"
    for _, e in tail.iterrows():
        text += (f"{e['_dt'].strftime('%d.%m %H:%M')} · {esc(action_label(e['action']))} · "
                 f"u{fmt_id(e['user_id'])} · c{fmt_id(e['chat_id'])}\n")
    await reply_analytics(ctx, text)

async def cmd_globaltop(ctx):
    await log_admin_cmd(ctx, "globaltop")
    board = _leaderboard(load_users(), None, 20)
    if not board:
        await reply_analytics(ctx, "📭 Игроков пока нет.")
        return
    text = "🌍 <b>Глобальный топ игроков:</b>\n\n"
    for i, data in enumerate(board, 1):
        text += f"{_medal(i)} {esc(data['name'])} — {data['total']} жуков\n"
    await reply_analytics(ctx, text)

# =====================================================================================
#                                   РОЗЫГРЫШИ
# =====================================================================================

def create_promo(code: str, amount: int, admin_id: int):
    code = code.strip().upper()
    if not re.match(r"^[A-Z0-9_-]{2,32}$", code):
        return False, "Код может содержать только буквы, цифры, _ и - (2–32 символа)."
    if amount <= 0:
        return False, "Количество карточек должно быть больше нуля."
    if amount > 5000:
        return False, "Слишком много карточек (максимум 5000)."
    promos = load_promos()
    if not promos.empty and (promos["code"] == code).any():
        return False, f"Промокод <code>{esc(code)}</code> уже использовался."
    now = _now()
    new_row = {
        "code": code, "amount": amount, "winners_left": amount,
        "created_at": now.isoformat(), "created_by": int(admin_id),
        "announce_at": now.isoformat(), "announced_at": now.isoformat(),
        "broadcasted_at": "", "channel_message_id": 0, "status": "active",
        "claims_count": 0, "attempts": 0, "broadcast_status": "",
    }
    promos = pd.concat([promos, pd.DataFrame([new_row])], ignore_index=True)
    save_promos(promos)
    log_event(admin_id, None, "game_created", f"{code}:{amount}")
    return True, code

def promo_precheck(code: str, user_id: int):
    code = (code or "").strip().upper()
    promos = load_promos()
    if promos.empty:
        return {"ok": False, "reason": "not_found"}
    idx = promos.index[promos["code"] == code]
    if len(idx) == 0:
        return {"ok": False, "reason": "not_found"}
    i = idx[0]
    status = str(promos.at[i, "status"])
    left = _num(promos.at[i, "winners_left"])
    if status == "pending":
        return {"ok": False, "reason": "pending",
                "announce_at": parse_dt(promos.at[i, "announce_at"])}
    if status in ("finished", "expired") or left <= 0:
        return {"ok": False, "reason": "empty"}
    claims = load_claims()
    if not claims.empty:
        same = claims[(claims["code"] == code) & (claims["user_id"] == int(user_id))]
        if not same.empty:
            return {"ok": False, "reason": "already"}
    return {"ok": True}

def claim_promo(code: str, user_id: int, username: str, chat_id: int, bug_name: str):
    code = code.strip().upper()
    promos = load_promos()
    if promos.empty:
        return {"ok": False, "reason": "not_found"}
    idx = promos.index[promos["code"] == code]
    if len(idx) == 0:
        return {"ok": False, "reason": "not_found"}
    i = idx[0]
    status = str(promos.at[i, "status"])
    left = _num(promos.at[i, "winners_left"])
    if status == "pending":
        return {"ok": False, "reason": "pending",
                "announce_at": parse_dt(promos.at[i, "announce_at"])}
    if status in ("finished", "expired") or left <= 0:
        return {"ok": False, "reason": "empty"}
    claims = load_claims()
    if not claims.empty:
        same = claims[(claims["code"] == code) & (claims["user_id"] == int(user_id))]
        if not same.empty:
            return {"ok": False, "reason": "already"}
    left -= 1
    promos.at[i, "winners_left"] = left
    promos.at[i, "claims_count"] = _num(promos.at[i, "claims_count"]) + 1
    if left <= 0:
        promos.at[i, "status"] = "finished"
    save_promos(promos)
    new_claim = {"code": code, "user_id": int(user_id), "username": username or "",
                 "chat_id": int(chat_id), "bug_name": bug_name, "claimed_at": _now_iso()}
    claims = pd.concat([claims, pd.DataFrame([new_claim])], ignore_index=True)
    save_claims(claims)
    return {"ok": True, "left": left, "amount": _num(promos.at[i, "amount"])}

_BROADCAST_LOCK = None

def _broadcast_lock():
    global _BROADCAST_LOCK
    if _BROADCAST_LOCK is None:
        _BROADCAST_LOCK = asyncio.Lock()
    return _BROADCAST_LOCK

def _broadcast_text(amount: int) -> str:
    return (
        "🎁 <b>РОЗЫГРЫШ!</b>\n\n"
        f"В канале <a href=\"{CHANNEL_URL}\">{esc(CHANNEL_TITLE)}</a> есть "
        f"промокод на <b>{amount}</b> карточек.\n\n"
        "Зайди в канал, скопируй код и отправь боту в личку:\n"
        "<code>/promo КОД</code>\n\n"
        "Карточка достанется в группе, где ты играл последним.")

async def _send_promo_broadcast(code: str, amount: int):
    chat_ids = all_chat_ids()
    ok, failed = 0, 0
    kb = merge_kb(kb_rows([[btn_link("📢 За кодом в канал", CHANNEL_URL)]]),
                  player_quick_rows())
    for cid in chat_ids:
        try:
            await API.send(chat_id=cid, text=_broadcast_text(amount), kb=kb)
            ok += 1
            await asyncio.sleep(0.1)
        except MaxError as e:
            failed += 1
            err = (e.code + " " + e.message).lower()
            if e.status == 403 or any(s in err for s in ("denied", "not found", "not.found",
                                                          "kicked", "membership")):
                mark_chat_left(cid)
            elif "too many" in err or e.status == 429:
                await asyncio.sleep(3)
        except Exception:
            failed += 1
    logger.info("Промокод %s: рассылка ok=%s fail=%s", code, ok, failed)
    return ok, failed

async def _process_pending_broadcasts():
    async with _broadcast_lock():
        promos = load_promos()
        if promos.empty:
            return
        for i, row in promos.iterrows():
            if str(row.get("broadcast_status", "")).strip() != "pending":
                continue
            if str(row.get("broadcasted_at", "")).strip():
                continue
            code = str(row["code"]).upper()
            amount = _num(row["amount"], 0)
            ok, failed = await _send_promo_broadcast(code, amount)
            promos.at[i, "broadcasted_at"] = _now_iso()
            promos.at[i, "broadcast_status"] = "done"
            promos.at[i, "attempts"] = _num(row.get("attempts"), 0) + 1
            save_promos(promos)
            await send_admin(
                f"✅ Рассылка по промокоду <code>{esc(code)}</code> завершена.\n"
                f"Карточек: <b>{amount}</b>\n"
                f"Успешно: {ok}, ошибок: {failed}\n\n"
                f"Следить: /promos")

async def promo_worker():
    await asyncio.sleep(2)
    while True:
        try:
            await _process_pending_broadcasts()
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.exception("promo_worker error")
        await asyncio.sleep(PROMO_WORKER_INTERVAL)

async def cmd_game(ctx):
    usage = ("🎁 <b>Создание розыгрыша</b>\n\n"
             "Формат: <code>/game КОЛИЧЕСТВО КОД</code>\n"
             "Пример: <code>/game 10 ZUUK2026</code>\n\n"
             "• КОЛИЧЕСТВО — сколько карточек разыгрываем\n"
             "• Промокод создаётся сразу и сразу работает\n"
             "• Участие: <code>/promo КОД</code> в личке с ботом\n"
             "• Карточка приходит в группу, где игрок играл последним\n"
             "• После создания бот спросит, рассылать ли рекламу по чатам")
    args = ctx.args or []
    if len(args) < 2:
        await _reply_plain(ctx, usage)
        return
    try:
        amount = int(str(args[0]).replace(" ", ""))
    except Exception:
        await _reply_plain(ctx, "❌ Количество должно быть числом.\n\n" + usage)
        return
    code = str(args[1]).strip()
    ok, result = create_promo(code, amount, ctx.user_id)
    if not ok:
        await _reply_plain(ctx, f"❌ {result}")
        return
    await log_admin_cmd(ctx, "game")
    text = ("✅ <b>Промокод создан и уже активен!</b>\n\n"
            f"• Код: <code>{esc(result)}</code>\n"
            f"• Карточек: <b>{amount}</b>\n"
            f"• Игроки вводят: <code>/promo {esc(result)}</code> в личке с ботом\n"
            f"• Карточка уходит в группу, где игрок играл последним\n"
            f"• В канале {esc(CHANNEL_TITLE)} код публикуешь ты сам — бот туда не пишет\n\n"
            f"📣 Разослать рекламу по чатам, что в канале {esc(CHANNEL_TITLE)} есть промокод?")
    kb = kb_rows([[btn_cb("✅ Да, разослать", f"promo_bc:{result}"),
                   btn_cb("❌ Не рассылать", f"promo_no:{result}")]])
    await reply(ctx, text, kb)

async def cb_promo_broadcast(ctx):
    data = ctx.data
    action, _, code = data.partition(":")
    code = code.strip().upper()
    promos = load_promos()
    idx = promos.index[promos["code"] == code] if not promos.empty else []
    if len(idx) == 0:
        await API.answer(ctx.callback_id, "❌ Промокод не найден.")
        return
    i = idx[0]
    if action == "promo_bc":
        if str(promos.at[i, "broadcast_status"]).strip() == "done":
            await API.answer(ctx.callback_id,
                             f"ℹ️ По коду <code>{esc(code)}</code> рассылка уже была выполнена.")
            return
        promos.at[i, "broadcast_status"] = "pending"
        promos.at[i, "broadcasted_at"] = ""
        save_promos(promos)
        await API.answer(
            ctx.callback_id,
            f"🚀 <b>Рассылка запущена!</b>\n\n"
            f"Код: <code>{esc(code)}</code>\n"
            f"Бот разошлёт рекламу по всем чатам и пришлёт отчёт.\n"
            f"Не забудь опубликовать код в канале {esc(CHANNEL_TITLE)}.\n\n"
            f"Следить: /promos")
        spawn(_process_pending_broadcasts())
    else:
        promos.at[i, "broadcast_status"] = "declined"
        save_promos(promos)
        await API.answer(
            ctx.callback_id,
            f"👍 Ок, без рассылки.\n\n"
            f"Промокод <code>{esc(code)}</code> уже активен — игроки могут вводить "
            f"<code>/promo {esc(code)}</code> в личке с ботом.\n"
            f"Не забудь опубликовать код в канале {esc(CHANNEL_TITLE)}.")

async def handle_promo_claim(ctx, code: str):
    code = (code or "").strip().upper()
    if not ctx.is_dm:
        await reply(ctx, "🎁 Промокод вводится в <b>личных сообщениях</b> с ботом.\n"
                         "Напиши мне в личку: <code>/promo КОД</code>")
        return
    if not code:
        await reply(ctx, "🎁 <b>Ввод промокода</b>\n\n"
                         "Отправь: <code>/promo КОД</code>\n"
                         f"Промокоды публикуются в канале {CHANNEL_TITLE}\n\n"
                         "Пример: <code>/promo ZUUK2026</code>")
        return
    pre = promo_precheck(code, ctx.user_id)
    if not pre["ok"]:
        reason = pre["reason"]
        if reason == "not_found":
            await reply(ctx, "❌ Такого промокода нет. Проверь код (без пробелов) и попробуй снова.\n"
                             f"Актуальные коды — в канале {CHANNEL_TITLE}")
        elif reason == "pending":
            await reply(ctx, "⏳ Этот розыгрыш ещё не активирован. Попробуй чуть позже.\n"
                             f"Следи за каналом {CHANNEL_TITLE}")
        elif reason == "empty":
            await reply(ctx, "😔 Этот промокод уже разобрали — карточки закончились.\n"
                             f"Не пропусти следующий: {CHANNEL_TITLE}")
        elif reason == "already":
            await reply(ctx, "🙌 Ты уже получал карточку по этому промокоду.")
        else:
            await reply(ctx, "❌ Не удалось активировать промокод. Попробуй позже.")
        return
    chat_id, _ = last_played_chat(ctx.user_id)
    if chat_id is None:
        await reply(ctx, "⚠️ Сначала сыграй в группе: напиши /bugs в чате, где есть бот.\n"
                         "Карточка из промокода приходит именно в ту группу, где ты играл последним.")
        return
    bug_list = get_bug_list()
    if not bug_list:
        await reply(ctx, "⚠️ База жуков пуста, попробуй позже.")
        return
    bug_name = random.choice(bug_list)
    result = claim_promo(code, ctx.user_id, ctx.username or ctx.display, chat_id, bug_name)
    if not result["ok"]:
        reason = result["reason"]
        if reason == "not_found":
            await reply(ctx, "❌ Такого промокода нет. Проверь код (без пробелов) и попробуй снова.\n"
                             f"Актуальные коды — в канале {CHANNEL_TITLE}")
        elif reason == "pending":
            await reply(ctx, "⏳ Этот розыгрыш ещё не активирован. Попробуй чуть позже.\n"
                             f"Следи за каналом {CHANNEL_TITLE}")
        elif reason == "empty":
            await reply(ctx, "😔 Этот промокод уже разобрали — карточки закончились.\n"
                             f"Не пропусти следующий: {CHANNEL_TITLE}")
        elif reason == "already":
            await reply(ctx, "🙌 Ты уже получал карточку по этому промокоду.")
        else:
            await reply(ctx, "❌ Не удалось активировать промокод. Попробуй позже.")
        return
    add_bug_to_user(ctx.user_id, ctx.username or ctx.display, chat_id, bug_name)
    log_event(ctx.user_id, chat_id, "promo_claim", f"{code}:{bug_name}")
    chats = load_chats()
    group_title = ""
    if not chats.empty:
        m = chats[chats["chat_id"] == chat_id]
        if not m.empty:
            group_title = str(m.iloc[0]["title"])
    caption = ("🎁 <b>Промокод активирован!</b>\n\n"
               f"{mention(ctx.display)} получает карточку <b>{esc(bug_name)}</b>!\n"
               f"Промокод: <code>{esc(code)}</code> · осталось карточек: <b>{result['left']}</b>")
    sent_to_group = False
    image_path = get_bug_image_path(bug_name)
    try:
        await API.send(chat_id=chat_id, text=caption, image=image_path,
                       kb=player_quick_kb())
        sent_to_group = True
    except Exception as e:
        logger.warning("Не удалось отправить карточку в чат %s: %s", chat_id, e)
    if sent_to_group:
        where = (f"в группу «{esc(group_title)}»" if group_title.strip()
                 else "в группу, где ты играл последним")
        await reply(ctx, f"✅ Код принят! Карточка <b>{esc(bug_name)}</b> отправлена {where}.\n"
                         f"Осталось карточек: <b>{result['left']}</b>")
    else:
        await reply(ctx, f"✅ Код принят! Карточка <b>{esc(bug_name)}</b> добавлена в твою коллекцию "
                         f"(группа <code>{chat_id}</code>).\n"
                         f"Проверь /profile в этой группе.\n"
                         f"Осталось карточек: <b>{result['left']}</b>")

async def cmd_promo(ctx):
    code = ctx.args[0] if ctx.args else ""
    if not code and ctx.is_dm:
        await handle_promo_claim(ctx, "")
        return
    if not ctx.is_dm:
        await reply(ctx, "🎁 Промокод вводится в <b>личных сообщениях</b> с ботом.\n"
                         "Напиши мне в личку: <code>/promo КОД</code>")
        return
    await handle_promo_claim(ctx, code)

# =====================================================================================
#                                     /SPIN
# =====================================================================================

async def cmd_spin(ctx):
    if not ctx.is_group:
        await reply(ctx, "🎡 /spin работает только в группах!\n"
                         "Добавь бота в группу и крути рулетку там.")
        return
    await ensure_chat(ctx.chat_id, ctx.chat_type, user_id=ctx.user_id)
    spins = load_spins()
    idx = spins.index[spins["chat_id"] == ctx.chat_id]
    last_spin = None
    if len(idx) > 0:
        last_spin = parse_dt(spins.at[idx[0], "last_spin_at"])
    if last_spin:
        elapsed = _now() - last_spin
        if elapsed < timedelta(hours=SPIN_COOLDOWN_HOURS):
            remain = timedelta(hours=SPIN_COOLDOWN_HOURS) - elapsed
            hours = int(remain.total_seconds() // 3600)
            minutes = int((remain.total_seconds() % 3600) // 60)
            await reply(ctx, f"⏳ Рулетка уже крутилась в этой группе.\n"
                             f"Следующая прокрутка через {hours} ч. {minutes} мин.\n\n"
                             f"<i>1 прокрутка на всю группу раз в {SPIN_COOLDOWN_HOURS} часов.</i>\n\n"
                             "🎁 А пока получи бонусы за друзей: /ref — за каждого приглашённого "
                             "даём 3 жука и сбрасываем кулдаун всей группе!")
            return
    success = random.random() < SPIN_RESET_CHANCE
    reset_count = reset_cooldown_in_chat(ctx.chat_id) if success else 0
    now = _now()
    if len(idx) > 0:
        i = idx[0]
        spins.at[i, "last_spin_at"] = now.isoformat()
        spins.at[i, "total_spins"] = _num(spins.at[i, "total_spins"]) + 1
        spins.at[i, "total_resets"] = _num(spins.at[i, "total_resets"]) + (1 if success else 0)
        spins.at[i, "last_user_id"] = int(ctx.user_id)
    else:
        spins = pd.concat([spins, pd.DataFrame([{
            "chat_id": ctx.chat_id, "last_spin_at": now.isoformat(), "total_spins": 1,
            "total_resets": 1 if success else 0, "last_user_id": int(ctx.user_id)}])],
            ignore_index=True)
    save_spins(spins)
    log_event(ctx.user_id, ctx.chat_id, "spin", "reset" if success else "fail")
    chance = int(SPIN_RESET_CHANCE * 100)
    if success:
        text = ("🎰 <b>ДЖЕКПОТ!</b> 🎉\n\n"
                f"{mention(ctx.display)} крутит рулетку — и выпадает <b>сброс кулдауна</b>!\n"
                f"⚡ Кулдаун сброшен у <b>всей группы</b> ({reset_count} игр.).\n\n"
                "Скорее пишите /bugs!")
    else:
        text = ("🎰 <b>Рулетка</b>\n\n"
                f"{mention(ctx.display)} крутит рулетку…\n"
                f"Выпало: <b>пусто</b> 😢 Шанс сброса был {chance}%.\n\n"
                f"Следующая прокрутка группы через {SPIN_COOLDOWN_HOURS} ч.\n\n"
                "🎁 Не хочешь ждать? /ref — за каждого друга даём 3 жука "
                "и сбрасываем кулдаун всей группе. А ещё можно поймать жука: /bugs")
    await reply(ctx, text)

# =====================================================================================
#                              АДМИН: УПРАВЛЕНИЕ БАЗАМИ
# =====================================================================================

async def cmd_del(ctx):
    kb = kb_rows([[btn_cb("🗑️ ДА, УДАЛИТЬ ВСЁ", "confirm_delete")],
                  [btn_cb("❌ Отмена", "cancel_delete")]])
    await reply(ctx, "⚠️ <b>Вы уверены?</b>\n\nБудут очищены игроки, рефералы, журнал событий, "
                     "аналитика, розыгрыши и спины.\n"
                     "<i>Реестр групп (chats.csv) сохранится, чтобы не потерять даты добавления.</i>",
                kb)

async def cb_delete(ctx):
    if not ctx.is_admin:
        await API.answer(ctx.callback_id)
        return
    if ctx.data == "cancel_delete":
        await API.answer(ctx.callback_id, "✅ Отменено.")
        return
    if ctx.data == "confirm_delete":
        for path, cols in ((USERS_FILE, USERS_COLUMNS), (SULKI_FILE, SULKI_COLUMNS),
                           (EX_FILE, EX_COLUMNS), (ANALYTICS_FILE, ANALYTICS_COLUMNS),
                           (PROMOS_FILE, PROMOS_COLUMNS), (CLAIMS_FILE, CLAIMS_COLUMNS),
                           (SPINS_FILE, SPINS_COLUMNS)):
            _write_csv(pd.DataFrame(columns=cols), path)
        await API.answer(ctx.callback_id, "✅ <b>Все базы данных очищены!</b>\n"
                                          "<i>Реестр групп сохранён.</i>")

def _reusable_attachments(body):
    out = []
    for a in (body or {}).get("attachments") or []:
        kind = a.get("type")
        token = (a.get("payload") or {}).get("token")
        if kind in ("image", "video", "audio", "file") and token:
            out.append({"type": kind, "payload": {"token": token}})
    return out

async def cmd_an(ctx):
    rt = ctx.reply_to or {}
    body = rt.get("message") or {}
    mid = body.get("mid")
    if not mid:
        await reply(ctx, "⚠️ Ответьте на сообщение и напишите /an")
        return
    users = load_users()
    if users.empty:
        await reply(ctx, "База игроков пуста.")
        return
    chat_ids = all_chat_ids()
    users["last_command_time"] = (_now() - timedelta(hours=COOLDOWN_HOURS + 1)).isoformat()
    save_users(users)
    status = await reply(ctx, f"🚀 Рассылка в {len(chat_ids)} чатов...")
    status_mid = (status.get("body") or {}).get("mid") or status.get("mid")
    success, error = 0, 0
    ad_postfix = ("🎉 <b>Только благодаря этой рекламе кулдаун на ловлю жуков был сброшен!</b> "
                  "Скорее пишите /bugs!")
    for chat_id in chat_ids:
        try:
            try:
                await API.send(chat_id=chat_id, forward_mid=mid, notify=False)
            except MaxError:
                await API.send(chat_id=chat_id, text=body.get("text") or "📢",
                               attachments=_reusable_attachments(body), notify=False,
                               kb=player_quick_kb())
            await API.send(chat_id=chat_id, text=ad_postfix, notify=False,
                           kb=player_quick_kb())
            success += 1
            await asyncio.sleep(0.1)
        except Exception:
            error += 1
    text = f"✅ <b>Готово!</b> Успешно: {success}, Ошибок: {error}"
    try:
        await API.edit(status_mid, text)
    except Exception:
        await reply(ctx, text)

async def cmd_do(ctx):
    await reply(ctx, "📦 Собираю базы данных...")
    files = [
        (USERS_FILE, "Users.csv"),
        (SULKI_FILE, "Sulki.csv"),
        (EX_FILE, "ex.csv"),
        (ANALYTICS_FILE, "analytics.csv"),
        (CHATS_FILE, "chats.csv"),
        (PROMOS_FILE, "promos.csv"),
        (CLAIMS_FILE, "promo_claims.csv"),
        (SPINS_FILE, "spins.csv"),
        (BUGS_LIST_FILE, "bugs_list.json"),
        (MAPPING_FILE, "mapping.json"),
    ]
    for path, name in files:
        if os.path.exists(path):
            try:
                await reply(ctx, None, file=(path, name))
                await asyncio.sleep(0.5)
            except Exception as e:
                await reply(ctx, f"❌ Ошибка ({name}): {e}")

async def cmd_deluser(ctx):
    rt = ctx.reply_to or {}
    target_id = int((rt.get("sender") or {}).get("user_id") or 0)
    if not ctx.is_group:
        return
    if not target_id:
        await reply(ctx, "⚠️ Ответьте на сообщение командой /deluser.")
        return
    users = load_users()
    user_row = users[(users["user_id"] == target_id) & (users["chat_id"] == ctx.chat_id)]
    if user_row.empty:
        await reply(ctx, "❌ Пользователь не найден.")
        return
    users = users.drop(user_row.index)
    save_users(users)
    await reply(ctx, "✅ <b>Пользователь удален.</b>")

async def cmd_fixbugs(ctx):
    msg = await reply(ctx, "🔄 Перекачиваю архив...")
    mid = (msg.get("body") or {}).get("mid") or msg.get("mid")
    success = await asyncio.to_thread(download_and_extract_bugs)
    text = ("✅ <b>Успешно! Жуки перекачаны.</b>" if success
            else "❌ Ошибка при скачивании.")
    try:
        await API.edit(mid, text)
    except Exception:
        await reply(ctx, text)

# =====================================================================================
#                            СОБЫТИЯ ГРУПП / ДИСПЕТЧЕР
# =====================================================================================

async def on_bot_added(u):
    chat_id = _num(u.get("chat_id"), None)
    if chat_id is None:
        return
    user = u.get("user") or {}
    await ensure_chat(chat_id, "channel" if u.get("is_channel") else "chat",
                      user_id=user.get("user_id"), source="added")
    log_event(user.get("user_id"), chat_id, "group_added", "")
    if not u.get("is_channel"):
        try:
            await API.send(chat_id=chat_id,
                           text="👋 Привет! Я готов к работе. Напиши /bugs, "
                                "чтобы начать ловить жуков!",
                           kb=player_quick_kb())
        except Exception:
            pass

async def on_bot_removed(u):
    chat_id = _num(u.get("chat_id"), None)
    if chat_id is None:
        return
    mark_chat_left(chat_id)
    log_event((u.get("user") or {}).get("user_id"), chat_id, "group_left", "")

async def on_user_added(u):
    """Приветствие новому участнику группы (как new_chat_member в Telegram)."""
    user = u.get("user") or {}
    chat_id = _num(u.get("chat_id"), None)
    if chat_id is None or u.get("is_channel") or user.get("is_bot"):
        return
    await ensure_chat(chat_id, "chat")
    try:
        await API.send(chat_id=chat_id,
                       text="👋 Привет! Я готов к работе. Напиши /bugs, "
                            "чтобы начать ловить жуков!",
                       kb=player_quick_kb())
    except Exception:
        pass


async def on_chat_title(u):
    chat_id = _num(u.get("chat_id"), None)
    title = str(u.get("title") or "")
    if chat_id is None or not title:
        return
    chats = load_chats()
    idx = chats.index[chats["chat_id"] == chat_id]
    if len(idx):
        chats.at[idx[0], "title"] = title
        save_chats(chats)

PUBLIC_COMMANDS = [
    ("bugs", "🐞 Поймать жука"),
    ("spin", "🎡 Рулетка группы (12 ч)"),
    ("promo", "🎁 Ввести промокод"),
    ("ref", "🔗 Моя реф. ссылка"),
    ("profile", "👤 Мой профиль"),
    ("top", "🏆 Топ игроков"),
    ("help", "📜 Помощь"),
]

COMMANDS = {
    "start": cmd_start, "bugs": cmd_bugs, "spin": cmd_spin, "promo": cmd_promo,
    "ref": cmd_ref, "profile": cmd_profile, "top": cmd_top, "help": cmd_help,
}

ADMIN_COMMANDS = {
    "adminhelp": cmd_adminhelp, "stats": cmd_stats, "fullreport": cmd_fullreport,
    "ex": cmd_ex, "exall": cmd_exall, "hours": cmd_hours, "starts": cmd_starts,
    "funnel": cmd_funnel, "retention": cmd_retention, "cmdstats": cmd_cmdstats,
    "chats": cmd_chats, "groups": cmd_groups, "topgroups": cmd_topgroups,
    "promos": cmd_promos, "events": cmd_events, "globaltop": cmd_globaltop,
    "game": cmd_game, "an": cmd_an, "do": cmd_do, "deluser": cmd_deluser,
    "del": cmd_del, "fixbugs": cmd_fixbugs,
}

CALLBACKS = {
    "confirm_delete": cb_delete, "cancel_delete": cb_delete,
}

async def handle_message(u):
    m = u.get("message") or {}
    sender = m.get("sender") or {}
    if sender.get("is_bot"):
        return
    rc = m.get("recipient") or {}
    body = m.get("body") or {}
    link = m.get("link") or {}
    reply_to = link if link.get("type") == "reply" else None
    ctx = _user_ctx(sender, rc.get("chat_id") or 0, rc.get("chat_type") or "dialog",
                    text=body.get("text") or "", mid=body.get("mid") or "",
                    reply_to=reply_to)
    cmd, args = parse_command(ctx.text)
    if not cmd:
        return
    if ctx.chat_type == "channel":
        return
    ctx.args = args
    if ctx.is_group:
        await ensure_chat(ctx.chat_id, ctx.chat_type, user_id=ctx.user_id)
    fn = COMMANDS.get(cmd)
    if fn is None:
        fn = ADMIN_COMMANDS.get(cmd)
        if fn is None or not ctx.is_admin:
            return
    await fn(ctx)

async def handle_callback(u):
    cb = u.get("callback") or {}
    user = cb.get("user") or {}
    m = u.get("message") or {}
    rc = m.get("recipient") or {}
    data = str(cb.get("payload") or "")
    ctx = Ctx(chat_id=rc.get("chat_id") or 0, chat_type=rc.get("chat_type") or "dialog",
              user_id=user.get("user_id") or 0, first_name=user.get("first_name") or "",
              name=" ".join(x for x in (user.get("first_name"), user.get("last_name")) if x),
              username=user.get("username") or "",
              mid=((m.get("body") or {}).get("mid") or ""),
              callback_id=str(cb.get("callback_id") or ""), data=data, is_callback=True)
    # Быстрые кнопки с командами игрока доступны всем, не только администратору.
    if data.startswith("cmd:"):
        name = data[4:].strip().lower()
        await API.answer(ctx.callback_id)
        if ctx.chat_type == "channel":
            return
        fn = COMMANDS.get(name) if name != "start" else None
        if fn is None:
            return
        ctx.args = []
        if ctx.is_group:
            await ensure_chat(ctx.chat_id, ctx.chat_type, user_id=ctx.user_id)
        await fn(ctx)
        return
    fn = CALLBACKS.get(data)
    if fn is None and (data.startswith("promo_bc:") or data.startswith("promo_no:")):
        fn = cb_promo_broadcast
    if fn is None:
        await API.answer(ctx.callback_id)
        return
    if not ctx.is_admin:
        await API.answer(ctx.callback_id)
        return
    await fn(ctx)

async def handle_update(u):
    ut = u.get("update_type")
    if ut == "message_created":
        await handle_message(u)
    elif ut == "message_callback":
        await handle_callback(u)
    elif ut == "bot_started":
        user = u.get("user") or {}
        payload = str(u.get("payload") or "").strip()
        ctx = _user_ctx(user, u.get("chat_id") or 0, "dialog",
                        text=f"/start {payload}".strip(), args=[payload] if payload else [])
        await cmd_start(ctx)
    elif ut == "bot_added":
        await on_bot_added(u)
    elif ut == "bot_removed":
        await on_bot_removed(u)
    elif ut == "user_added":
        await on_user_added(u)
    elif ut == "chat_title_changed":
        await on_chat_title(u)

# =====================================================================================
#                                  ЗАПУСК БОТА
# =====================================================================================

async def run_bot():
    try:
        me = await API.get_me()
    except MaxError as e:
        print(f"❌ Не удалось авторизоваться в MAX: {e}\n"
              f"   Проверьте MAX_BOT_TOKEN и доступ к {API.base}.")
        return
    logger.info("Бот: %s (@%s)", me.get("name"), me.get("username"))
    await API.set_commands(PUBLIC_COMMANDS)
    worker = asyncio.create_task(promo_worker())
    BG_TASKS.add(worker)
    marker = None
    print("✅ Бот успешно запущен!")
    try:
        while True:
            try:
                data = await API.get_updates(marker)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logger.warning("Ошибка long polling: %s", e)
                await asyncio.sleep(3)
                continue
            marker = data.get("marker", marker)
            for u in data.get("updates") or []:
                try:
                    await handle_update(u)
                except Exception:
                    logger.exception("Ошибка обработки события %s", u.get("update_type"))
    finally:
        worker.cancel()
        try:
            await worker
        except asyncio.CancelledError:
            pass

def main():
    if not BOT_TOKEN:
        print("❌ Не задан MAX_BOT_TOKEN (или BOT_TOKEN).")
        return
    print("\n" + "=" * 40 + "\n🤖 ЗАПУСК ЖУК-БОТА ДЛЯ MAX...\n" + "=" * 40)
    init_csv_files()
    if not get_bug_list():
        download_and_extract_bugs()
    try:
        asyncio.run(run_bot())
    except KeyboardInterrupt:
        print("\n⏹ Остановлено.")

if __name__ == "__main__":
    main()
