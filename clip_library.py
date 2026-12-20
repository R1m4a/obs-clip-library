"""
Clip Library for OBS
--------------------
A clip gallery + trimmer that lives in its own OBS dock.

How it works:
  * This script runs a tiny web server on your PC only (127.0.0.1).
  * Add a Custom Browser Dock at http://127.0.0.1:8766 (default port).
  * Browse video files already saved in the selected library and its folders.
  * Move a whole clip, save an edited version, or export a separate copy.

Needs: Python 3.12 (64-bit) set in Tools > Scripts > Python Settings,
       ffmpeg (for thumbnails and trimming): winget install Gyan.FFmpeg
"""

import obspython as obs
import os
import re
import json
import time
import shutil
import hashlib
import socket
import threading
import subprocess
import errno
import tempfile
from collections import deque
from contextlib import contextmanager
from functools import wraps
import weakref
import math
import stat
import urllib.parse
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

VERSION = "1.51-edit"
DEFAULT_PORT = 8766
ORIGINALS_FOLDER = "Originals"
VIDEO_EXTS = (".mp4", ".mkv", ".mov", ".webm", ".m4v")
DISCORD_LIMIT_MB = 20          # size target for the clipboard sharing preset
FIT_TARGET_BYTES = 19_000_000  # aim a bit under the limit
STRIP_FRAMES = 12              # frames in the timeline filmstrip
NO_WINDOW = 0x08000000 if os.name == "nt" else 0
BAD_NAME_CHARS = re.compile(r'[\\/:*?"<>|\x00-\x1f]')

state = {
    "folder_setting": "",
    "folder": "",
    "port": DEFAULT_PORT,
    "ffmpeg_setting": "",
    "ffmpeg": None,
    "ffprobe": None,
    "sound": True,
    "sound_file": "",
}

_server = None
_server_port = None
_events = []
_event_id = 0
_event_lock = threading.Lock()
_media_slots = threading.Semaphore(2)
_preview_slots = threading.Semaphore(2)
_strip_slot = threading.Semaphore(1)
_jobs = weakref.WeakValueDictionary()
_jobs_lock = threading.Lock()
_meta = {}                      # "path|mtime|size" -> duration (seconds)
_meta_lock = threading.Lock()
_meta_write_lock = threading.Lock()
_meta_retry = {}
_meta_busy = False
_conns = set()                  # open connections, closed on reload so no old code lingers
_conns_lock = threading.Lock()
_file_lock = threading.RLock()


# --------------------------------------------------------------------------
# Helpers
# --------------------------------------------------------------------------

def log(msg):
    print("[Clip Library] " + msg)


def cache_dir(sub=""):
    base = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"),
                        "obs-clip-library", sub)
    os.makedirs(base, exist_ok=True)
    return base


def default_library_folder():
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), "clips")


def find_ffmpeg():
    p = state["ffmpeg_setting"]
    if p and os.path.isfile(p):
        return p
    found = shutil.which("ffmpeg")
    if found:
        return found
    # winget installs aren't on OBS's PATH until OBS restarts, so look directly
    local = os.environ.get("LOCALAPPDATA", "")
    candidates = [
        os.path.join(local, "Microsoft", "WinGet", "Packages"),
        r"C:\ffmpeg",
        r"C:\Program Files\ffmpeg",
    ]
    for base in candidates:
        if not os.path.isdir(base):
            continue
        for root, _dirs, files in os.walk(base):
            if "ffmpeg.exe" in files:
                return os.path.join(root, "ffmpeg.exe")
    return None


def find_ffprobe(ffmpeg):
    if ffmpeg:
        sib = os.path.join(os.path.dirname(ffmpeg), "ffprobe.exe" if os.name == "nt" else "ffprobe")
        if os.path.isfile(sib):
            return sib
    return shutil.which("ffprobe")


def resolve_clip(name):
    """Return a safe full path for a clip relative to the configured folder."""
    if not state["folder"] or not isinstance(name, str) or not name or name.startswith("."):
        return None
    rel = name.replace("\\", "/")
    if rel.startswith("/") or re.match(r"^[A-Za-z]:", rel):
        return None
    parts = rel.split("/")
    if any(not part or part.startswith(".") or BAD_NAME_CHARS.search(part) or part.endswith((".", " "))
           for part in parts):
        return None
    root = os.path.abspath(state["folder"] or "")
    fp = os.path.abspath(os.path.join(root, *parts))
    try:
        if os.path.commonpath((root, fp)) != root:
            return None
    except ValueError:
        return None
    if in_library(fp) and os.path.isfile(fp) and name.lower().endswith(VIDEO_EXTS):
        return fp
    return None


def original_path(fp, destination_dir=None):
    """Mirror a clip under clips/Originals, using the destination's game folder."""
    root = os.path.abspath(state["folder"] or "")
    source = os.path.abspath(fp)
    game_dir = os.path.abspath(destination_dir or os.path.dirname(source))
    try:
        source_rel = os.path.relpath(source, root)
        rel_dir = os.path.relpath(game_dir, root)
    except ValueError:
        return None
    if source_rel != "." and source_rel.split(os.sep, 1)[0].lower() == ORIGINALS_FOLDER.lower():
        return None
    if rel_dir.startswith(".." + os.sep) or rel_dir == "..":
        return None
    if rel_dir != "." and rel_dir.split(os.sep, 1)[0].lower() == ORIGINALS_FOLDER.lower():
        return None
    name = os.path.basename(source)
    stem, ext = os.path.splitext(name)
    while stem.lower().endswith(" - trim"):
        stem = stem[:-7].rstrip()
    return os.path.join(root, ORIGINALS_FOLDER, rel_dir, stem + ext)


def file_change(fn):
    @wraps(fn)
    def locked(*args, **kwargs):
        with _file_lock:
            return fn(*args, **kwargs)
    return locked


@contextmanager
def temporary_video(folder, ext):
    fd, path = tempfile.mkstemp(prefix=".clip-library-", suffix=ext, dir=folder)
    os.close(fd)
    try:
        yield path
    finally:
        try:
            os.remove(path)
        except FileNotFoundError:
            pass


def rename_new(source, target):
    """Same-volume publish without ever replacing another file."""
    for attempt in range(7):
        try:
            if os.name == "nt":
                os.rename(source, target)
            else:
                os.link(source, target)
                os.unlink(source)
            return
        except PermissionError as e:
            if getattr(e, "winerror", None) not in (32, 33) or attempt == 6:
                raise
            time.sleep(0.25)


def publish_unique(source, preferred):
    folder, filename = os.path.split(preferred)
    stem, ext = os.path.splitext(filename)
    while True:
        target = unique_path(folder, stem, ext)
        try:
            rename_new(source, target)
            return target
        except FileExistsError:
            continue


def move_unique(source, preferred):
    try:
        return publish_unique(source, preferred)
    except OSError as e:
        if e.errno != errno.EXDEV and getattr(e, "winerror", None) != 17:
            raise
    # A library can contain mount points. Complete the copy on the target
    # volume before removing the source, preserving timestamps and contents.
    with temporary_video(os.path.dirname(preferred), ".part") as tmp:
        shutil.copy2(source, tmp)
        target = publish_unique(tmp, preferred)
    try:
        os.unlink(source)
    except OSError as e:
        raise OSError("Copied to %s, but could not remove %s: %s" % (target, source, e)) from e
    return target


def archive_original(fp, destination_dir=None):
    """Move the pre-edit clip to Originals/<destination game folder>."""
    target = original_path(fp, destination_dir)
    if not target or not in_library(target):
        raise ValueError("The archive folder must be inside the clip library.")
    os.makedirs(os.path.dirname(target), exist_ok=True)
    return move_unique(fp, target)


def in_library(path):
    try:
        root = os.path.normcase(os.path.realpath(state["folder"]))
        return bool(state["folder"]) and os.path.commonpath((root, os.path.normcase(os.path.realpath(path)))) == root
    except (TypeError, ValueError):
        return False


def in_originals(path):
    if not in_library(path):
        return False
    root = os.path.realpath(state["folder"])
    rel = os.path.relpath(os.path.realpath(path), root)
    return (rel.split(os.sep, 1)[0].casefold() == ORIGINALS_FOLDER.casefold()
            or clip_name(path).split("/", 1)[0].casefold() == ORIGINALS_FOLDER.casefold())


def create_folder(name):
    name = BAD_NAME_CHARS.sub("", (name or "").strip()).strip().rstrip(". ")
    if not name or name in (".", "..") or name.lower() == ORIGINALS_FOLDER.lower():
        raise ValueError("Enter a valid game folder name.")
    target = os.path.join(os.path.abspath(state["folder"]), name)
    if os.path.exists(target):
        raise ValueError("A folder with this name already exists.")
    os.makedirs(target)
    return {"ok": True, "name": name}


def clip_name(fp):
    """Return a stable forward-slash relative name for a clip path."""
    try:
        rel = os.path.relpath(os.path.abspath(fp), os.path.abspath(state["folder"]))
    except (TypeError, ValueError):
        return os.path.basename(fp)
    return rel.replace(os.sep, "/")


def run(cmd, timeout):
    return subprocess.run(cmd, capture_output=True, text=True,
                          creationflags=NO_WINDOW, timeout=timeout)


def unique_path(folder, base, ext):
    p = os.path.join(folder, base + ext)
    i = 2
    while os.path.lexists(p):
        p = os.path.join(folder, "%s (%d)%s" % (base, i, ext))
        i += 1
    return p


def is_edit_file(path):
    return os.path.splitext(os.path.basename(path))[0].lower().endswith(" - trim")


def push_event(kind, name):
    global _event_id
    with _event_lock:
        _event_id += 1
        _events.append({"id": _event_id, "type": kind, "name": name, "t": time.time()})
        del _events[:-50]


def get_events(since):
    with _event_lock:
        return {"last": _event_id, "events": [e for e in _events if e["id"] > since]}


def play_sound():
    if os.name != "nt" or not state["sound"]:
        return
    try:
        import winsound
        f = state["sound_file"]
        if f and os.path.isfile(f):
            winsound.PlaySound(f, winsound.SND_FILENAME | winsound.SND_ASYNC)
        else:
            winsound.PlaySound("SystemAsterisk", winsound.SND_ALIAS | winsound.SND_ASYNC)
    except Exception as e:
        log("Sound failed: %s" % e)


# --------------------------------------------------------------------------
# Durations (cached, filled in the background)
# --------------------------------------------------------------------------

def meta_key(fp, st):
    return "%s|%d|%d" % (fp, st.st_mtime_ns, st.st_size)


def cache_job(key):
    """Concurrent requests for one cache entry share a lock while it is in use."""
    with _jobs_lock:
        lock = _jobs.get(key)
        if lock is None:
            lock = threading.Lock()
            _jobs[key] = lock
        return lock


def media_run(cmd, timeout):
    with _media_slots:
        return run(cmd, timeout)


_trims = {}                     # clip name -> [start, end] the person last set
_trims_lock = threading.Lock()


def load_trims():
    try:
        with open(os.path.join(cache_dir(), "trims.json"), "r", encoding="utf-8") as f:
            data = json.load(f)
        with _trims_lock:
            _trims.clear()
            _trims.update(data)
    except Exception:
        pass


def save_trims():
    try:
        with _trims_lock:
            data = dict(_trims)
        tmp = os.path.join(cache_dir(), "trims.json.tmp")
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f)
        os.replace(tmp, os.path.join(cache_dir(), "trims.json"))
    except Exception:
        pass


@file_change
def set_trim(name, start, end):
    if not resolve_clip(name):
        raise ValueError("Clip not found.")
    with _trims_lock:
        if start is None or end is None:
            _trims.pop(name, None)
        else:
            _trims[name] = [round(max(0.0, float(start)), 3), round(float(end), 3)]
    save_trims()
    log("Saved trim for %s: %s" % (name, _trims.get(name, "cleared")))
    return {"ok": True}


def forget_trim(name, new_name=None):
    with _trims_lock:
        t = _trims.pop(name, None)
        if t and new_name:
            _trims[new_name] = t
        m = _mixes.pop(name, None)
        if m and new_name:
            _mixes[new_name] = m
    if t is not None:
        save_trims()
    if m is not None:
        save_mixes()


_mixes = {}                     # clip name -> {"vols": [...], "mutes": [...]} per audio track


def load_mixes():
    try:
        with open(os.path.join(cache_dir(), "mix.json"), "r", encoding="utf-8") as f:
            data = json.load(f)
        with _trims_lock:
            _mixes.clear()
            _mixes.update(data)
    except Exception:
        pass


def save_mixes():
    try:
        with _trims_lock:
            data = dict(_mixes)
        tmp = os.path.join(cache_dir(), "mix.json.tmp")
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f)
        os.replace(tmp, os.path.join(cache_dir(), "mix.json"))
    except Exception:
        pass


def clean_mix(mix):
    """{"vols": [...], "mutes": [...]} with sane values, or None for 'leave the audio as recorded'."""
    if not isinstance(mix, dict):
        return None
    vols = mix.get("vols") or []
    mutes = mix.get("mutes") or []
    try:
        vols = [min(3.0, max(0.0, float(v))) for v in vols][:8]
    except (TypeError, ValueError):
        return None
    mutes = [bool(m) for m in mutes][:8]
    while len(mutes) < len(vols):
        mutes.append(False)
    if all(abs(v - 1.0) < 1e-3 for v in vols) and not any(mutes):
        return None
    return {"vols": [round(v, 3) for v in vols], "mutes": mutes[:len(vols)]}


@file_change
def set_mix(name, mix):
    if not resolve_clip(name):
        raise ValueError("Clip not found.")
    m = clean_mix(mix)
    with _trims_lock:
        if m:
            _mixes[name] = m
        else:
            _mixes.pop(name, None)
    save_mixes()
    return {"ok": True}


def load_meta():
    try:
        with open(os.path.join(cache_dir(), "meta.json"), "r", encoding="utf-8") as f:
            data = json.load(f)
        with _meta_lock:
            _meta.update(data)
    except Exception:
        pass


def save_meta():
    tmp = None
    try:
        with _meta_write_lock:
            with _meta_lock:
                data = dict(list(_meta.items())[-2000:])
            folder = cache_dir()
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=folder, delete=False) as f:
                tmp = f.name
                json.dump(data, f)
            os.replace(tmp, os.path.join(folder, "meta.json"))
    except Exception:
        pass
    finally:
        if tmp and os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


def probe_duration(fp):
    probe = state["ffprobe"]
    if not probe:
        return None
    try:
        r = media_run([probe, "-v", "error", "-show_entries", "format=duration",
                 "-of", "default=nw=1:nk=1", fp], 20)
        d = float(r.stdout.strip())
        return round(d, 3) if r.returncode == 0 and math.isfinite(d) and d > 0 else None
    except Exception:
        return None


def duration_of(fp, persist=True):
    try:
        key = meta_key(fp, os.stat(fp))
    except OSError:
        return None
    with cache_job(("duration", key)):
        with _meta_lock:
            if key in _meta:
                return _meta[key]
            if _meta_retry.get(key, 0) > time.monotonic():
                return None
        if not state["ffprobe"]:
            return None
        d = probe_duration(fp)
        with _meta_lock:
            if d:
                _meta[key] = d
                _meta_retry.pop(key, None)
            else:
                _meta_retry[key] = time.monotonic() + 60
                if len(_meta_retry) > 2000:
                    _meta_retry.pop(next(iter(_meta_retry)))
    if d and persist:
        save_meta()
    return d


def fill_durations(paths):
    global _meta_busy
    try:
        measured = False
        for fp in paths:
            if duration_of(fp, persist=False):
                measured = True
        if measured:
            save_meta()
    finally:
        with _meta_lock:
            _meta_busy = False


# --------------------------------------------------------------------------
# Clip operations
# --------------------------------------------------------------------------

def list_clips():
    global _meta_busy
    folder = state["folder"]
    clips, missing = [], []
    folders = []
    with _trims_lock:
        trims, mixes = _trims.copy(), _mixes.copy()
    with _meta_lock:
        durations, retry = _meta.copy(), _meta_retry.copy()
    cutoff, now = time.time() - 2, time.monotonic()
    pending = [(os.path.abspath(folder), "")] if folder else []
    while pending:
        root, prefix = pending.pop()
        try:
            with os.scandir(root) as entries:
                for entry in entries:
                    if entry.name.startswith("."):
                        continue
                    try:
                        is_dir = entry.is_dir(follow_symlinks=False)
                        if not is_dir and not entry.name.lower().endswith(VIDEO_EXTS):
                            continue
                        st = entry.stat(follow_symlinks=False)
                    except OSError:
                        continue
                    if entry.is_symlink() or (os.name == "nt" and st.st_reparse_tag == stat.IO_REPARSE_TAG_MOUNT_POINT):
                        continue
                    name = prefix + entry.name
                    if is_dir:
                        folders.append(name)
                        pending.append((entry.path, name + "/"))
                    elif stat.S_ISREG(st.st_mode):
                        key = meta_key(entry.path, st)
                        d = durations.get(key)
                        if d is None and st.st_mtime < cutoff and retry.get(key, 0) <= now:
                            missing.append(entry.path)
                        clips.append({"name": name, "size": st.st_size, "mtime": st.st_mtime,
                                      "duration": d, "trim": trims.get(name), "mix": mixes.get(name)})
        except OSError:
            continue
    clips.sort(key=lambda c: c["mtime"], reverse=True)
    if missing and state["ffprobe"]:
        with _meta_lock:
            if not _meta_busy:
                _meta_busy = True
                threading.Thread(target=fill_durations, args=(missing,), daemon=True).start()
    return {"folder": folder, "folders": sorted(folders, key=str.casefold), "clips": clips, "ffmpeg": bool(state["ffmpeg"]),
            "limitMB": DISCORD_LIMIT_MB, "windows": os.name == "nt", "version": VERSION,
            "trackNames": load_prefs().get("track_names", {}), "obsTrackNames": dict(_obs_track_names)}


def cached_preview(fp, kind, subfolder, suffix, commands, timeout):
    """Write successful previews atomically, sharing one encoder per result."""
    try:
        version = meta_key(fp, os.stat(fp))
    except OSError:
        return None
    key = hashlib.sha1((kind + "|" + version).encode()).hexdigest()
    folder = cache_dir(subfolder)
    out = os.path.join(folder, key + suffix)
    with cache_job(out):
        try:
            if os.path.getsize(out) > 0:
                return out
        except FileNotFoundError:
            pass
        ff = state["ffmpeg"]
        if not ff:
            return None
        for args in commands():
            fd, tmp = tempfile.mkstemp(suffix=suffix, dir=folder)
            os.close(fd)
            try:
                slots = _strip_slot if kind == "strip" else _preview_slots if kind == "thumb" else _media_slots
                with slots:
                    r = run([ff, "-hide_banner", "-loglevel", "error", "-nostdin", "-y"] + args + [tmp], timeout)
                if r.returncode == 0 and os.path.getsize(tmp) > 0:
                    os.replace(tmp, out)
                    return out
            finally:
                try:
                    os.remove(tmp)
                except FileNotFoundError:
                    pass
    return None


def thumb_for(fp):
    def commands():
        yield ["-threads", "1", "-i", fp, "-frames:v", "1", "-vf", "scale=480:-2:flags=fast_bilinear", "-q:v", "4"]
        for seek in ("1", "0"):
            yield ["-ss", seek, "-i", fp, "-frames:v", "1", "-vf", "scale=480:-2", "-q:v", "4"]
    return cached_preview(fp, "thumb", "thumbs", ".jpg", commands, 30)


_pkt_cache = {}                 # meta key -> (video packets, audio packets); last few clips only
_pkt_lock = threading.Lock()


def packets_for(fp):
    """Every packet's time and size, read from the file index (no decoding, fast)."""
    try:
        key = meta_key(fp, os.stat(fp))
    except OSError:
        return None
    with cache_job(("packets", key)):
        with _pkt_lock:
            if key in _pkt_cache:
                return _pkt_cache[key]
        packets = read_packets(fp)
        if packets is not None:
            with _pkt_lock:
                _pkt_cache[key] = packets
                if len(_pkt_cache) > 4:
                    _pkt_cache.pop(next(iter(_pkt_cache)))
        return packets


def read_packets(fp):
    probe = state["ffprobe"]
    if not probe:
        return None
    r = media_run([probe, "-v", "error", "-show_entries",
                   "packet=codec_type,stream_index,pts_time,dts_time,size,flags", "-of", "csv=p=0", fp], 60)
    if r.returncode:
        return None
    video, audio = [], []
    primary = None
    for line in r.stdout.splitlines():
        fields = line.split(",", 6)
        if len(fields) < 6 or fields[0] not in ("video", "audio"):
            continue
        kind, index, pts, dts, size, flags = fields[:6]
        if kind == "video":
            if primary is None:
                primary = index
            if index != primary:
                continue
        try:
            (video if kind == "video" else audio).append(
                (float(dts if pts in ("", "N/A") else pts), int(size), "K" in flags))
        except ValueError:
            continue
    video.sort()
    audio.sort()
    return video, audio


def estimate_trim(name, start, end):
    """Bytes a lossless trim of [start, end] will take, the same way ffmpeg cuts it."""
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    pk = packets_for(fp)
    if not pk or not pk[0]:
        raise ValueError("Can't measure this clip.")
    video, audio = pk
    start, end = max(0.0, float(start)), float(end)
    first = video[0][0]
    kf = first
    for t, _size, key in video:          # a lossless cut has to begin on the keyframe before start
        if t > start + first + 1e-3:
            break
        if key:
            kf = t
    lo, hi = kf, start + first + (end - start)
    total = n = 0
    for t, size, _k in video:
        if lo - 1e-3 <= t < hi:
            total += size; n += 1
    for t, size, _k in audio:
        if lo - 0.05 <= t < hi:
            total += size; n += 1
    total = int(total * 1.003 + n * 24 + 8192)   # container overhead
    return {"bytes": total, "start": round(kf - first, 3)}


_track_cache = {}


def audio_tracks(fp):
    """The clip's audio tracks in order, with any names OBS wrote into the file."""
    try:
        key = meta_key(fp, os.stat(fp))
    except OSError:
        return []
    probe = state["ffprobe"]
    if not probe:
        return []
    with cache_job(("tracks", key)):
        with _pkt_lock:
            if key in _track_cache:
                return _track_cache[key]
        tracks = []
        r = media_run([probe, "-v", "error", "-select_streams", "a", "-show_entries",
                 "stream=index,codec_name:stream_tags=title,handler_name", "-of", "json", fp], 30)
        if r.returncode:
            return []
        try:
            for st in json.loads(r.stdout or "{}").get("streams", []):
                tags = st.get("tags") or {}
                nm = (tags.get("title") or tags.get("handler_name") or "").strip()
                low = nm.lower()
                if low in ("soundhandler", "sound media handler", "core media audio", "audio", "stereo", "") or \
                        low.startswith(("isomedia", "gpac")) or re.fullmatch(r"(audio\s*)?track\s*\d*", low):
                    nm = ""
                tracks.append({"name": nm, "codec": st.get("codec_name", "")})
        except ValueError:
            return []
        with _pkt_lock:
            _track_cache[key] = tracks
            if len(_track_cache) > 50:
                _track_cache.pop(next(iter(_track_cache)))
        return tracks


def editable_tracks(n):
    """With one track it's the whole mix. With several, OBS convention: track 1 = everything, 2+ = separate sources."""
    return [0] if n <= 1 else list(range(1, n))


def audio_plan(mix, n):
    """How to build the exported audio: ('keep',), ('none',) or ('filter', filter_complex)."""
    mix = clean_mix(mix)
    if not mix or n == 0:
        return ("keep",)
    vols, mutes = mix["vols"], mix["mutes"]
    active = []
    for k in editable_tracks(n):
        v = vols[k] if k < len(vols) else 1.0
        m = mutes[k] if k < len(mutes) else False
        if not m and v > 0.001:
            # Match the editor's boost curve above unity (200% = +12 dB).
            active.append((k, min(4.0, v * v) if v > 1 else v))
    if not active:
        return ("none",)
    boosted = any(v > 1.0 for _k, v in active) or len(active) > 1
    tail = ",alimiter=limit=0.97:level=0:latency=1" if boosted else ""
    if len(active) == 1:
        k, v = active[0]
        return ("filter", "[0:a:%d]volume=%.3f%s[aout]" % (k, v, tail))
    parts = ["[0:a:%d]volume=%.3f[t%d]" % (k, v, k) for k, v in active]
    ins = "".join("[t%d]" % k for k, _v in active)
    return ("filter", ";".join(parts) + ";%samix=inputs=%d:normalize=0:duration=longest%s[aout]"
            % (ins, len(active), tail))


def audio_preview(name, k):
    """One audio track on its own, so the editor can play and mix tracks separately."""
    fp = resolve_clip(name)
    if not fp:
        return None
    n = len(audio_tracks(fp))
    if k < 0 or k >= n:
        return None
    def commands():
        for codec in (["-c:a", "copy"], ["-c:a", "aac", "-b:a", "160k"]):
            yield ["-i", fp, "-map", "0:a:%d" % k, "-vn"] + codec + ["-movflags", "+faststart"]
    return cached_preview(fp, "audio|%d" % k, "audio", ".m4a", commands, 120)


def wave_for(name, k):
    fp = resolve_clip(name)
    if not fp or k < 0 or k >= len(audio_tracks(fp)):
        return None
    def commands():
        yield ["-i", fp, "-filter_complex",
               "[0:a:%d]aformat=channel_layouts=mono,showwavespic=s=1600x80:colors=white:scale=sqrt" % k,
               "-frames:v", "1"]
    return cached_preview(fp, "wave|%d" % k, "thumbs", ".png", commands, 120)


def packets_json(name):
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    pk = packets_for(fp)
    if not pk or not pk[0]:
        raise ValueError("Can't measure this clip.")
    video, audio = pk
    return {"tracks": audio_tracks(fp),
            "vt": [round(t, 4) for t, _s, _k in video], "vs": [s for _t, s, _k in video],
            "vk": [round(t, 4) for t, _s, k in video if k],
            "at": [round(t, 4) for t, _s, _k in audio], "as": [s for _t, s, _k in audio]}


def strip_for(fp):
    """A row of frames across the whole clip, shown behind the trim timeline."""
    def commands():
        dur = duration_of(fp)
        if not dur:
            return
        n = STRIP_FRAMES
        if dur < 12:
            yield ["-threads", "4", "-i", fp, "-an", "-vf",
                   "fps=%d/%.6f,scale=192:108:flags=fast_bilinear:force_original_aspect_ratio=increase,"
                   "crop=192:108,tile=%dx1" % (n, dur, n), "-frames:v", "1", "-q:v", "5"]
        # Decode only random access frames for long recordings. Preserve evenly
        # spaced samples on short clips where there may be just one keyframe.
        for quick in ([True, False] if dur >= 12 else [False]):
            args = ["-filter_complex_threads", "1"]
            for i in range(n):
                if quick:
                    args += ["-noaccurate_seek", "-skip_frame", "nokey"]
                args += ["-ss", "%.3f" % (dur * (i + 0.5) / n), "-threads", "1", "-i", fp]
            chains = ";".join("[%d:v:0]trim=end_frame=1,setpts=PTS-STARTPTS,"
                              "scale=192:108:flags=fast_bilinear:force_original_aspect_ratio=increase,"
                              "crop=192:108,setsar=1[v%d]" % (i, i) for i in range(n))
            yield args + ["-filter_complex", chains + ";" + "".join("[v%d]" % i for i in range(n)) +
                          "hstack=inputs=%d" % n, "-frames:v", "1", "-q:v", "5"]
        yield ["-i", fp, "-an", "-vf", "fps=%d/%.3f,scale=192:108:force_original_aspect_ratio=increase,"
               "crop=192:108,tile=%dx1" % (n, dur, n), "-frames:v", "1", "-q:v", "5"]
    return cached_preview(fp, "strip", "thumbs", ".jpg", commands, 120)


_encoder = {"name": None}


def pick_encoder():
    """Use the graphics card's encoder when it works (much faster), otherwise the CPU (libx264)."""
    if _encoder["name"]:
        return _encoder["name"]
    ff = state["ffmpeg"]
    choice = "libx264"
    if ff:
        for enc in ("h264_nvenc", "h264_amf", "h264_qsv"):
            try:
                r = run([ff, "-hide_banner", "-loglevel", "error", "-f", "lavfi",
                         "-i", "color=c=black:s=640x360:r=30:d=0.5", "-c:v", enc, "-f", "null", "-"], 20)
                if r.returncode == 0:
                    choice = enc
                    break
            except Exception:
                pass
    _encoder["name"] = choice
    log("Compression encoder: %s" % choice)
    return choice


def encoder_args(enc, v):
    rate = ["-b:v", "%dk" % v, "-maxrate", "%dk" % int(v * 1.1), "-bufsize", "%dk" % (v * 2)]
    if enc == "h264_nvenc":
        return ["-c:v", enc, "-preset", "p5", "-rc", "cbr"] + rate
    if enc == "h264_amf":
        return ["-c:v", enc, "-quality", "quality", "-rc", "cbr"] + rate
    if enc == "h264_qsv":
        return ["-c:v", enc, "-preset", "medium"] + rate
    return ["-c:v", "libx264", "-preset", "veryfast"] + rate


_exports = {}
_exports_lock = threading.Lock()


def export_progress(job):
    with _exports_lock:
        return _exports.get(job, {})


def report_progress(job, label, seconds, duration, started):
    elapsed = time.monotonic() - started
    percent = min(99, int(100 * seconds / duration))
    eta = None
    if seconds > 0 and elapsed >= 0.5:
        eta = max(0, math.ceil((duration - seconds) * elapsed / seconds))
    with _exports_lock:
        _exports[job] = {"label": label, "percent": percent, "eta": eta}


def run_export(cmd, timeout, job, label, duration):
    queue = getattr(threading.current_thread(), "clip_queue", None)
    if queue and queue.closed:
        raise ValueError("Export cancelled.")
    if not job:
        return run(cmd, timeout)
    args = [cmd[0], "-nostdin", "-progress", "pipe:1", "-nostats"] + cmd[1:]
    started = time.monotonic()
    report_progress(job, label, 0, duration, started)
    try:
        # Drain progress continuously, keeping diagnostics on a separate stream.
        with tempfile.TemporaryFile() as errors, subprocess.Popen(
                args, stdout=subprocess.PIPE, stderr=errors, creationflags=NO_WINDOW) as proc:
            if queue:
                with queue.lock:
                    queue.processes[job] = proc
                    if queue.closed:
                        proc.kill()
            timer = threading.Timer(timeout, proc.kill)
            timer.start()
            try:
                for line in proc.stdout:
                    if line.startswith(b"out_time_us="):
                        value = line.partition(b"=")[2].strip()
                        if value.isdigit():
                            report_progress(job, label, int(value) / 1e6, duration, started)
                proc.wait()
            finally:
                timer.cancel()
            errors.seek(0)
            return subprocess.CompletedProcess(args, proc.returncode, stderr=errors.read().decode("utf-8", "replace"))
    finally:
        if queue:
            with queue.lock:
                queue.processes.pop(job, None)
        with _exports_lock:
            _exports.pop(job, None)


def do_trim(d, out_path=None):
    fp = resolve_clip(d.get("name", ""))
    if not fp:
        raise ValueError("Clip not found.")
    ff = state["ffmpeg"]
    if not ff:
        raise ValueError("ffmpeg isn't installed, so trimming is unavailable.")
    start = max(0.0, float(d.get("start", 0)))
    end = float(d.get("end", 0))
    dur = end - start
    if not math.isfinite(dur) or dur < 0.3:
        raise ValueError("Selection is too short.")
    mode = d.get("mode", "copy")

    stem = os.path.splitext(os.path.basename(fp))[0]
    folder = os.path.dirname(fp)
    mix = clean_mix(d.get("mix"))
    track_count = len(audio_tracks(fp)) if mix else 0
    if mix and not track_count:
        raise ValueError("Could not verify the audio tracks. Reopen the clip before exporting this mix.")
    plan = audio_plan(mix, track_count)
    if start > 0:
        length = duration_of(fp)
        if length and start >= length:
            raise ValueError("The selection starts after the end of the clip.")

    # MP4 edit lists hide decoder preroll without re-encoding the video.
    # Keep the existing accurate encoder for incompatible or poorly timed streams.
    if d.get("autoCut") and mode != "fit" and out_path and out_path.lower().endswith(".mp4") and state["ffprobe"]:
        maps = ["-map", "0:v:0", "-c:v", "copy"]
        if plan[0] == "filter":
            maps += ["-filter_complex", plan[1], "-map", "[aout]", "-c:a", "aac", "-b:a", "160k"]
        elif plan[0] == "none":
            maps += ["-an"]
        else:
            maps += ["-map", "0:a?", "-c:a", "copy"]
        cmd = [ff, "-v", "error", "-xerror", "-abort_on", "empty_output+empty_output_stream",
               "-y", "-ss", "%.6f" % start, "-i", fp, "-t", "%.6f" % dur] + maps + [
               "-use_editlist", "1", out_path]
        result = run_export(cmd, 120, d.get("job"), "Fast trim", dur)
        if result.returncode == 0:
            try:
                check = run([state["ffprobe"], "-v", "error", "-show_entries",
                             "stream=codec_type,start_time,duration", "-of", "json", out_path], 12)
                streams = json.loads(check.stdout)["streams"]
                video = next(s for s in streams if s["codec_type"] == "video")
                if (check.returncode == 0 and abs(float(video["start_time"])) < 0.05
                        and abs(float(video["duration"]) - dur) < min(0.1, dur * 0.1)
                        and all(abs(float(s["start_time"])) < 0.1 for s in streams)):
                    return {"ok": True, "name": clip_name(out_path), "size": os.path.getsize(out_path)}
            except (KeyError, ValueError, TypeError, StopIteration, OSError, subprocess.SubprocessError):
                pass
    accurate = bool(d.get("accurate")) and mode != "fit"
    if accurate and start == 0:
        source_duration = duration_of(fp)
        accurate = not source_duration or end < source_duration - 0.001

    job = d.get("job")
    label = "Fast · Stream copy"
    use_nvenc = False
    if accurate:
        ext = ".webm" if fp.lower().endswith(".webm") else ".mp4"
        out = out_path or unique_path(folder, stem + " - trim", ext)
        webm = out.lower().endswith(".webm")
        if plan[0] == "filter":
            audio = ["-filter_complex", plan[1], "-map", "[aout]"]
        elif plan[0] == "none":
            audio = ["-an"]
        else:
            audio = ["-map", "0:a?"]
        if plan[0] != "none":
            audio += ["-c:a", "libopus" if webm else "aac", "-b:a", "160k"]
        cpu = ["-c:v", "libx264", "-preset", "veryfast", "-crf", "18"]
        use_nvenc = not webm and pick_encoder() == "h264_nvenc"
        if webm:
            video = ["-c:v", "libvpx-vp9", "-crf", "28", "-b:v", "0", "-cpu-used", "5", "-row-mt", "1"]
            label = "Exact · VP9 CPU"
        elif use_nvenc:
            video = ["-c:v", "h264_nvenc", "-preset", "p4", "-rc", "vbr", "-cq", "18", "-b:v", "0"]
            label = "Exact · NVIDIA NVENC"
        else:
            video = cpu
            label = "Exact · CPU"
        inputs = [ff, "-hide_banner", "-loglevel", "error", "-y", "-ss", "%.6f" % start, "-i", fp,
                  "-t", "%.6f" % dur, "-map", "0:v:0"] + audio
        output = [out] if webm else ["-movflags", "+faststart", out]
        cmd = inputs + video + output
        timeout = 1800
    elif mode == "fit":
        label = "Compressing copy"
        total_kbps = float(d.get("target_bytes") or FIT_TARGET_BYTES) * 8 / 1000 / dur * 0.94
        audio_kbps = 128 if total_kbps > 1000 else 64
        v = int(total_kbps - audio_kbps)
        if v < 250:
            raise ValueError("That selection is too long to fit under %d MB. Trim it shorter."
                             % DISCORD_LIMIT_MB)
        if v < 1200:
            height = 480
        elif v < 3000:
            height = 720
        else:
            height = 1080
        out = out_path or unique_path(folder, stem + " - discord", ".mp4")
        if plan[0] == "filter":
            amap = ["-filter_complex", plan[1], "-map", "0:v:0", "-map", "[aout]"]
        elif plan[0] == "none":
            amap = ["-map", "0:v:0"]
        else:
            amap = ["-map", "0:v:0", "-map", "0:a:0?"]
        acodec = ["-an"] if plan[0] == "none" else ["-c:a", "aac", "-b:a", "%dk" % audio_kbps]
        cmd = [ff, "-hide_banner", "-loglevel", "error", "-y",
               "-ss", "%.3f" % start, "-i", fp, "-t", "%.3f" % dur] + amap + [
               "-vf", "scale=-2:'min(%d,ih)'" % height] + encoder_args(pick_encoder(), v) + [
               "-pix_fmt", "yuv420p"] + acodec + ["-movflags", "+faststart", out]
        timeout = 900
    else:
        out = out_path or unique_path(folder, stem + " - trim", ".webm" if fp.lower().endswith(".webm") else ".mp4")
        webm = out.endswith(".webm")
        if start > 0:
            # the copied video starts on the keyframe before `start`; start the remade audio there too
            try:
                kf = estimate_trim(d.get("name", ""), start, end)["start"]
                if 0 <= kf <= start:
                    start = kf + 0.001 if kf else 0
                    dur = end - start
            except Exception:
                pass
        if plan[0] == "filter":      # video stays a lossless copy; only the audio is re-made
            amap = ["-filter_complex", plan[1], "-map", "0:v:0", "-map", "[aout]", "-c:v", "copy"] + \
                   (["-c:a", "libopus", "-b:a", "128k"] if webm else ["-c:a", "aac", "-b:a", "160k"])
        elif plan[0] == "none":
            amap = ["-map", "0:v:0", "-c:v", "copy", "-an"]
        else:
            amap = ["-map", "0:v:0", "-map", "0:a?", "-c", "copy"]
        cmd = [ff, "-hide_banner", "-loglevel", "error", "-y",
               "-ss", "%.3f" % start, "-i", fp, "-t", "%.3f" % dur] + amap + \
              ["-avoid_negative_ts", "make_zero"] + \
              ([] if webm else ["-movflags", "+faststart"]) + [out]
        timeout = 120

    # FFmpeg can otherwise exit successfully after writing just the container header.
    cmd[1:1] = ["-abort_on", "empty_output+empty_output_stream"]
    r = run_export(cmd, timeout, job, label, dur)
    if use_nvenc and r.returncode != 0:
        inputs[1:1] = ["-abort_on", "empty_output+empty_output_stream"]
        r = run_export(inputs + cpu + output, timeout, job, "Exact · CPU fallback", dur)
    if r.returncode != 0 or not os.path.isfile(out):
        try:
            os.remove(out)
        except OSError:
            pass
        msg = (r.stderr or "").strip().splitlines()
        raise ValueError("ffmpeg failed: " + (msg[-1] if msg else "unknown error"))
    if not out_path:
        push_event("created", clip_name(out))
    return {"ok": True, "name": clip_name(out), "size": os.path.getsize(out)}


@file_change
def rename_clip(name, new):
    ensure_not_pending(name)
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    ext = os.path.splitext(name)[1]
    new = BAD_NAME_CHARS.sub("", (new or "").strip()).strip().lstrip(".").rstrip(". ")
    if new.lower().endswith(ext.lower()):
        new = new[:-len(ext)].rstrip(". ")
    if not new:
        raise ValueError("Enter a name.")
    target = os.path.join(os.path.dirname(fp), new + ext)
    if os.path.normcase(target) == os.path.normcase(fp):
        return {"ok": True, "name": clip_name(fp)}
    if os.path.exists(target):
        raise ValueError("A clip with that name already exists.")
    rename_new(fp, target)
    forget_trim(clip_name(fp), clip_name(target))
    push_event("renamed", clip_name(target))
    return {"ok": True, "name": clip_name(target)}


def find_app_browser():
    """Chrome if installed, otherwise Edge (ships with Windows). App mode = no tabs or address bar."""
    pf86 = os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)")
    pf = os.environ.get("ProgramFiles", r"C:\Program Files")
    local = os.environ.get("LOCALAPPDATA", "")
    for p in [os.path.join(pf, "Google", "Chrome", "Application", "chrome.exe"),
              os.path.join(pf86, "Google", "Chrome", "Application", "chrome.exe"),
              os.path.join(local, "Google", "Chrome", "Application", "chrome.exe"),
              os.path.join(pf86, "Microsoft", "Edge", "Application", "msedge.exe"),
              os.path.join(pf, "Microsoft", "Edge", "Application", "msedge.exe")]:
        if os.path.isfile(p):
            return p
    for name in ("chrome", "google-chrome", "chromium", "msedge"):
        found = shutil.which(name)
        if found:
            return found
    return None


def open_fullscreen(name, t):
    """Play a clip fullscreen on the whole monitor (a dock can only fill itself)."""
    if not resolve_clip(name):
        raise ValueError("Clip not found.")
    exe = find_app_browser()
    if not exe:
        raise ValueError("No Edge or Chrome found for fullscreen.")
    url = "http://127.0.0.1:%d/watch?c=%s&t=%.2f" % (state["port"], urllib.parse.quote(name), float(t or 0))
    subprocess.Popen([exe, "--app=" + url, "--start-fullscreen",
                      "--user-data-dir=" + cache_dir("player"),
                      "--no-first-run", "--no-default-browser-check",
                      "--autoplay-policy=no-user-gesture-required"])
    return {"ok": True}


def ps_quote(path):
    return "'" + path.replace("'", "''") + "'"


_last_export = {"path": None}


def load_prefs():
    try:
        with open(os.path.join(cache_dir(), "prefs.json"), "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def set_track_name(k, name):
    p = load_prefs()
    names = p.get("track_names", {})
    name = re.sub(r"[\x00-\x1f]", "", (name or "").strip())[:30]
    if name:
        names[str(int(k))] = name
    else:
        names.pop(str(int(k)), None)
    p["track_names"] = names
    save_prefs(p)
    return {"ok": True, "trackNames": names}


def save_prefs(p):
    try:
        with open(os.path.join(cache_dir(), "prefs.json"), "w", encoding="utf-8") as f:
            json.dump(p, f)
    except Exception:
        pass


def ask_save_path(default_dir, default_name, ext):
    """Show the normal Windows Save As window on top of everything; returns the chosen path or None."""
    if os.name != "nt":
        raise ValueError("The Save As window only works on Windows.")
    kind = "WebM video" if ext == ".webm" else "MP4 video"
    ps = ("[Console]::OutputEncoding = [Text.Encoding]::UTF8; "
          "Add-Type -AssemblyName System.Windows.Forms; Add-Type -AssemblyName System.Drawing; "
          "$owner = New-Object System.Windows.Forms.Form; $owner.TopMost = $true; $owner.Opacity = 0; "
          "$owner.ShowInTaskbar = $false; $owner.StartPosition = 'CenterScreen'; "
          "$owner.Size = New-Object System.Drawing.Size(1,1); $owner.Show(); $owner.Activate(); "
          "$d = New-Object System.Windows.Forms.SaveFileDialog; "
          "$d.Title = 'Save trimmed clip'; "
          "$d.Filter = %s; $d.DefaultExt = %s; $d.AddExtension = $true; $d.OverwritePrompt = $true; "
          "$d.InitialDirectory = %s; $d.FileName = %s; "
          "if ($d.ShowDialog($owner) -eq [System.Windows.Forms.DialogResult]::OK) { [Console]::Out.Write($d.FileName) }; "
          "$owner.Close()") % (ps_quote("%s (*%s)|*%s" % (kind, ext, ext)), ps_quote(ext.lstrip(".")),
                                ps_quote(default_dir), ps_quote(default_name))
    r = subprocess.run(["powershell.exe", "-NoProfile", "-NonInteractive", "-STA", "-Command", ps],
                       capture_output=True, encoding="utf-8", errors="replace",
                       creationflags=NO_WINDOW, timeout=1800)
    path = (r.stdout or "").strip()
    return path or None


def source_clip(d):
    fp = resolve_clip(d.get("name"))
    if not fp:
        raise ValueError("Clip not found.")
    return fp


def output_extension(fp):
    return ".webm" if fp.lower().endswith(".webm") else ".mp4"


def edited_path(fp, folder, fit=False):
    stem = os.path.splitext(os.path.basename(fp))[0]
    suffix = " - discord" if fit else " - trim"
    if not stem.casefold().endswith(suffix):
        stem += suffix
    return os.path.join(folder, stem + (".mp4" if fit else output_extension(fp)))


def file_version(path):
    try:
        st = os.stat(path)
        return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns
    except FileNotFoundError:
        return None


def render_edit(d, fp, target, *, replace=False, organize_source=True, expected=None):
    """Render privately, publish the finished file, then handle the original."""
    source_version = file_version(fp)
    if expected and expected != (fp, source_version, os.path.realpath(os.path.dirname(target))):
        raise ValueError("The clip or destination changed while queued. Open it again and retry.")
    if source_version is None:
        raise ValueError("Clip not found.")
    source_name = clip_name(fp)
    target_version = file_version(target) if replace else None
    if replace and target_version and os.path.samefile(fp, target):
        raise ValueError("Choose a different file name to preserve the source.")
    folder = os.path.dirname(target)
    with temporary_video(folder, os.path.splitext(target)[1].lower()) as tmp:
        do_trim(d, out_path=tmp)
        size = os.path.getsize(tmp)
        if not size:
            raise ValueError("The encoder produced an empty clip.")
        with _file_lock:
            if expected and (getattr(threading.current_thread(), "clip_queue").closed
                             or os.path.realpath(folder) != expected[2] or not in_library(folder)):
                raise ValueError("Export cancelled or destination changed.")
            if organize_source:
                ensure_not_pending(source_name)
            if replace and in_library(target):
                ensure_not_pending(clip_name(target))
            if resolve_clip(source_name) != fp or file_version(fp) != source_version:
                raise ValueError("The source clip changed during saving. Open it again and retry.")
            if replace:
                if file_version(target) != target_version:
                    raise ValueError("The destination changed during saving. Choose it again.")
                if target_version is None:
                    rename_new(tmp, target)
                else:
                    os.replace(tmp, target)
            else:
                target = publish_unique(tmp, target)
            name = clip_name(target)
            result = {"ok": True, "name": name, "path": target, "size": size}
            if in_library(target):
                if replace and target_version:
                    forget_trim(name)
                push_event("created", name)
                if organize_source and not in_originals(fp) and not in_originals(target):
                    try:
                        if d.get("keepOriginal", True):
                            archived = archive_original(fp, folder)
                            forget_trim(source_name, clip_name(archived))
                        else:
                            delete_clip(source_name)
                    except (OSError, ValueError, subprocess.SubprocessError) as e:
                        result["warning"] = "Edit saved. Could not finish organizing the source: %s" % e
            _last_export["path"] = target
            return result


def save_trim_as(d):
    fp = source_clip(d)
    ext = output_extension(fp)
    start_dir = load_prefs().get("export_dir")
    if not start_dir or not os.path.isdir(start_dir):
        start_dir = os.path.dirname(fp)
    path = ask_save_path(start_dir, os.path.basename(edited_path(fp, start_dir)), ext)
    if not path:
        return {"ok": True, "cancelled": True}
    if not path.lower().endswith(ext):
        path += ext
    result = render_edit(d, fp, path, replace=True, organize_source=not d.get("exportOnly", False))
    with _file_lock:
        prefs = load_prefs()
        prefs["export_dir"] = os.path.dirname(path)
        save_prefs(prefs)
    return result


def save_trim_auto(d):
    fp = source_clip(d)
    return render_edit(d, fp, edited_path(fp, os.path.dirname(fp)))


def export_trim(d):
    fp = source_clip(d)
    target = edited_path(fp, os.path.dirname(fp), fit=d.get("mode") == "fit")
    return render_edit(d, fp, target, organize_source=False)


def organize_paths(d):
    fp = source_clip(d)
    rel = d.get("folder")
    if not isinstance(rel, str):
        raise ValueError("Choose a destination folder.")
    parts = rel.replace("\\", "/").split("/") if rel else []
    if any(not p or p.startswith(".") or BAD_NAME_CHARS.search(p) or p.endswith((".", " "))
           for p in parts):
        raise ValueError("Choose a folder inside the library.")
    folder = os.path.abspath(os.path.join(state["folder"], *parts))
    if not in_library(folder) or in_originals(folder) or not os.path.isdir(folder):
        raise ValueError("Choose an existing game folder or the library root.")
    return fp, folder


def organize_clip(d, *, expected=None):
    mode = d.get("mode")
    if mode not in ("move", "edit"):
        raise ValueError("Choose move or edit.")
    with _file_lock:
        fp, folder = organize_paths(d)
        ensure_not_pending(d["name"])
        if mode == "move":
            target = fp
            if not os.path.samefile(folder, os.path.dirname(fp)):
                target = move_unique(fp, os.path.join(folder, os.path.basename(fp)))
                forget_trim(clip_name(fp), clip_name(target))
                push_event("renamed", clip_name(target))
            return {"ok": True, "name": clip_name(target), "path": target, "size": os.path.getsize(target)}
    return render_edit(dict(d, mode="copy", autoCut=True, accurate=True), fp, edited_path(fp, folder), expected=expected)


class ExportQueue:
    """Two independent exports, with serialized publication under _file_lock."""
    PARALLEL = 2
    LIMIT = 50

    def __init__(self):
        self.lock = threading.RLock()
        self.jobs = {}
        self.pending = {}
        self.waiting = deque()
        self.workers = set()
        self.processes = {}
        self.closed = False

    def submit(self, d):
        job = d.get("job")
        if not isinstance(job, str) or not job.strip() or len(job) > 128:
            raise ValueError("Provide a unique job ID.")
        if d.get("mode") != "edit":
            raise ValueError("Only edits can be queued.")
        with _file_lock, self.lock:
            if self.closed:
                raise ValueError("Export queue is closing.")
            if job in self.jobs:
                raise ValueError("This job ID has already been submitted.")
            fp, folder = organize_paths(d)
            ensure_not_pending(d["name"])
            version = file_version(fp)
            if not version:
                raise ValueError("Clip not found.")
            if len(self.jobs) >= self.LIMIT:
                oldest = next((k for k, v in self.jobs.items() if v["status"] in ("done", "error")), None)
                if oldest is None:
                    raise ValueError("Export queue is full.")
                del self.jobs[oldest]
            row = dict(job=job, name=clip_name(fp), status="queued", label="Queued", percent=0, eta=None)
            self.jobs[job] = row
            key = os.path.normcase(os.path.realpath(fp))
            self.pending[key] = job
            self.waiting.append((d, row, key, (fp, version, os.path.realpath(folder))))
            if len(self.workers) < self.PARALLEL:
                worker = threading.Thread(target=self.run, name="Clip Library export", daemon=True)
                worker.clip_queue = self
                self.workers.add(worker)
                worker.start()
        push_event("queue", row["name"])
        return {"ok": True, "job": job}

    def snapshot(self):
        with self.lock:
            rows = [dict(row) for row in self.jobs.values()]
            for row in rows:
                if row["status"] == "running":
                    row.update(export_progress(row["job"]))
            return {"jobs": rows}

    def run(self):
        while True:
            with self.lock:
                if self.closed or not self.waiting:
                    self.workers.discard(threading.current_thread())
                    return
                d, row, key, expected = self.waiting.popleft()
                threading.current_thread().clip_job = row["job"]
                row.update(status="running", label="Preparing")
            try:
                result = organize_clip(d, expected=expected)
                outcome = dict(status="done", label="Saved", percent=100, result=result)
            except Exception as exc:
                outcome = dict(status="error", label="Failed", error=str(exc))
            with self.lock:
                self.pending.pop(key, None)
                row.update(outcome)
                push_event("queue", row["name"])

    def close(self):
        with self.lock:
            self.closed = True
            self.waiting.clear()
            workers = list(self.workers)
            for proc in self.processes.values():
                proc.kill()
        # An export that already published its output must finish handling the
        # source before the next instance can reuse the same paths.
        for worker in workers:
            worker.join(timeout=2)
        with _file_lock, self.lock:
            self.pending.clear()
            self.jobs.clear()


_queue = ExportQueue()


def ensure_not_pending(name):
    fp = resolve_clip(name)
    if fp:
        key = os.path.normcase(os.path.realpath(fp))
        with _queue.lock:
            owner = _queue.pending.get(key)
            thread = threading.current_thread()
            if owner and (thread not in _queue.workers or getattr(thread, "clip_job", None) != owner):
                raise ValueError("This clip is queued for export. Wait until it finishes.")


@file_change
def move_many(data):
    names = data.get("names")
    if not isinstance(names, list) or not names or not all(isinstance(n, str) for n in names):
        raise ValueError("Select clips to move.")
    moved, failed = [], []
    # Snapshot before moving so a newly published file cannot become a later input.
    sources = {}
    for name in names:
        sources.setdefault(os.path.normcase(name), name)
    existing = []
    for name in sources.values():
        if resolve_clip(name):
            existing.append(name)
        else:
            failed.append({"name": name, "error": "Clip not found."})
    for name in existing:
        try:
            result = organize_clip({"mode": "move", "name": name, "folder": data.get("folder")})
            moved.append({"from": name, "name": result["name"]})
        except (OSError, ValueError) as error:
            failed.append({"name": name, "error": str(error)})
    return {"ok": True, "moved": moved, "failed": failed}


def reveal_last_export():
    p = _last_export["path"]
    if p and os.path.exists(p) and os.name == "nt":
        subprocess.Popen('explorer /select,"%s"' % p)
    return {"ok": True}


def set_clipboard_file(path):
    if os.name != "nt":
        raise ValueError("Copying files to the clipboard only works on Windows.")
    # Windows PowerShell 5.1 (powershell.exe) supports Set-Clipboard -LiteralPath
    r = run(["powershell.exe", "-NoProfile", "-NonInteractive", "-STA", "-Command",
             "Set-Clipboard -LiteralPath " + ps_quote(path)], 20)
    if r.returncode != 0:
        raise ValueError("Couldn't copy: " + (r.stderr or "").strip()[:200])


def copy_trimmed(d):
    """Trim into a temporary file (not the clip library) and put it on the clipboard."""
    fp = resolve_clip(d.get("name", ""))
    if not fp:
        raise ValueError("Clip not found.")
    share = cache_dir("share")
    now = time.time()
    for entry in os.scandir(share):                 # tidy up copies older than a day
        try:
            if now - entry.stat().st_mtime > 86400:
                if entry.is_dir():
                    shutil.rmtree(entry.path, ignore_errors=True)
                else:
                    os.remove(entry.path)
        except OSError:
            pass
    folder = tempfile.mkdtemp(prefix="clip-", dir=share)
    ext = ".webm" if fp.lower().endswith(".webm") else ".mp4"
    stem = os.path.splitext(os.path.basename(fp))[0]
    d = dict(d)
    if d.get("end") is None:                        # whole clip
        d["start"], d["end"] = 0, duration_of(fp) or 0
    limit = DISCORD_LIMIT_MB * 1_000_000
    out = os.path.join(folder, stem + ext)
    r = do_trim(dict(d, mode="copy"), out_path=out)   # instant, full quality
    compressed = False
    if r["size"] > limit:                            # too big: re-encode just this copy to fit
        os.remove(out)
        out = os.path.join(folder, stem + ".mp4")
        target = FIT_TARGET_BYTES
        for _attempt in range(3):
            r = do_trim(dict(d, mode="fit", target_bytes=target), out_path=out)
            if r["size"] <= limit:
                break
            target = int(target * 0.85)              # overshot a little: try again a bit smaller
        if r["size"] > limit:
            shutil.rmtree(folder, ignore_errors=True)
            raise ValueError("Couldn't get it under %d MB. Trim it shorter." % DISCORD_LIMIT_MB)
        compressed = True
    set_clipboard_file(out)
    return {"ok": True, "size": r["size"], "compressed": compressed}


def copy_to_clipboard(name):
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    if os.name != "nt":
        raise ValueError("Copying files to the clipboard only works on Windows.")
    # Windows PowerShell 5.1 (powershell.exe) supports Set-Clipboard -LiteralPath
    r = run(["powershell.exe", "-NoProfile", "-NonInteractive", "-STA", "-Command",
             "Set-Clipboard -LiteralPath " + ps_quote(fp)], 20)
    if r.returncode != 0:
        raise ValueError("Couldn't copy: " + (r.stderr or "").strip()[:200])
    return {"ok": True}


def reveal(name):
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    if os.name == "nt":
        subprocess.Popen('explorer /select,"%s"' % fp)
    return {"ok": True}


def recycle_files(paths):
    """Use the Windows shell's IFileOperation on the calling request thread."""
    import ctypes as ct
    import uuid
    ptr = ct.c_void_p
    def guid(value):
        return ct.create_string_buffer(uuid.UUID(value).bytes_le)
    def check(hr):
        if hr < 0:
            raise OSError("Windows Recycle Bin error 0x%08X" % (hr & 0xffffffff))
    def call(obj, slot, *args):
        table = ct.cast(obj, ct.POINTER(ct.POINTER(ptr))).contents
        method = ct.WINFUNCTYPE(ct.c_long, ptr, *([ptr] * len(args)))(table[slot])
        return method(obj, *args)

    ole = ct.WinDLL("ole32")
    shell = ct.WinDLL("shell32")
    check(ole.CoInitializeEx(None, 2))  # COINIT_APARTMENTTHREADED
    operation = ptr()
    try:
        check(ole.CoCreateInstance(guid("3ad05575-8857-4850-9277-11b85bdb8e09"), None, 1,
                                   guid("947aab5f-0a5c-4c13-b4d6-4bf7836fc9f8"), ct.byref(operation)))
        # Request recycling and keep the shell warning if undo is unavailable.
        check(call(operation, 5, 0x80000 | 0x40 | 0x4000 | 0x400 | 0x04 | 0x10))
        iid = guid("43826d1e-e718-42ee-bc55-a1e261c37bfe")
        for path in paths:
            item = ptr()
            check(shell.SHCreateItemFromParsingName(ct.c_wchar_p(path), None, iid, ct.byref(item)))
            try:
                check(call(operation, 18, item, None))  # DeleteItem
            finally:
                call(item, 2)
        check(call(operation, 21))  # PerformOperations
    finally:
        if operation:
            call(operation, 2)
        ole.CoUninitialize()


@file_change
def delete_clips(names):
    """Move several clips to the Recycle Bin at once."""
    items = [(n, resolve_clip(n)) for n in (names or [])]
    items = [(n, fp) for n, fp in items if fp]
    if not items:
        raise ValueError("No clips to delete.")
    for name, _ in items:
        ensure_not_pending(name)
    if os.name == "nt":
        try:
            recycle_files(list(dict.fromkeys(fp for _, fp in items)))
        except OSError:
            pass  # Report remaining paths below.
    else:
        for _n, fp in items:
            try:
                os.remove(fp)
            except OSError:
                pass
    deleted = [n for n, fp in items if not os.path.exists(fp)]
    for n in deleted:
        forget_trim(n)
    failed = [n for n, fp in items if os.path.exists(fp)]
    if deleted:
        push_event("deleted", ", ".join(deleted)[:200])
    return {"ok": True, "deleted": len(deleted), "failed": failed}


@file_change
def delete_clip(name):
    ensure_not_pending(name)
    fp = resolve_clip(name)
    if not fp:
        raise ValueError("Clip not found.")
    last_err = ""
    original = file_version(fp)
    queue = getattr(threading.current_thread(), "clip_queue", None)
    for _ in range(6):  # the player may still hold the file for a moment
        if (queue and queue.closed) or file_version(fp) != original:
            raise ValueError("Deletion cancelled or the recording changed.")
        if os.name == "nt":
            try:
                recycle_files([fp])
            except OSError as e:
                last_err = str(e)
        else:
            try:
                os.remove(fp)
            except OSError as e:
                last_err = str(e)
        if not os.path.exists(fp):
            forget_trim(name)
            push_event("deleted", name)
            return {"ok": True}
        time.sleep(min(0.5, 0.05 * 2 ** _))
    raise ValueError("Couldn't delete (file in use?) " + last_err[:150])


# --------------------------------------------------------------------------
# Web server
# --------------------------------------------------------------------------

class QuietServer(ThreadingHTTPServer):
    """The player cancels downloads when you switch clips; that's normal, so don't report it."""
    daemon_threads = True
    allow_reuse_address = os.name != "nt"   # on Windows this would let an old copy share the port

    def handle_error(self, request, client_address):
        import sys
        exc = sys.exc_info()[1]
        if isinstance(exc, (ConnectionError, TimeoutError, OSError)):
            return
        log("Request error: %s" % exc)


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def setup(self):
        super().setup()
        with _conns_lock:
            _conns.add(self.connection)

    def handle(self):
        try:
            super().handle()
        except (ConnectionError, TimeoutError, OSError):
            pass

    def finish(self):
        try:
            super().finish()
        except (ConnectionError, TimeoutError, OSError):
            pass
        with _conns_lock:
            _conns.discard(self.connection)

    def _send(self, code, body=b"", ctype="application/json", headers=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        if not headers or "Cache-Control" not in headers:
            self.send_header("Cache-Control", "no-store")
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj).encode("utf-8"))

    def _image(self, path):
        if not path:
            return self._send(404, b"{}")
        with open(path, "rb") as f:
            data = f.read()
        headers = {"Cache-Control": "private, max-age=86400"} if "m=" in urllib.parse.urlsplit(self.path).query else None
        self._send(200, data, "image/jpeg", headers)

    def do_GET(self):
        u = urllib.parse.urlparse(self.path)
        path = urllib.parse.unquote(u.path)
        q = urllib.parse.parse_qs(u.query)
        try:
            if path in ("/", "/index.html"):
                self._send(200, PAGE.replace("__VERSION__", VERSION).encode("utf-8"), "text/html; charset=utf-8")
            elif path == "/api/clips":
                self._json(list_clips())
            elif path == "/api/progress":
                self._json(export_progress(q.get("job", [""])[0]))
            elif path == "/api/queue":
                self._json(_queue.snapshot())
            elif path == "/api/events":
                self._json(get_events(int(q.get("since", ["0"])[0])))
            elif path.startswith("/video/"):
                self._serve_video(path[len("/video/"):])
            elif path.startswith("/thumb/"):
                fp = resolve_clip(path[len("/thumb/"):])
                self._image(thumb_for(fp) if fp else None)
            elif path == "/watch":
                self._send(200, WATCH_PAGE.encode("utf-8"), "text/html; charset=utf-8")
            elif path.startswith("/wave/"):
                wp = wave_for(path[len("/wave/"):], int(q.get("k", ["0"])[0]))
                if not wp:
                    self._send(404, b"{}")
                else:
                    with open(wp, "rb") as f:
                        self._send(200, f.read(), "image/png", headers={"Cache-Control": "max-age=86400"})
            elif path.startswith("/audio/"):
                k = int(q.get("k", ["0"])[0])
                ap = audio_preview(path[len("/audio/"):], k)
                if not ap:
                    self._send(404, b"{}")
                else:
                    self._serve_file(ap, "audio/mp4")
            elif path.startswith("/tracks/"):
                fp = resolve_clip(path[len("/tracks/"):])
                self._json({"tracks": audio_tracks(fp) if fp else []})
            elif path.startswith("/packets/"):
                self._json(packets_json(path[len("/packets/"):]))
            elif path.startswith("/strip/"):
                fp = resolve_clip(path[len("/strip/"):])
                self._image(strip_for(fp) if fp else None)
            else:
                self._send(404, b"{}")
        except (ConnectionError, BrokenPipeError):
            pass
        except Exception as e:
            try:
                self._json({"error": str(e)}, 500)
            except Exception:
                pass

    do_HEAD = do_GET

    def do_POST(self):
        # Custom header blocks other websites from triggering these actions
        if self.headers.get("X-ClipLib") != "1":
            return self._json({"error": "forbidden"}, 403)
        try:
            n = int(self.headers.get("Content-Length") or 0)
            data = json.loads(self.rfile.read(n) or b"{}")
            routes = {
                "/api/trim": lambda: export_trim(data),
                "/api/organize": lambda: organize_clip(data),
                "/api/move-many": lambda: move_many(data),
                "/api/queue": lambda: _queue.submit(data),
                "/api/rename": lambda: rename_clip(data.get("name", ""), data.get("newName", "")),
                "/api/copy": lambda: copy_to_clipboard(data.get("name", "")),
                "/api/copy-trim": lambda: copy_trimmed(data),
                "/api/saveas": lambda: save_trim_as(data),
                "/api/save-auto": lambda: save_trim_auto(data),
                "/api/folder": lambda: create_folder(data.get("name", "")),
                "/api/reveal-export": reveal_last_export,
                "/api/trackname": lambda: set_track_name(data.get("k", 0), data.get("name", "")),
                "/api/setmix": lambda: set_mix(data.get("name", ""), data.get("mix")),
                "/api/settrim": lambda: set_trim(data.get("name", ""), data.get("start"), data.get("end")),
                "/api/reveal": lambda: reveal(data.get("name", "")),
                "/api/delete": lambda: delete_clip(data.get("name", "")),
                "/api/delete-many": lambda: delete_clips(data.get("names", [])),
                "/api/estimate": lambda: estimate_trim(data.get("name", ""), data.get("start", 0), data.get("end", 0)),
                "/api/watch": lambda: open_fullscreen(data.get("name", ""), data.get("t", 0)),
            }
            fn = routes.get(self.path)
            if not fn:
                return self._json({"error": "not found"}, 404)
            self._json(fn())
        except (ConnectionError, BrokenPipeError):
            pass
        except Exception as e:
            try:
                self._json({"error": str(e)}, 400)
            except Exception:
                pass

    def _serve_video(self, name):
        fp = resolve_clip(name)
        if not fp:
            return self._send(404, b"{}")
        ctype = "video/mp4"
        if fp.lower().endswith(".mkv"):
            ctype = "video/x-matroska"
        elif fp.lower().endswith(".webm"):
            ctype = "video/webm"
        elif fp.lower().endswith(".mov"):
            ctype = "video/quicktime"
        self._serve_file(fp, ctype)

    def _serve_file(self, fp, ctype):
        try:
            f = open(fp, "rb")
        except FileNotFoundError:
            return self._send(404, b"{}")
        with f:
            self._stream_open_file(f, ctype)

    def _stream_open_file(self, f, ctype):
        size = os.fstat(f.fileno()).st_size
        start, end, code = 0, size - 1, 200
        rng = self.headers.get("Range")
        if rng:
            m = re.fullmatch(r"bytes=(\d*)-(\d*)", rng.strip())
            if m and (m.group(1) or m.group(2)):
                s, e = m.groups()
                if s == "":
                    start = max(0, size - int(e))
                else:
                    start = int(s)
                    if e:
                        end = min(int(e), size - 1)
                code = 206
        if code == 206 and (start > end or start >= size):
            return self._send(416, b"", headers={"Content-Range": "bytes */%d" % size})
        length = end - start + 1
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if code == 206:
            self.send_header("Content-Range", "bytes %d-%d/%d" % (start, end, size))
        self.end_headers()
        if self.command == "HEAD":
            return
        f.seek(start)
        remaining = length
        while remaining > 0:
            chunk = f.read(min(1 << 20, remaining))
            if not chunk:
                break
            self.wfile.write(chunk)
            remaining -= len(chunk)


def start_server():
    global _server, _server_port
    stop_server()
    try:
        _server = QuietServer(("127.0.0.1", state["port"]), Handler)
    except OSError as e:
        log("Couldn't open port %d (%s). Pick another port in the script settings."
            % (state["port"], e))
        _server = None
        return
    _server.daemon_threads = True
    _server_port = state["port"]
    threading.Thread(target=_server.serve_forever, daemon=True).start()
    log("v%s running at http://127.0.0.1:%d  (folder: %s, ffmpeg: %s)"
        % (VERSION, state["port"], state["folder"], state["ffmpeg"] or "NOT FOUND"))


def stop_server():
    global _server, _server_port
    if _server:
        try:
            _server.shutdown()
            _server.server_close()
        except Exception:
            pass
    with _conns_lock:
        conns = list(_conns)
        _conns.clear()
    for c in conns:
        try:
            c.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            c.close()
        except OSError:
            pass
    _server = None
    _server_port = None


# --------------------------------------------------------------------------
# OBS hooks
# --------------------------------------------------------------------------

def on_frontend_event(event):
    if event == obs.OBS_FRONTEND_EVENT_REPLAY_BUFFER_SAVED:
        path = ""
        try:
            path = obs.obs_frontend_get_last_replay() or ""
        except Exception:
            pass
        if path and in_library(path) and path.lower().endswith(VIDEO_EXTS):
            push_event("saved", clip_name(path))
            play_sound()


def script_description():
    return ("<b>Clip Library v" + VERSION + "</b><br>A clip gallery and trimmer in its own OBS dock.<br><br>"
            "Add it via <b>Docks → Custom Browser Docks</b> with the URL "
            "<b>http://127.0.0.1:%d</b>." % state["port"])


def script_properties():
    props = obs.obs_properties_create()
    obs.obs_properties_add_path(props, "folder", "Library folder (blank = clips beside this script)",
                                obs.OBS_PATH_DIRECTORY, "", None)
    obs.obs_properties_add_int(props, "port", "Port", 1024, 65535, 1)
    obs.obs_properties_add_path(props, "ffmpeg", "ffmpeg.exe (blank = auto-detect)",
                                obs.OBS_PATH_FILE, "ffmpeg (ffmpeg.exe);;All files (*.*)", None)
    obs.obs_properties_add_bool(props, "sound", "Play a sound when a clip is saved")
    obs.obs_properties_add_path(props, "sound_file", "Custom sound (.wav, optional)",
                                obs.OBS_PATH_FILE, "WAV files (*.wav)", None)
    return props


def script_defaults(settings):
    obs.obs_data_set_default_int(settings, "port", DEFAULT_PORT)
    obs.obs_data_set_default_bool(settings, "sound", True)


def script_update(settings):
    state["folder_setting"] = obs.obs_data_get_string(settings, "folder") or ""
    with _file_lock:
        state["folder"] = state["folder_setting"] or default_library_folder()
    state["port"] = obs.obs_data_get_int(settings, "port") or DEFAULT_PORT
    state["ffmpeg_setting"] = obs.obs_data_get_string(settings, "ffmpeg") or ""
    state["ffmpeg"] = find_ffmpeg()
    state["ffprobe"] = find_ffprobe(state["ffmpeg"])
    state["sound"] = obs.obs_data_get_bool(settings, "sound")
    state["sound_file"] = obs.obs_data_get_string(settings, "sound_file") or ""
    if _server is None or _server_port != state["port"]:
        start_server()


_obs_track_names = {}           # audio stream index -> names of the OBS sources on that track


def refresh_track_names():
    """Runs on OBS's own timer (main thread). Track t holds every audio source with mixer bit t-1 set."""
    try:
        found = {}
        seen = set()
        srcs = []
        for ch in range(1, 7):                       # Desktop Audio, Mic/Aux and friends
            src = obs.obs_get_output_source(ch)
            if src:
                srcs.append((src, True))
        listed = obs.obs_enum_sources() or []
        for src in listed:
            if obs.obs_source_get_output_flags(src) & obs.OBS_SOURCE_AUDIO and obs.obs_source_active(src):
                srcs.append((src, False))
        for src, _owned in srcs:
            name = obs.obs_source_get_name(src) or ""
            if not name or name in seen:
                continue
            seen.add(name)
            mixers = obs.obs_source_get_audio_mixers(src)
            for t in range(2, 7):
                if mixers & (1 << (t - 1)):
                    found.setdefault(str(t - 1), []).append(name)
        for src, owned in srcs:
            if owned:
                obs.obs_source_release(src)
        obs.source_list_release(listed)
        new = {k: " + ".join(v) for k, v in found.items()}
        if new != _obs_track_names:
            log("Track names from OBS: " + (", ".join("track %d = %s" % (int(k) + 1, v) for k, v in sorted(new.items()))
                                            or "none found (no source is on tracks 2-6)"))
        _obs_track_names.clear()
        _obs_track_names.update(new)
    except Exception:
        pass


def script_load(settings):
    global _queue
    if _queue.closed:
        _queue = ExportQueue()
    load_meta()
    load_trims()
    load_mixes()
    obs.obs_frontend_add_event_callback(on_frontend_event)
    try:
        refresh_track_names()
        obs.timer_add(refresh_track_names, 5000)
    except Exception:
        pass


def script_unload():
    _queue.close()
    try:
        obs.timer_remove(refresh_track_names)
    except Exception:
        pass
    stop_server()


# --------------------------------------------------------------------------
# The dock page
# --------------------------------------------------------------------------

WATCH_PAGE = r"""<!doctype html>
<html><head><meta charset="utf-8"><title>Clip</title>
<style>
html,body{margin:0;height:100%;background:#000;overflow:hidden;font:14px "Segoe UI",system-ui,sans-serif;color:#fff}
video{width:100%;height:100%;object-fit:contain;display:block;outline:none}
video::-webkit-media-controls-fullscreen-button{display:none}
#bar{position:fixed;top:0;left:0;right:0;display:flex;align-items:center;gap:12px;padding:16px 18px;
 background:linear-gradient(rgba(0,0,0,.7),transparent);transition:opacity .3s;z-index:2}
#name{flex:1;font-size:15px;font-weight:600;text-shadow:0 1px 3px #000;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#exit{background:rgba(30,33,40,.9);border:1px solid #555;color:#fff;padding:8px 16px;border-radius:8px;cursor:pointer;font:inherit}
#exit:hover{border-color:#476be6}
body.idle #bar{opacity:0}body.idle{cursor:none}
#go{position:fixed;inset:0;display:none;align-items:center;justify-content:center;background:rgba(0,0,0,.55);
 cursor:pointer;font-size:18px;z-index:3}
</style></head><body>
<video id="v" controls controlslist="nofullscreen nodownload noremoteplayback" disablepictureinpicture></video>
<div id="bar"><div id="name"></div><button id="exit">Exit fullscreen  (Esc)</button></div>
<div id="go">Click to go fullscreen</div>
<script>
const p = new URLSearchParams(location.search), v = document.getElementById('v');
const name = p.get('c') || '', t = parseFloat(p.get('t') || '0');
document.title = name.replace(/\.[^.]+$/, ''); document.getElementById('name').textContent = document.title;
v.src = '/video/' + encodeURIComponent(name);
v.addEventListener('loadedmetadata', () => { if (t > 0 && t < v.duration) v.currentTime = t; v.play().catch(() => {}); });
let wentFs = false;
function quit() {
  if (document.fullscreenElement) document.exitFullscreen().catch(() => {});
  window.close();
  setTimeout(() => { document.body.innerHTML = '<p style="padding:30px;color:#aaa">You can close this window.</p>'; }, 400);
}
document.getElementById('exit').onclick = quit;
v.addEventListener('dblclick', quit);
document.addEventListener('keydown', e => {
  const k = e.key.toLowerCase();
  if (k === 'escape') { quit(); e.preventDefault(); return; }
  if (document.activeElement === v) return;  // the player's own controls handle keys
  if (k === ' ') { v.paused ? v.play() : v.pause(); e.preventDefault(); }
  else if (k === 'arrowleft') v.currentTime = Math.max(0, v.currentTime - 5);
  else if (k === 'arrowright') v.currentTime = Math.min(v.duration || 0, v.currentTime + 5);
});
document.addEventListener('fullscreenchange', () => { if (!document.fullscreenElement && wentFs) quit(); });
// if the window didn't open fullscreen by itself, one click gets it there
setTimeout(() => {
  if (innerHeight < screen.height - 40 && !document.fullscreenElement) {
    const g = document.getElementById('go'); g.style.display = 'flex';
    g.onclick = async () => { g.style.display = 'none';
      try { await document.documentElement.requestFullscreen(); wentFs = true; } catch (e) {} };
  }
}, 900);
let idle; function wake() { document.body.classList.remove('idle'); clearTimeout(idle);
  idle = setTimeout(() => document.body.classList.add('idle'), 2500); }
document.addEventListener('mousemove', wake); wake();
</script></body></html>
"""

PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Clip Library</title>
<style>
:root{color-scheme:dark;--bg:#131619;--panel:#1b2024;--panel2:#23292e;--panel3:#30383e;--line:#363d43;--text:#f0f3f5;--dim:#adb6bc;
 --accent:#78dccc;--accent2:#9de8dc;--accentbg:#253936;--ok:#82d8aa;--bad:#b74a50;--warn:#f0bc78;
 --ease-out:cubic-bezier(.23,1,.32,1)}
*{box-sizing:border-box}html,body{margin:0;height:100%}
body{background:var(--bg);color:var(--text);font:13px/1.4 "Segoe UI",system-ui,sans-serif;overflow:hidden}
button{font:inherit;color:var(--text);background:var(--panel2);border:1px solid var(--line);border-radius:7px;
 padding:7px 11px;cursor:pointer;white-space:nowrap;transition:background .12s,border-color .12s}
button:hover{border-color:var(--accent)}button:disabled{opacity:.45;cursor:default;border-color:var(--line)}
button.primary{background:var(--accent);border-color:var(--accent);color:#112724;font-weight:650}button.primary:hover:not(:disabled){background:var(--accent2)}
button.danger{color:#ffb4b6}button.danger.armed{background:var(--bad);color:#fff;border-color:var(--bad)}
button.icon{padding:5px 9px}
button small{display:block;font-size:11px;opacity:.75;font-weight:400}
button.wide{width:100%;text-align:left;padding:9px 12px;white-space:normal}
kbd{font:11px "Segoe UI",sans-serif;background:var(--panel3);border:1px solid var(--line);border-bottom-width:2px;
 border-radius:4px;padding:0 4px;margin-left:4px;color:var(--dim)}
input{font:inherit;color:var(--text);background:var(--panel2);border:1px solid var(--line);border-radius:7px;padding:6px 9px;outline:none}
input:focus{border-color:var(--accent)}
.view{position:absolute;inset:0;display:flex;flex-direction:column}
body.exporting .view{bottom:54px}
#jobs{position:fixed;z-index:20;inset:auto 0 0;background:var(--panel);border-top:1px solid var(--line);padding:8px 14px;height:54px}
#jobs summary{cursor:pointer;display:flex;align-items:center;gap:12px;line-height:20px}
#jobTitle{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:600}
#jobTime{font-variant-numeric:tabular-nums;color:var(--dim);font-size:12px;white-space:nowrap}
#jobMeter{width:100%;height:6px;accent-color:var(--accent)}
#jobList{position:absolute;bottom:100%;left:0;right:0;max-height:36vh;overflow:auto;background:var(--panel);border-top:1px solid var(--line)}
#jobList div{padding:9px 14px;border-bottom:1px solid var(--line);overflow-wrap:anywhere}
#jobList span{display:block;color:var(--dim);font-size:12px}
.card.pending{opacity:.6}
.view[hidden]{display:none}
.top{display:flex;align-items:center;gap:8px;padding:8px 12px;border-bottom:1px solid var(--line);background:var(--panel);flex-wrap:wrap}
.top h1{font-size:15px;margin:0;font-weight:600}.top .count{color:var(--dim)}.sp{flex:1}
.top .ttl{font-weight:600;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1}
#search{width:200px}
.ver{color:var(--dim);font-size:11px;opacity:.7}
.lrow{display:flex;justify-content:space-between;align-items:center}
button.link{background:none;border:0;padding:0;color:var(--dim);font-size:11px;letter-spacing:0;text-transform:none}
button.link:hover{color:var(--text)}button.link[hidden]{display:none}
.tl{display:flex;flex-direction:column;gap:6px;flex:none}
.tlrow{display:flex;gap:8px;align-items:stretch}
.tlsp{width:var(--lw,0px);flex:none}
.tlab{flex:none;display:flex;align-items:center;gap:6px;padding:0 8px;background:var(--panel);
 border:1px solid var(--line);border-radius:8px;min-width:0;cursor:default}
.tlab.vid{justify-content:space-between}
.tlab .tn{font-size:12px;flex:none;width:var(--nw,auto);max-width:140px;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;border-radius:4px;padding:1px 3px}
.tlab .tn.edit{cursor:text}.tlab .tn.edit:hover{background:var(--panel2)}
.tlab input.tname{flex:1;min-width:0;padding:1px 5px;font-size:12px}
.tlab input[type=range]{width:64px;flex:none;margin:0;padding:0;height:16px;background:transparent;-webkit-appearance:none;appearance:none;cursor:pointer;--f:.5}
.tlab input[type=range]:focus,.tlab input[type=range]:focus-visible{outline:none;box-shadow:none;border:0}
.tlab input[type=range]::-webkit-slider-runnable-track{height:4px;border-radius:2px;border:0;
 background:linear-gradient(to right,var(--tc,var(--accent)) 0,var(--tc,var(--accent)) calc(6px + (100% - 12px) * var(--f)),var(--panel3) calc(6px + (100% - 12px) * var(--f)),var(--panel3) 100%)}
.tlab input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;appearance:none;width:12px;height:12px;margin-top:-4px;border-radius:50%;
 background:#fff;border:2px solid var(--tc,var(--accent));box-shadow:0 1px 3px rgba(0,0,0,.4)}
.tlab .tv{font-size:11px;color:var(--dim);font-variant-numeric:tabular-nums;width:34px;text-align:right;flex:none}
.spk{flex:none;width:26px;height:24px;padding:0;display:flex;align-items:center;justify-content:center;border-radius:6px;
 background:transparent;border:1px solid transparent;color:var(--tc,var(--text))}
.spk:hover{border-color:var(--line);background:var(--panel2)}
.spk svg{width:16px;height:16px}
.muted .spk{color:var(--bad)}
.muted .tn,.muted .tv,.muted input[type=range]{opacity:.45}
.tlrow #track{flex:1 1 auto;min-width:0;width:auto}
#lanes{display:flex;flex-direction:column;gap:6px}
.lane{position:relative;width:100%;min-width:0;height:36px;border-radius:7px;background:var(--panel);border:1px solid var(--line);
 overflow:hidden;cursor:pointer}
.lane .wv{position:absolute;inset:3px 0;background:var(--tc);opacity:.18;transform-origin:center;transition:transform .08s,opacity .15s}
.lane .wv.ready{opacity:.95;mask-size:var(--span,100%) 100%;mask-position:var(--pan,0%) center;mask-repeat:no-repeat}
.lane.muted .wv{opacity:.22;filter:grayscale(1)}
.lane .lsh{position:absolute;top:0;bottom:0;background:rgba(10,11,14,.68);pointer-events:none}
.lane .lsh.l{left:0}.lane .lsh.r{right:0}
.lane .lph{position:absolute;top:0;bottom:0;width:2px;margin-left:-1px;background:#fff;pointer-events:none;box-shadow:0 0 4px rgba(0,0,0,.6)}
@media (max-width:760px){.tlab .tn{max-width:80px}.tlab input[type=range]{width:46px}.tlab .tv{display:none}}
.notice{margin:10px 12px 0;padding:9px 12px;border-radius:7px;background:#3a2f1a;color:#f3d39b;font-size:12px}
.notice[hidden]{display:none}
.scroll,.ed,.side,.main{scrollbar-width:thin;scrollbar-color:var(--accent) transparent}.scroll{flex:1;overflow:auto}
.scroll::-webkit-scrollbar,.ed::-webkit-scrollbar,.side::-webkit-scrollbar,.main::-webkit-scrollbar{width:7px;height:7px}
.scroll::-webkit-scrollbar-track,.ed::-webkit-scrollbar-track,.side::-webkit-scrollbar-track,.main::-webkit-scrollbar-track{background:transparent}
.scroll::-webkit-scrollbar-thumb,.ed::-webkit-scrollbar-thumb,.side::-webkit-scrollbar-thumb,.main::-webkit-scrollbar-thumb{background:var(--accent);border-radius:999px;border:2px solid transparent;background-clip:padding-box}
.scroll::-webkit-scrollbar-thumb:hover,.ed::-webkit-scrollbar-thumb:hover,.side::-webkit-scrollbar-thumb:hover,.main::-webkit-scrollbar-thumb:hover{background:var(--accent2);background-clip:padding-box}
#grid{padding:4px 14px 20px}
.day{font-size:12px;text-transform:uppercase;letter-spacing:.07em;color:var(--dim);margin:16px 2px 8px;font-weight:600}
.day span{font-weight:400;text-transform:none;letter-spacing:0;margin-left:6px}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:12px}
@media (max-width:620px){.cards{grid-template-columns:repeat(auto-fill,minmax(160px,1fr));gap:10px}#search{width:100%;order:9}}
.card{background:var(--panel);border:1px solid var(--line);border-radius:9px;overflow:hidden;cursor:pointer;
 transition:border-color .15s,transform .15s}
.card:hover{border-color:#68837f}
.sel{position:absolute;top:7px;left:7px;width:22px;height:22px;border-radius:6px;border:2px solid rgba(255,255,255,.9);
 background:rgba(0,0,0,.45);z-index:2;opacity:0;transition:opacity .12s,background .12s;cursor:pointer;
 display:flex;align-items:center;justify-content:center}
.sel:hover{background:rgba(71,107,230,.55)}
.card:hover .sel,.selecting .sel{opacity:1}
.card.picked .sel{background:var(--accent);border-color:var(--accent)}
.card.picked .sel::after{content:"";width:5px;height:10px;border:solid #fff;border-width:0 2px 2px 0;transform:translateY(-1px) rotate(45deg)}
.card.picked{border-color:var(--accent);box-shadow:0 0 0 1px var(--accent)}
.selecting .thumb::after{display:none}
#selBar{display:flex;align-items:center;gap:8px}#selBar[hidden]{display:none}
#selCount{color:var(--text);font-weight:600}
.card.new{border-color:var(--accent)}
.thumb{position:relative;aspect-ratio:16/9;background:#000 center/36% no-repeat}
.thumb img{width:100%;height:100%;object-fit:cover;display:block}
.noimg{background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='%23555'%3E%3Cpath d='M8 5v14l11-7z'/%3E%3C/svg%3E")}
.noimg img{display:none}
.thumb::after{content:"";position:absolute;inset:0;background:rgba(0,0,0,.35) url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='white'%3E%3Cpath d='M8 5v14l11-7z'/%3E%3C/svg%3E") center/42px no-repeat;opacity:0;transition:opacity .15s}
.card:hover .thumb::after{opacity:1}
.badge{position:absolute;bottom:6px;background:rgba(0,0,0,.78);padding:1px 7px;border-radius:5px;font-size:11px;z-index:1}
.badge.size{right:6px}.badge.dur{left:6px}.badge.over{background:var(--bad)}
.meta{padding:8px 10px}.name{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:500}
.sub{color:var(--dim);font-size:11px;margin-top:2px}
.menu{position:fixed;z-index:60;background:var(--panel3);border:1px solid var(--line);border-radius:8px;padding:4px;
 min-width:180px;box-shadow:0 10px 30px rgba(0,0,0,.55)}
.menu button{display:block;width:100%;text-align:left;border:0;background:transparent;padding:7px 10px;border-radius:5px}
.menu button:hover{background:var(--accentbg)}.menu button.danger:hover,.menu button.danger.armed{background:rgba(229,72,77,.25);color:#fff}
.menu hr{border:0;border-top:1px solid var(--line);margin:4px 2px}
input.rename{width:100%;padding:2px 6px;font:inherit;font-weight:500}
.empty{text-align:center;color:var(--dim);padding:60px 10px}

/* ---- editor ---- */
.ed{flex:1;min-height:0;display:grid;grid-template-columns:minmax(0,1fr);overflow:auto}
.list{display:none}
.main{display:flex;flex-direction:column;gap:10px;padding:12px;min-width:0;overflow-x:hidden}
.stage{background:#000;border-radius:9px;overflow:hidden;display:flex;align-items:center;justify-content:center;aspect-ratio:16/9;position:relative}
.clip-nav{position:absolute;z-index:3;top:50%;transform:translateY(-50%);width:42px;height:58px;padding:0;border:0;border-radius:9px;background:rgba(0,0,0,.42);color:#fff;font-size:34px;line-height:1;opacity:.6;transition:opacity 140ms ease,background 140ms ease;cursor:pointer}
.clip-nav.prev{left:10px}.clip-nav.next{right:10px}.stage:hover .clip-nav,.stage:focus-within .clip-nav{opacity:1}.clip-nav:hover{background:rgba(0,0,0,.7)}.clip-nav:disabled{opacity:0!important;pointer-events:none}
video{width:100%;height:100%;object-fit:contain;display:block;cursor:pointer}
video::-webkit-media-controls-fullscreen-button{display:none}
.stage:fullscreen{border-radius:0;background:#000}
.stage.theater{position:fixed;inset:0;z-index:30;border-radius:0;aspect-ratio:auto}
.side{padding:0 12px 14px;display:flex;flex-direction:column;gap:18px;min-width:0}
#grip{height:10px;margin:-6px 0 -4px;cursor:row-resize;display:flex;align-items:center;justify-content:center;flex:none;touch-action:none}
#grip span{width:46px;height:4px;border-radius:2px;background:var(--line);transition:background .12s}
#grip:hover span,#grip.drag span{background:var(--accent)}
.stage.sized{flex:none!important;aspect-ratio:auto!important;height:var(--sh)}
@media (min-width:880px){
 .ed{grid-template-columns:minmax(0,1fr) 300px;grid-template-rows:minmax(0,1fr);overflow:hidden}
 .main{min-height:0;overflow-y:auto;overflow-x:hidden;scrollbar-width:thin;scrollbar-color:var(--accent) transparent}
 .stage{flex:1;min-height:0;aspect-ratio:auto}
 .side{padding:12px 12px 12px 0;overflow:auto}
}
@media (min-width:1250px){.ed{grid-template-columns:minmax(0,1fr) 340px}}

#track{position:relative;height:60px;flex:none;background:var(--panel);border:1px solid var(--line);border-radius:8px;
 cursor:pointer;touch-action:none;user-select:none;overflow:visible}
.stripClip{position:absolute;inset:0;overflow:hidden;border-radius:7px;pointer-events:none}
#zoomTools{display:flex;align-items:center;gap:8px}
#zoomTools[hidden]{display:none}
#zoomPan{min-width:0;flex:1;accent-color:var(--accent)}
#zoomReset{font-variant-numeric:tabular-nums;padding:3px 8px;min-height:26px}
#strip{position:absolute;inset:0;width:100%;height:100%;object-fit:fill;transform-origin:left center;transform:translateX(var(--origin,0%)) scaleX(var(--zoom,1));opacity:.9;pointer-events:none}
#strip[hidden]{display:none}
.shade{position:absolute;top:0;bottom:0;background:rgba(10,11,14,.72);pointer-events:none}
#shL{left:0;border-radius:7px 0 0 7px}#shR{right:0;border-radius:0 7px 7px 0}
#selbox{position:absolute;top:-1px;bottom:-1px;border-top:3px solid var(--accent);border-bottom:3px solid var(--accent);pointer-events:none}
.handle{position:absolute;top:-4px;bottom:-4px;width:14px;margin-left:-7px;background:var(--accent);border-radius:5px;
 cursor:ew-resize;z-index:2;box-shadow:0 0 0 1px rgba(0,0,0,.3)}
.handle::after{content:"";position:absolute;left:6px;top:32%;bottom:32%;width:2px;background:rgba(255,255,255,.8);border-radius:1px}
#ph{position:absolute;top:-6px;bottom:-6px;width:2px;margin-left:-1px;background:#fff;pointer-events:none;z-index:3;box-shadow:0 0 4px rgba(0,0,0,.6)}
#hov{position:absolute;top:-26px;transform:translateX(-50%);background:var(--panel3);border:1px solid var(--line);
 padding:1px 6px;border-radius:5px;font-size:11px;pointer-events:none;display:none;z-index:4;font-variant-numeric:tabular-nums}
.transport{display:flex;flex-wrap:nowrap;gap:6px;align-items:center}
.transport .time{flex:none;white-space:nowrap}
.tright{display:flex;align-items:center;gap:6px;flex:none}
#play{width:42px;height:36px;padding:0;font-size:14px}
.time{font-variant-numeric:tabular-nums;color:var(--dim);margin:0 6px}.time b{color:var(--text);font-weight:600}
label.chk{display:flex;align-items:center;gap:5px;color:var(--dim);cursor:pointer;margin-left:4px}
.box{background:var(--panel);border:1px solid var(--line);border-radius:9px;padding:12px;display:flex;flex-direction:column;gap:9px}
.label{font-size:11px;text-transform:uppercase;letter-spacing:.07em;color:var(--dim);font-weight:600}
#nameInput{width:100%}
.meta2{color:var(--dim);font-size:12px;display:flex;flex-wrap:wrap;gap:4px 12px}
.stats{display:grid;grid-template-columns:1fr 1fr;gap:6px}
.stat{background:var(--panel2);border-radius:7px;padding:6px 9px}
.stat div:first-child{font-size:11px;color:var(--dim)}.stat div+div{font-weight:600;font-variant-numeric:tabular-nums}
.stat.over div+div{color:var(--bad)}
.bar{height:6px;background:var(--panel3);border-radius:4px;overflow:hidden}
#barFill{height:100%;background:var(--ok);width:0;transition:width .15s,background .15s}
#barFill.over{background:var(--bad)}
.hint{color:var(--dim);font-size:11px}
.folderbar{background:var(--panel2);border:1px solid var(--line);border-radius:10px;padding:8px 10px;margin:0 0 8px}
.foldertop{display:flex;align-items:center;gap:8px;min-width:0}
.foldertitle{font-size:12px;font-weight:650;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.foldercount{margin-left:auto;color:var(--dim);font-size:11px;white-space:nowrap}
.folderadd{white-space:nowrap;padding:4px 7px;color:var(--dim)}.folderadd:hover{color:var(--text);border-color:var(--accent)}
.breadcrumbs{display:flex;gap:4px;align-items:center;min-width:0;overflow:auto}
.crumb{background:transparent;border:0;color:var(--dim);padding:3px 4px;white-space:nowrap;cursor:pointer}
.crumb:hover,.crumb.current{color:var(--text)}
.crumb.current{font-weight:650}
.foldergrid{display:flex;gap:6px;overflow-x:auto;overflow-y:hidden;padding:7px 2px 6px;scroll-snap-type:x proximity;scrollbar-width:thin;scrollbar-color:var(--accent) transparent}
.foldergrid::-webkit-scrollbar{height:5px}.foldergrid::-webkit-scrollbar-track{background:transparent}.foldergrid::-webkit-scrollbar-thumb{background:var(--accent);border-radius:999px}
.foldercard{flex:0 0 auto;min-width:112px;scroll-snap-align:start;text-align:left;border:1px solid var(--line);background:var(--panel);padding:7px 9px;border-radius:8px;color:var(--text);cursor:pointer;transition:transform 140ms var(--ease-out),border-color 140ms ease,background 140ms ease}
.foldercard:hover{border-color:var(--accent);background:var(--panel3)}
.foldercard:active{transform:scale(.97)}
.foldercard .foldername{display:block;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.foldercard .foldermeta{display:block;color:var(--dim);font-size:11px;margin-top:2px}
.folderback{flex:0 0 auto}
.row{display:flex;gap:6px;flex-wrap:wrap}.row button{flex:1}
.keys{color:var(--dim);font-size:11px;line-height:1.8;padding:0 2px}
#toasts{position:fixed;top:10px;left:50%;transform:translateX(-50%);display:flex;flex-direction:column;gap:6px;
 z-index:50;width:min(440px,calc(100% - 16px))}
.toast{background:var(--panel3);border:1px solid var(--line);border-left:4px solid var(--accent);border-radius:9px;
 padding:9px 11px;box-shadow:0 8px 24px rgba(0,0,0,.5);display:flex;gap:8px;align-items:center;animation:in .2s ease-out}
.toast.ok{border-left-color:var(--ok)}.toast.bad{border-left-color:var(--bad)}
.toast .t{font-weight:600}.toast .s{color:var(--dim);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.toast .txt{flex:1;min-width:0}
@keyframes in{from{opacity:0;transform:translateY(-6px)}to{opacity:1;transform:none}}
.busy{position:fixed;inset:0;background:rgba(0,0,0,.55);display:flex;align-items:center;justify-content:center;
 z-index:40;flex-direction:column;gap:12px}
.busy[hidden]{display:none}
#exportMeter{width:min(280px,80vw);height:9px;accent-color:#69b5ff}
#remaining{font-variant-numeric:tabular-nums;font-size:13px}
#exportMeter[hidden],#remaining[hidden]{display:none}
.spin{width:30px;height:30px;border:3px solid #fff3;border-top-color:#fff;border-radius:50%;animation:sp 1s linear infinite}
@keyframes sp{to{transform:rotate(360deg)}}
.top{min-height:52px;padding:8px 14px;gap:8px;background:var(--bg)}
.top h1{font-size:19px;letter-spacing:-.04em}.count,.queue-pos{font-variant-numeric:tabular-nums}
.mark{width:24px;height:20px;flex:none;color:var(--accent);border:2px solid currentColor;border-radius:4px;position:relative}
.mark::after{content:"";position:absolute;inset:4px 5px 4px 7px;background:currentColor;clip-path:polygon(0 0,100% 50%,0 100%)}
#search{min-width:0;width:min(32vw,260px)}#refresh{padding:5px 9px;font-size:17px}
.folderbar{margin:0;padding:10px 14px 6px;border:0;border-bottom:1px solid var(--line);border-radius:0;background:var(--panel)}
.foldertop{flex-wrap:wrap;gap:6px}.breadcrumbs{flex:1 1 90px}.crumb{font-size:13px}
.crumb+.crumb::before{content:"/";color:var(--dim);margin-right:8px}
.foldergrid{padding:9px 0 5px;gap:8px}.foldercard{max-width:210px;min-width:120px;padding:7px 10px 7px 34px;position:relative}
.foldercard::before{content:"";position:absolute;top:14px;left:11px;width:13px;height:10px;box-shadow:inset 0 0 0 1.5px currentColor;border-radius:2px;color:var(--dim)}
.foldercard::after{content:"";position:absolute;top:12px;left:11px;width:7px;height:3px;background:var(--dim);border-radius:2px 2px 0 0}
.foldercard.archive::before{color:var(--accent)}.foldercard.archive::after{background:var(--accent)}
.foldergrid{gap:6px;padding:6px 0 3px}
.foldercard{display:flex;align-items:center;gap:10px;min-width:0;max-width:min(230px,75vw);padding:8px 10px 8px 33px}
.foldercard .foldermeta{margin:0;font-size:12px;font-variant-numeric:tabular-nums}
.foldercard::before{top:calc(50% - 4px)}.foldercard::after{top:calc(50% - 6px)}
.folderadd[aria-pressed=true],.foldertop .drop-target,.foldergrid .drop-target{background:var(--panel3);color:var(--text);border-color:var(--accent)}
.drop-target{box-shadow:inset 0 0 0 1px var(--accent)}
#selBar{flex-wrap:wrap;gap:6px}#moveFolder,#moveForm{min-width:0;width:100%}#moveForm{grid-template-columns:minmax(0,1fr)}
.card:focus-within .sel{opacity:1}
@media(hover:none){.card .sel{opacity:1}}
.day{margin:18px 0 7px;letter-spacing:0;text-transform:none;font-size:14px;color:var(--text)}.day span{color:var(--dim);font-size:12px}
.sub{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.card:focus-within .sel,.sel:focus-visible{opacity:1}
.top .ttl{font-size:15px}.queue-pos{color:var(--dim);font-size:12px}.side{gap:10px}
.ed{align-content:start}.transport{flex-wrap:wrap}.main{overflow:visible}.stage{flex-shrink:0}
.box{gap:9px}.label{font-size:13px;letter-spacing:0;text-transform:none;color:var(--text)}.field{font-size:12px;color:var(--dim)}
.actions{display:grid;grid-template-columns:1fr 1fr;gap:2px;background:var(--bg);border-radius:7px;padding:3px}
.actions button{background:transparent;border-color:transparent;color:var(--dim);padding:5px 6px}
.actions button[aria-pressed=true]{background:var(--panel3);color:var(--text)}
.destination{display:flex;gap:6px}.destination select{flex:1;min-width:0}
select{font:inherit;background:var(--panel2);color:var(--text);border:1px solid var(--line);border-radius:7px;padding:7px}
input[type=checkbox]{accent-color:var(--accent)}.retention{display:flex;align-items:center;gap:6px;cursor:pointer}
.hint{font-size:12px}.hint.warn,.form-error{color:var(--warn)}
.actions button:active:not(:disabled),button.primary:active:not(:disabled){transform:scale(.98)}
:is(button,input,select,.card,.handle):focus-visible,.tlab input[type=range]:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.handle:focus-visible{outline-color:white}.sel{padding:0}.box [hidden],#folderError[hidden]{display:none}
#time{font-variant-numeric:tabular-nums}.editor-nav{display:flex;gap:4px;align-items:center}
.editor-nav button{font-size:18px;line-height:20px;padding:3px 8px}
dialog{width:min(360px,calc(100% - 24px));color:var(--text);background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:18px}
dialog::backdrop{background:#0009}dialog form{display:grid;gap:12px}dialog h2{font-size:17px;margin:0}dialog input{width:100%}
.empty strong,.empty span{display:block}.empty strong{color:var(--text);font-size:15px;margin-bottom:4px}
.toast.warn{border-left-color:var(--warn)}.toast.warn .s,.toast.bad .s{white-space:normal;overflow-wrap:anywhere}
@media(min-width:880px){.main{overflow:auto}.ed{align-content:stretch}.side{border-left:1px solid var(--line);padding-left:12px}}
@media(max-width:620px){#search{width:100%;order:4}.top{padding:8px 10px}.folderbar{padding:7px 10px}.cards{grid-template-columns:repeat(auto-fill,minmax(min(150px,100%),1fr))}.folderadd{font-size:12px}.main{padding:10px}.side{padding:0 10px 12px}}
@media(max-width:450px){.tlab{padding:0 4px;gap:3px}.tlab .tn{max-width:54px}.tlab input[type=range]{width:38px}.tright{gap:3px}.queue-pos{display:none}}
@media(prefers-reduced-motion:reduce){*,*::before,*::after{animation-duration:.01ms!important;transition-duration:.01ms!important}}
</style></head><body>

<div id="toasts" aria-live="polite"></div>
<div id="jobs" hidden>
  <details id="jobDetails">
    <summary title="View export queue"><span id="jobTitle"></span><span id="jobTime"></span></summary>
    <div id="jobList"></div>
  </details>
  <progress id="jobMeter" max="100" aria-label="Current export"></progress>
</div>
<div class="busy" id="busy" role="status" hidden>
  <div class="spin"></div><div id="busyText">Working…</div>
  <progress id="exportMeter" max="100" aria-label="Export progress" hidden></progress>
  <div id="remaining" hidden></div>
</div>
<dialog id="folderDialog" aria-labelledby="folderHeading"><form id="folderForm">
  <h2 id="folderHeading">New game folder</h2><label for="folderName">Folder name</label>
  <input id="folderName" required autocomplete="off" maxlength="160" spellcheck="false">
  <div class="form-error" id="folderError" role="alert" hidden></div>
  <div class="row"><button id="folderCancel" type="button">Cancel</button><button id="folderSubmit" class="primary">Create folder</button></div>
</form></dialog>

<dialog id="moveDialog" aria-labelledby="moveHeading"><form id="moveForm">
  <h2 id="moveHeading">Move clips</h2>
  <label for="moveFolder">Destination folder</label><select id="moveFolder"></select>
  <div class="row"><button id="moveCancel" type="button">Cancel</button><button id="moveSubmit" class="primary">Move</button></div>
</form></dialog>
<section class="view" id="library">
  <div class="top">
    <span class="mark" aria-hidden="true"></span><h1>Clip library</h1><span class="count" id="count"></span><span class="sp"></span>
    <input id="search" type="search" aria-label="Search clips" placeholder="Search clips or folders…" spellcheck="false">
    <span id="selBar" hidden><span id="selCount"></span><button id="selClear">Clear</button>
      <button id="selMove">Move…</button><button class="danger" id="selDel">Delete</button></span>
    <button id="refresh" aria-label="Refresh library" title="Refresh library">↻</button>
  </div>
  <div class="folders" id="folders"></div>
  <div class="notice" id="ffNotice" hidden>ffmpeg wasn't found, so thumbnails and trimming are off.
    Install it with <b>winget install Gyan.FFmpeg</b>, then reload the script in Tools → Scripts.</div>
  <div class="scroll"><div id="grid"></div></div>
</section>

<section class="view" id="editor" hidden>
  <div class="top">
    <button class="icon" id="back" title="Back to library (Esc)">← Library</button><span class="ttl" id="editorTitle"></span>
    <span id="queuePos" class="queue-pos"></span>
  </div>
  <div class="ed">
    <div class="main">
      <div class="stage" id="stage"><video id="video" playsinline preload="metadata" controlslist="nofullscreen nodownload" disablepictureinpicture></video>
        <button class="clip-nav prev" id="prevClip" title="Previous clip" aria-label="Previous clip">‹</button>
        <button class="clip-nav next" id="nextClip" title="Next clip" aria-label="Next clip">›</button>
      </div>
      <div id="grip" title="Drag to resize the video. Double-click to fit."><span></span></div>
      <div class="tl">
        <div class="tlrow"><div class="tlsp"></div>
          <div id="track" title="Scroll to zoom around the pointer"><div class="stripClip"><img id="strip" alt="" hidden></div><div class="shade" id="shL"></div><div class="shade" id="shR"></div>
          <div id="selbox"></div><div class="handle" id="hA" title="Drag to set start"></div><div class="handle" id="hB" title="Drag to set end"></div>
          <div id="ph"></div><div id="hov"></div></div></div>
        <div id="lanes"></div>
        <div id="zoomTools" hidden><input id="zoomPan" type="range" min="0" max="10000" value="0" aria-label="Pan timeline">
          <button id="zoomReset" title="Reset timeline zoom">Fit</button></div>
      </div>
      <div class="transport">
        <button class="primary" id="play" title="Play / pause (Space)">▶</button>
        <span class="time" id="time"></span>
        <span class="sp"></span>
        <span class="tright"><label class="chk"><input type="checkbox" id="loop" checked> Loop</label>
        <button id="fs">Fullscreen</button></span>
      </div>
    </div>
    <aside class="side">
      <div class="box">
        <label class="label" for="nameInput">File name</label>
        <input id="nameInput" spellcheck="false" title="Rename clip, Enter to save">
        <div class="meta2" id="meta2"></div>
      </div>
      <div class="box">
        <div class="label">Organize clip</div>
        <label class="field" for="destFolder">Destination</label>
        <div class="destination"><select id="destFolder"></select><button id="newDest" title="Create game folder" aria-label="Create game folder">＋</button></div>
        <label class="retention" id="keepRow"><input type="checkbox" id="keepOriginal" checked> Keep full recording in Originals</label>
        <div class="hint" id="organizeHint" aria-live="polite"></div>
        <button class="primary" id="organize">Save</button>
      </div>
      <div class="box">
        <div class="label">Selection</div>
        <div class="stats" id="stats"></div>
        <div class="row"><button id="setIn" title="Trim start at playhead (I)">Set in</button><button id="setOut" title="Trim end at playhead (O)">Set out</button><button id="resetTrim">Full length</button></div>
      </div>
      <div class="box">
        <div class="label">Share</div>
        <div class="bar"><div id="barFill"></div></div>
        <div class="hint" id="barHint"></div>
        <button class="wide" id="copy">Copy for Discord<small id="copyHint">Then press Ctrl+V in Discord</small></button>
      </div>
      <div class="box">
        <div class="row"><button id="reveal">Show in folder</button><button class="danger" id="del">Delete</button></div>
      </div>
    </aside>
  </div>
</section>

<script>
const $ = s => document.querySelector(s);
const video = $('#video'), track = $('#track');
let info = {clips: [], limitMB: 20, ffmpeg: true, windows: true};
let lastSig = '', lastEvent = null, current = null, dur = 0, sel = {a: 0, b: 0}, newNames = new Set(), restore = null;
let query = '', renaming = false, browse = '', allMode = true, navList = [];
let listRequest = 0, listApplied = 0, editorEpoch = 0, folderSig = null, destination = '';
const parentFolder = name => name.includes('/') ? name.slice(0, name.lastIndexOf('/')) : '';
const folderLabel = name => name || 'Library root';
const clipCount = n => n + (n === 1 ? ' clip' : ' clips');
const LIMIT = () => info.limitMB * 1e6;
const PAGE_VERSION = '__VERSION__';
let updateOffered = false;
function checkVersion() {
  if (!info.version || info.version === PAGE_VERSION) return;
  if (!current) { location.reload(); return; }          // in the library: just refresh to the new version
  if (updateOffered) return; updateOffered = true;       // mid-edit: let them finish first
  toast('Clip Library updated to v' + info.version, 'Reload to use the new version.', '', {label: 'Reload', fn: () => location.reload()}, 600000);
}

async function api(path, body) {
  const opt = body ? {method: 'POST', headers: {'Content-Type': 'application/json', 'X-ClipLib': '1'},
                      body: JSON.stringify(body)} : {cache: 'no-store'};
  const r = await fetch(path, opt);
  let j = {}; try { j = await r.json(); } catch (e) {}
  if (!r.ok || j.error) throw new Error(j.error || ('HTTP ' + r.status));
  return j;
}
const enc = encodeURIComponent;
const stem = n => n.replace(/\.[^.]+$/, '');
const baseName = n => stem(n.split('/').pop());
const isOriginal = n => n.split('/')[0].toLowerCase() === 'originals';
const mb = b => b >= 1e9 ? (b / 1e9).toFixed(2) + ' GB' : (b / 1e6).toFixed(1) + ' MB';
function tfmt(s, dec = 1) { if (!isFinite(s) || s < 0) s = 0; const m = Math.floor(s / 60), x = s - m * 60;
  return m + ':' + (x < 10 ? '0' : '') + x.toFixed(dec); }
const dfmt = s => s ? tfmt(s, 0) : '';
const clockFormat = new Intl.DateTimeFormat(undefined, {hour:'numeric',minute:'2-digit'});
const dayFormat = new Intl.DateTimeFormat(undefined, {weekday:'long',month:'short',day:'numeric'});
function clock(t) { return clockFormat.format(t * 1000); }
function dayLabel(t) {
  const d = new Date(t * 1000), n = new Date();
  const diff = Math.round((new Date(n.getFullYear(), n.getMonth(), n.getDate()) - new Date(d.getFullYear(), d.getMonth(), d.getDate())) / 864e5);
  if (diff === 0) return 'Today'; if (diff === 1) return 'Yesterday';
  return dayFormat.format(d);
}
function el(tag, cls, text) { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; }

function toast(title, sub, kind, action, ms) {
  const t = el('div', 'toast ' + (kind || '')), txt = el('div', 'txt');
  txt.append(el('div', 't', title)); if (sub) txt.append(el('div', 's', sub)); t.append(txt);
  if (action) { const b = el('button', '', action.label); b.onclick = () => { t.remove(); action.fn(); }; t.append(b); }
  $('#toasts').prepend(t); setTimeout(() => t.remove(), ms || 4500);
}
function isBusy() { return !$('#busy').hidden; }
let activeExport = null;
function busy(text) {
  activeExport = null;
  $('#exportMeter').hidden = $('#remaining').hidden = true;
  $('#busy .spin').hidden = false;
  $('#busyText').textContent = text || ''; $('#busy').hidden = !text;
  for (const id of ['#library', '#editor']) $(id).inert = !!text;
}

function monitorExport() {
  const job = crypto.getRandomValues(new Uint32Array(4)).join('-');
  activeExport = job;
  async function pollExport() {
    if (activeExport !== job) return;
    try {
      const state = await api('/api/progress?job=' + job);
      if (activeExport !== job) return;
      if (state.label) {
        $('#busy .spin').hidden = true;
        $('#busyText').textContent = state.label;
        $('#exportMeter').hidden = $('#remaining').hidden = false;
        $('#exportMeter').value = state.percent;
        const timeLeft = state.eta == null ? 'Estimating time…' :
          state.eta === 0 ? 'Finishing…' : 'About ' + tfmt(state.eta, 0) + ' left';
        $('#remaining').textContent = state.percent + '%  ·  ' + timeLeft;
      } else if (!$('#exportMeter').hidden) {
        $('#remaining').textContent = 'Finishing…';
      }
    } catch (e) { /* The save request reports export errors. */ }
    if (activeExport === job) setTimeout(pollExport, 450);
  }
  setTimeout(pollExport, 200);
  return job;
}

function thumbEl(c, cls) {
  const th = el('div', cls + (info.ffmpeg ? '' : ' noimg'));
  if (info.ffmpeg) {
    const img = el('img'); img.loading = 'lazy'; img.alt = ''; img.decoding = 'async'; img.fetchPriority = 'low';
    let tries = 0; const src = '/thumb/' + enc(c.name) + '?m=' + c.mtime;
    img.onerror = () => { if (tries++ < 2) setTimeout(() => { if (img.isConnected) img.src = src + '&r=' + tries; }, 1500); else th.classList.add('noimg'); };
    img.src = src; th.append(img);
  }
  return th;
}

// ---------------- Library ----------------
function scopePrefix() { return browse ? browse + '/' : ''; }
function directClips() {
  const prefix = scopePrefix();
  return info.clips.filter(c => {
    if (!c.name.startsWith(prefix)) return false;
    const rest = c.name.slice(prefix.length);
    return rest && !rest.includes('/');
  });
}
function childFolders() {
  const prefix = scopePrefix(), out = new Set();
  for (const folder of (info.folders || [])) {
    if (!folder.startsWith(prefix)) continue;
    const rest = folder.slice(prefix.length), slash = rest.indexOf('/');
    if (slash < 0) out.add(rest);
    else if (slash > 0) out.add(rest.slice(0, slash));
  }
  return [...out].sort((a, b) => {
    const ao = a.toLowerCase() === 'originals', bo = b.toLowerCase() === 'originals';
    if (ao !== bo) return ao ? -1 : 1;
    return a.localeCompare(b);
  });
}
function renderFolders() {
  const bar = $('#folders'), scroll = bar.querySelector('.foldergrid')?.scrollLeft || 0;
  bar.className = 'folderbar'; bar.innerHTML = '';
  const parts = browse ? browse.split('/') : [];
  const top = el('div', 'foldertop');
  const trail = el('div', 'breadcrumbs');
  const add = (label, value, current) => {
    const b = el('button', 'crumb' + (current ? ' current' : ''), label);
    b.onclick = () => openFolder(value, !value);
    if (value && !isOriginal(value)) allowDrop(b, value);
    trail.append(b);
  };
  add('All clips', '', allMode);
  let path = '';
  for (const part of parts) {
    path = path ? path + '/' + part : part;
    add(part, path, path === browse);
  }
  const addFolder = el('button', 'folderadd', '+ Folder');
  addFolder.title = 'Create game folder'; addFolder.onclick = () => showFolderForm(false);
  const root = el('button', 'folderadd'); root.id = 'unassigned';
  root.title = 'Recordings in the library root · Drop clips here to unassign';
  root.setAttribute('aria-pressed',String(!allMode && !browse));
  root.onclick = () => openFolder(''); allowDrop(root, '');
  top.append(trail, root, addFolder); bar.append(top);
  const grid = el('div', 'foldergrid');
  const counts = new Map(), prefix = scopePrefix();
  let unassigned = 0;
  for (const clip of info.clips) {
    if (!clip.name.includes('/')) { unassigned++; continue; }
    if (!clip.name.startsWith(prefix)) continue;
    const tail = clip.name.slice(prefix.length), split = tail.indexOf('/');
    if (split < 0) continue;
    const child = tail.slice(0, split);
    counts.set(child, (counts.get(child) || 0) + 1);
  }
  root.textContent = 'Unassigned · ' + unassigned;
  for (const folder of childFolders()) {
    const value = browse ? browse + '/' + folder : folder;
    const card = el('button', 'foldercard' + (isOriginal(value) ? ' archive' : ''));
    card.title = value; card.onclick = () => openFolder(value);
    if (!isOriginal(value)) allowDrop(card, value);
    const count = counts.get(folder) || 0;
    card.setAttribute('aria-label', value + ', ' + clipCount(count));
    card.append(el('span', 'foldername', folder), el('span', 'foldermeta', String(count)));
    grid.append(card);
  }
  if (grid.childElementCount) {
    bar.append(grid); grid.scrollLeft = scroll;
    grid.onwheel = ev => {
      if (ev.ctrlKey || ev.shiftKey || ev.deltaX || !ev.deltaY) return;
      const before = grid.scrollLeft;
      grid.scrollLeft += ev.deltaY * (ev.deltaMode === 1 ? 18 : 1);
      if (before !== grid.scrollLeft) ev.preventDefault();
    };
  }
  trail.scrollLeft = trail.scrollWidth;
}
function openFolder(path, all = false) {
  if (path === browse && all === allMode && !query && !picked.size && $('#grid').childElementCount) return;
  browse = path; allMode = all; query = ''; $('#search').value = ''; clearPicks(); render(true);
}
let addToEditor = false;
function showFolderForm(forEditor) {
  if (isBusy()) return;
  addToEditor = forEditor; $('#folderName').value = ''; $('#folderError').hidden = true;
  $('#folderDialog').showModal(); $('#folderName').focus();
}
$('#folderCancel').onclick = () => $('#folderDialog').close();
$('#folderForm').onsubmit = async ev => {
  ev.preventDefault();
  const name = $('#folderName').value.trim(), button = $('#folderSubmit');
  if (!name || button.disabled) return;
  const dialog = $('#folderDialog'), source = current?.name;
  button.disabled = true; $('#folderCancel').disabled = true;
  try {
    const r = await api('/api/folder', {name});
    dialog.close(); await loadClips(true);
    if (addToEditor && current?.name === source) { destination = r.name; updateOrganizer(); }
    else if (!current) openFolder(r.name);
  } catch (e) {
    $('#folderError').textContent = e.message; $('#folderError').hidden = false;
  } finally { button.disabled = false; $('#folderCancel').disabled = false; }
};
$('#folderDialog').oncancel = ev => { if ($('#folderSubmit').disabled) ev.preventDefault(); };
$('#newDest').onclick = () => showFolderForm(true);
function visible() {
  const q = query.trim().toLowerCase();
  if (!allMode && !browse) return directClips().filter(c => !q || c.name.toLowerCase().includes(q));
  if (q) {
    const prefix = scopePrefix();
    return info.clips.filter(c => c.name.startsWith(prefix) && (isOriginal(browse) || !isOriginal(c.name)) && c.name.toLowerCase().includes(q));
  }
  return allMode ? info.clips.filter(c => !isOriginal(c.name)) : directClips();
}
function navigationClips() {
  if (navList.length) return navList.filter(c => !isPending(c.name));
  const list = visible().filter(c => !isPending(c.name));
  if (current && list.some(c => c.name === current.name)) return list;
  return current && isOriginal(current.name) ? directClips() : list;
}
function navigateClip(step) {
  if (renaming || isBusy()) return;
  const list = navigationClips(), at = list.findIndex(c => c.name === (current && current.name));
  if (at < 0 || list.length < 2) return;
  const target = (at + step + list.length) % list.length;
  openClip(list[target].name);
}
function adjacentClip(name) {
  const list = navigationClips(), at = list.findIndex(c => c.name === name);
  if (at < 0) return null;
  return list[at + 1]?.name || list[at - 1]?.name || null;
}
function updateNavButtons() {
  const list = navigationClips(), at = list.findIndex(c => c.name === (current && current.name));
  const enabled = at >= 0 && list.length > 1;
  $('#prevClip').disabled = !enabled;
  $('#nextClip').disabled = !enabled;
  $('#queuePos').textContent = at < 0 ? '' : (at + 1) + ' / ' + list.length;
}
function groups(list) {
  const out = []; let cur = null;
  for (const c of list) { const d = dayLabel(c.mtime); if (!cur || cur.label !== d) { cur = {label: d, items: []}; out.push(cur); } cur.items.push(c); }
  return out;
}
async function loadClips(force) {
  if (renaming) return;
  const request = ++listRequest;
  try {
    const fresh = await api('/api/clips');
    if (request < listApplied) return;
    listApplied = request; info = fresh;
  } catch (e) { if (force) toast('Couldn\'t refresh library', e.message, 'bad'); return; }
  checkVersion();
  $('#ffNotice').hidden = info.ffmpeg;
  const libraryCount = info.clips.filter(c => !isOriginal(c.name)).length;
  $('#count').textContent = clipCount(libraryCount);
  if (current) { const c = info.clips.find(x => x.name === current.name); if (c) { current = c; drawInfo(); updateOrganizer(); } }
  const sig = JSON.stringify([info.folders, info.clips.map(c => [c.name, c.size, c.mtime, c.duration])]);
  if (sig === lastSig && !force) return;
  lastSig = sig;
  if (current) updateNavButtons();
  else render();
}
// ---------- multi-select ----------
const picked = new Set();
function togglePick(name, card) {
  if (picked.has(name)) picked.delete(name); else picked.add(name);
  if (card) { card.classList.toggle('picked', picked.has(name)); card.querySelector('.sel').setAttribute('aria-pressed',String(picked.has(name))); }
  updateSel();
}
function clearPicks() { picked.clear(); document.querySelectorAll('.card.picked').forEach(c => { c.classList.remove('picked'); c.querySelector('.sel').setAttribute('aria-pressed','false'); }); updateSel(); }
let selArm = null;
function disarmSel() { clearTimeout(selArm); selArm = null; $('#selDel').classList.remove('armed'); $('#selDel').textContent = 'Delete'; }
function updateSel() {
  $('#selMove').hidden = isOriginal(browse);
  $('#library').classList.toggle('selecting', picked.size > 0);
  $('#selBar').hidden = !picked.size;
  $('#selCount').textContent = picked.size + ' selected';
  disarmSel();
}
$('#selClear').onclick = clearPicks;
let moveNames = [], dragging = null;
function allowDrop(button, folder) {
  button.ondragover = ev => {
    if (!dragging || !dragging.some(n => parentFolder(n) !== folder)) return;
    ev.preventDefault(); ev.dataTransfer.dropEffect = 'move'; button.classList.add('drop-target');
  };
  button.ondragleave = ev => { if (!button.contains(ev.relatedTarget)) button.classList.remove('drop-target'); };
  button.ondrop = ev => {
    ev.preventDefault(); button.classList.remove('drop-target');
    if (dragging) moveClips(dragging, folder);
    dragging = null;
  };
}
async function moveClips(names, folder) {
  const batch = names.filter(n => parentFolder(n) !== folder);
  if (!batch.length || isBusy()) return;
  if (batch.some(isPending)) return toast('Move unavailable', 'Wait for queued edits to finish.', 'bad');
  busy('Moving ' + clipCount(batch.length) + '…');
  try {
    const r = await api('/api/move-many', {names:batch, folder});
    for (const moved of r.moved) {
      picked.delete(moved.from);
      delete localTrims[moved.from]; delete localMixes[moved.from];
    }
    for (const failure of r.failed) picked.add(failure.name);
    await loadClips(true);
    toast('Moved ' + clipCount(r.moved.length) + ' to ' + folderLabel(folder),
          r.failed.length ? r.failed.length + ' failed · ' + r.failed[0].error : '', r.failed.length ? 'bad' : 'ok');
  } catch (e) { toast('Move failed', e.message, 'bad'); }
  finally { busy(''); }
}
function showMove(names) {
  moveNames = names;
  const select = $('#moveFolder'); select.replaceChildren();
  const sources = new Set(names.map(parentFolder));
  for (const folder of ['', ...(info.folders || [])]) {
    if (isOriginal(folder) || (sources.size === 1 && sources.has(folder))) continue;
    select.add(new Option(folderLabel(folder), folder));
  }
  if (!select.length) return toast('No other folders', 'Create a game folder first.');
  $('#moveHeading').textContent = 'Move ' + clipCount(names.length);
  $('#moveDialog').showModal();
}
$('#selMove').onclick = () => showMove([...picked]);
$('#moveCancel').onclick = () => $('#moveDialog').close();
$('#moveForm').onsubmit = ev => {
  ev.preventDefault(); $('#moveDialog').close(); moveClips(moveNames, $('#moveFolder').value);
};
$('#selDel').onclick = async () => {
  const b = $('#selDel'), n = picked.size; if (!n) return;
  if (!selArm) { b.classList.add('armed'); b.textContent = 'Delete ' + n + (n === 1 ? ' clip?' : ' clips?');
    selArm = setTimeout(disarmSel, 3000); return; }
  disarmSel(); busy('Moving ' + n + (n === 1 ? ' clip' : ' clips') + ' to Recycle Bin…');
  try {
    const r = await api('/api/delete-many', {names: [...picked]}); busy('');
    toast('Moved ' + r.deleted + (r.deleted === 1 ? ' clip' : ' clips') + ' to Recycle Bin',
          r.failed.length ? r.failed.length + ' couldn\'t be deleted (in use?)' : '', r.failed.length ? 'bad' : 'ok');
    picked.clear(); r.failed.forEach(f => picked.add(f));
    await loadClips(true); updateSel();
  } catch (e) { busy(''); toast('Delete failed', e.message, 'bad'); }
};

let gridFrame = 0;
function render(resetScroll = false) {
  cancelAnimationFrame(gridFrame);
  const g = $('#grid'), sc = resetScroll ? 0 : g.parentNode.scrollTop;
  renderFolders();
  const content = document.createDocumentFragment();
  const list = visible();
  if (picked.size) {
    const present = new Set(list.filter(c => !isPending(c.name)).map(c => c.name));
    for (const n of picked) if (!present.has(n)) picked.delete(n);
  }
  if (!list.length) {
    const e = el('div', 'empty');
    e.append(el('strong', '', query ? 'No matching clips' : allMode ? 'No clips in the library yet' : 'This folder is empty'));
    e.append(el('span', '', query ? 'Try another file or folder name.' : allMode ? 'Choose your recordings folder in the OBS script settings.' : 'Choose this folder as the destination when organizing a clip.'));
    if (info.folder && !info.clips.length) e.append(el('span', 'hint', info.folder));
    g.replaceChildren(e); updateSel(); updateNavButtons(); return;
  }
  function* buildCards() {
    for (const grp of groups(list)) {
      const h = el('div', 'day', grp.label); h.append(el('span', '', grp.items.length + (grp.items.length === 1 ? ' clip' : ' clips')));
      const cards = el('div', 'cards');
      content.append(h, cards);
      for (const c of grp.items) {
        const card = el('div', 'card' + (newNames.has(c.name) ? ' new' : ''));
        card.tabIndex = 0; card.setAttribute('role','group'); card.setAttribute('aria-label', c.name);
        const th = thumbEl(c, 'thumb');
        if (!isOriginal(c.name)) {
          card.draggable = true;
          const img = th.querySelector('img'); if (img) img.draggable = false;
          card.ondragstart = ev => {
            if (renaming || isBusy()) return ev.preventDefault();
            dragging = picked.has(c.name) ? [...picked] : [c.name];
            ev.dataTransfer.effectAllowed = 'move'; ev.dataTransfer.setData('application/x-clip-library', 'move');
          };
          card.ondragend = () => {
            dragging = null; document.querySelectorAll('.drop-target').forEach(b => b.classList.remove('drop-target'));
          };
        }
        if (picked.has(c.name)) card.classList.add('picked');
        const box = el('button', 'sel'); box.title = 'Select ' + baseName(c.name); box.setAttribute('aria-label',box.title); box.setAttribute('aria-pressed',String(picked.has(c.name)));
        box.onclick = ev => { ev.stopPropagation(); togglePick(c.name, card); };
        th.append(box);
        if (c.duration) th.append(el('span', 'badge dur', dfmt(c.duration)));
        const bd = el('span', 'badge size' + (c.size > LIMIT() ? ' over' : ''), mb(c.size));
        bd.title = c.size > LIMIT() ? 'Above share target' : 'Within share target'; th.append(bd);
        const meta = el('div', 'meta'); const n = el('div', 'name', baseName(c.name)); n.title = c.name;
        meta.append(n, el('div', 'sub', (allMode || query ? folderLabel(parentFolder(c.name)) + '  ·  ' : '') + clock(c.mtime)));
        card.append(th, meta);
        if (isPending(c.name)) {
          card.classList.add('pending');
          card.setAttribute('aria-disabled', 'true');
          card.draggable = false;
          box.remove();
          meta.lastChild.textContent = 'Export in progress';
          cards.append(card);
          yield;
          continue;
        }
        card.onclick = () => { if (renaming) return; if (picked.size) togglePick(c.name, card); else openClip(c.name); };
        card.onkeydown = ev => { if (ev.target === card && (ev.key === 'Enter' || ev.key === ' ')) { ev.preventDefault(); ev.stopPropagation(); card.click(); } };
        card.oncontextmenu = ev => showMenu(ev, c, n);
        cards.append(card);
        yield;
      }
    }
  }
  const builder = buildCards();
  function paint(first) {
    const limit = first && sc ? Infinity : first ? 32 : 48;
    let done = false;
    for (let i = 0; i < limit; i++) {
      if (builder.next().done) { done = true; break; }
    }
    if (first) {
      g.replaceChildren(content);
      if (sc || resetScroll) g.parentNode.scrollTop = sc;
    } else if (content.childElementCount) g.append(content);
    if (!done) gridFrame = requestAnimationFrame(() => paint(false));
  }
  paint(true);
  updateSel();
  updateNavButtons();
  setTimeout(() => newNames.clear(), 4000);
}
$('#search').oninput = e => { query = e.target.value; clearPicks(); render(true); };
$('#refresh').onclick = () => loadClips(true);

// ---------------- Right-click menu ----------------
let menuEl = null;
function hideMenu() { if (menuEl) { menuEl.remove(); menuEl = null; } }
function showMenu(ev, c, nameEl) {
  ev.preventDefault(); hideMenu();
  const m = el('div', 'menu'); menuEl = m;
  const item = (label, fn, cls) => { const b = el('button', cls || '', label);
    b.onclick = e => { e.stopPropagation(); fn(b); }; m.append(b); return b; };
  item('Open', () => { hideMenu(); openClip(c.name); });
  if (!isOriginal(c.name)) item('Move to…', () => { hideMenu(); showMove(picked.has(c.name) ? [...picked] : [c.name]); });
  item('Rename', () => { hideMenu(); startRename(c, nameEl); });
  if (info.windows) item('Copy for Discord', () => { hideMenu(); copyClip(c.name); });
  item('Show in folder', () => { hideMenu(); api('/api/reveal', {name: c.name}).catch(e => toast('Error', e.message, 'bad')); });
  m.append(el('hr'));
  item('Delete', b => {
    if (!b.classList.contains('armed')) { b.classList.add('armed'); b.textContent = 'Click again to delete'; return; }
    hideMenu(); deleteClip(c.name);
  }, 'danger');
  document.body.append(m);
  const r = m.getBoundingClientRect();
  m.style.left = Math.min(ev.clientX, innerWidth - r.width - 6) + 'px';
  m.style.top = Math.min(ev.clientY, innerHeight - r.height - 6) + 'px';
}
document.addEventListener('mousedown', e => { if (menuEl && !menuEl.contains(e.target)) hideMenu(); });
document.addEventListener('scroll', hideMenu, true);
window.addEventListener('resize', hideMenu); window.addEventListener('blur', hideMenu);

function startRename(c, nameEl) {
  if (!nameEl || renaming) return;
  renaming = true;
  const input = el('input', 'rename'); input.value = baseName(c.name); input.spellcheck = false;
  const old = nameEl.textContent; nameEl.textContent = ''; nameEl.append(input);
  input.focus(); input.select();
  let done = false;
  const finish = async save => {
    if (done) return; done = true;
    const v = input.value.trim();
    renaming = false;
    if (!save || !v || v === baseName(c.name)) { nameEl.textContent = old; return; }
    nameEl.textContent = v;
    if (current && current.name === c.name) unloadVideo();
    try {
      const r = await api('/api/rename', {name: c.name, newName: v});
      toast('Renamed', r.name, 'ok');
      await loadClips(true);
      if (current && current.name === c.name) openClip(r.name);
    } catch (e) { nameEl.textContent = old; toast('Rename failed', e.message, 'bad');
      if (current && current.name === c.name) openClip(c.name); }
  };
  input.onclick = e => e.stopPropagation();
  input.onkeydown = e => { e.stopPropagation(); if (e.key === 'Enter') finish(true); if (e.key === 'Escape') finish(false); };
  input.onblur = () => finish(true);
}

async function copyClip(name) {
  try { await api('/api/copy', {name}); toast('Copied! Paste it in Discord with Ctrl+V', name, 'ok'); }
  catch (e) { toast('Copy failed', e.message, 'bad'); }
}
async function deleteClip(name) {
  busy('Moving to Recycle Bin…');
  try { await api('/api/delete', {name}); busy(''); toast('Moved to Recycle Bin', name); await loadClips(true); }
  catch (e) { busy(''); toast('Delete failed', e.message, 'bad'); }
}

// ---------------- Editor ----------------
function openClip(name, keep, preferredFolder) {
  if (isBusy()) return;
  if (isPending(name)) { toast('Export in progress', name); return; }
  flushTrim(); flushMix();
  const c = info.clips.find(x => x.name === name); if (!c) return;
  if (!navList.length || !navList.some(x => x.name === name)) {
    const list = visible();
    navList = list.some(x => x.name === name) ? [...list] : (isOriginal(name) ? [...directClips()] : [...list]);
  }
  cancelScrub(); retriedPlayback = false;
  editorEpoch++; current = c; dur = 0; sel = {a: 0, b: 0}; restore = keep && keep.b > keep.a ? keep : null;
  folderSig = null;
  const sourceFolder = parentFolder(name);
  destination = preferredFolder ?? (isOriginal(name) ? sourceFolder.split('/').slice(1).join('/') : sourceFolder);
  $('#keepOriginal').checked = true; $('#time').textContent = '0:00';
  $('#editorTitle').textContent = baseName(name); $('#editorTitle').title = name;
  $('#nameInput').value = baseName(c.name);
  $('#library').hidden = true; $('#editor').hidden = false;
  disarmDelete();
  const strip = $('#strip'); strip.hidden = true;
  if (info.ffmpeg) { strip.fetchPriority = 'high'; strip.onload = () => strip.hidden = false; strip.onerror = () => strip.hidden = true;
    strip.src = '/strip/' + enc(c.name) + '?m=' + c.mtime; }
  video.src = '/video/' + enc(c.name) + '?m=' + c.mtime; video.load();
  resetMixer(c);
  pk = null;
  if (info.ffmpeg) loadTrackInfo(c, editorEpoch);
  draw(); drawInfo(); updateNavButtons();
}
function unloadVideo() { cancelScrub(); video.pause(); video.removeAttribute('src'); video.load(); unloadTracks(); }
function closeEditor() { if (isBusy()) return; editorEpoch++; flushTrim(); flushMix(); if (updateOffered) { location.reload(); return; } if (isFs()) exitFs(); unloadVideo(); current = null; navList = []; $('#editor').hidden = true; $('#library').hidden = false; loadClips(true); }
$('#back').onclick = closeEditor;
$('#prevClip').onclick = () => navigateClip(-1);
$('#nextClip').onclick = () => navigateClip(1);

video.addEventListener('loadedmetadata', () => {
  if (!current || !video.getAttribute('src') || isBusy()) return;
  dur = video.duration || 0; sel = {a: 0, b: dur};
  if (restore) {
    sel = {a: Math.min(restore.a, dur), b: Math.min(restore.b, dur)};
    video.currentTime = Math.min(restore.t, dur);
    if (restore.resume) video.play().catch(() => {});
    restore = null;
  }
  else {
    const t = current && (current.name in localTrims ? localTrims[current.name] : current.trim);
    if (t && t[0] < t[1] && t[0] < dur) { sel = {a: t[0], b: Math.min(t[1], dur)}; video.currentTime = sel.a; }
    video.play().catch(() => {});
  }
  draw(); drawInfo();
});
let retriedPlayback = false;
video.addEventListener('error', () => {
  if (!current || !video.getAttribute('src') || !video.error) return;
  const {code, message} = video.error;
  if (code === 1) return;
  const name = current.name;
  const keep = restore || {a:sel.a, b:sel.b, t:scrubTarget ?? video.currentTime, resume:false};
  cancelScrub();
  if (dur && !retriedPlayback && (code === 2 || code === 3)) {
    retriedPlayback = true;
    restore = keep;
    video.src = '/video/' + enc(name) + '?retry=' + Date.now();
    video.load();
    toast('Reloading preview', 'Playback paused at ' + tfmt(keep.t));
    return;
  }
  const title = ({2:'Video connection interrupted', 3:'Video decoder stopped', 4:'Cannot open video'})[code];
  toast(title || 'Playback failed', message || 'Media error ' + code, 'bad',
    {label:'Retry', fn:() => { if (current?.name === name) openClip(name, keep, destination); }}, 12000);
});
video.addEventListener('play', () => $('#play').textContent = '❚❚');
video.addEventListener('pause', () => $('#play').textContent = '▶');
video.addEventListener('click', () => { if (!video.controls) togglePlay(); });

// fullscreen: opens the clip on the whole monitor; falls back to filling the panel
const stage = $('.stage');
function isFs() { return stage.classList.contains('theater'); }
function exitFs() { stage.classList.remove('theater'); video.controls = false; $('#fs').textContent = 'Fullscreen'; }
async function toggleFs() {
  if (!current) return;
  if (isFs()) return exitFs();
  video.pause();
  try { await api('/api/watch', {name: current.name, t: video.currentTime}); }
  catch (e) { video.controls = true; stage.classList.add('theater'); $('#fs').textContent = 'Exit fullscreen'; }
}
$('#fs').onclick = toggleFs;

// drag the bar under the video to make it taller or shorter; remembered per viewer
(function () {
  const st = $('#stage'), grip = $('#grip');
  const apply = h => { if (h) { st.style.setProperty('--sh', h + 'px'); st.classList.add('sized'); } else st.classList.remove('sized'); };
  try { const h = +localStorage.getItem('cl_video_h'); if (h > 0) apply(h); } catch (e) {}
  let y0 = 0, h0 = 0, on = false;
  grip.addEventListener('pointerdown', e => { on = true; y0 = e.clientY; h0 = st.getBoundingClientRect().height;
    grip.setPointerCapture(e.pointerId); grip.classList.add('drag'); e.preventDefault(); });
  grip.addEventListener('pointermove', e => { if (on) apply(Math.round(Math.max(150, Math.min(2400, h0 + e.clientY - y0)))); });
  const end = () => { if (!on) return; on = false; grip.classList.remove('drag');
    try { localStorage.setItem('cl_video_h', Math.round(st.getBoundingClientRect().height)); } catch (e) {} };
  grip.addEventListener('pointerup', end); grip.addEventListener('lostpointercapture', end); window.addEventListener('mouseup', end);
  grip.addEventListener('dblclick', () => { apply(0); try { localStorage.removeItem('cl_video_h'); } catch (e) {} });
})();

let zoom = 1, origin = 0;
const position = t => dur ? (t / dur - origin) * zoom : 0;
const clamp01 = n => Math.max(0, Math.min(1, n));
const pct = t => (100 * clamp01(position(t))) + '%';
function setViewport(scale, start) {
  zoom = scale; origin = Math.max(0, Math.min(1 - 1 / zoom, start));
  const tl = $('.tl');
  tl.style.setProperty('--origin', -100 * origin * zoom + '%');
  tl.style.setProperty('--zoom', zoom);
  tl.style.setProperty('--pan', (zoom > 1 ? 100 * origin / (1 - 1 / zoom) : 0) + '%');
  tl.style.setProperty('--span', 100 * zoom + '%');
  $('#zoomTools').hidden = zoom === 1;
  $('#zoomReset').textContent = zoom.toFixed(1) + '× · Fit';
  $('#zoomPan').value = zoom > 1 ? 10000 * origin / (1 - 1 / zoom) : 0;
  $('#hov').style.display = 'none';
  drawTimeline();
}
$('#zoomReset').onclick = () => setViewport(1, 0);
$('#zoomPan').oninput = e => setViewport(zoom, e.target.value / 10000 * (1 - 1 / zoom));
$('.tl').addEventListener('wheel', e => {
  if (!dur || drag || e.ctrlKey || !e.target.closest('#track,.lane') || !e.deltaY) return;
  const delta = e.deltaY * (e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? 300 : 1);
  if (zoom === 1 && delta > 0) return;
  e.preventDefault();
  const anchor = pointerFraction(e.clientX);
  const next = Math.min(32, Math.max(1, zoom * Math.exp(-delta * .002)));
  setViewport(next, origin + anchor * (1 / zoom - 1 / next));
}, {passive:false});
function drawTimeline() {
  const a = position(sel.a), b = position(sel.b);
  $('#hA').hidden = a < -1e-8; $('#hB').hidden = b > 1 + 1e-8;
  $('#hA').style.left = $('#shL').style.width = $('#selbox').style.left = pct(sel.a);
  $('#hB').style.left = $('#shR').style.left = pct(sel.b);
  $('#selbox').style.width = (clamp01(b) - clamp01(a)) * 100 + '%';
  drawLanes();
}
function draw() {
  drawTimeline();
  if (!current) return;
  const len = Math.max(0, sel.b - sel.a), full = isFull() && mixDefault();
  if (!full && info.ffmpeg && !pk && packetEpoch !== editorEpoch) loadPackets(current, editorEpoch);
  const exact = full ? current.size : exactTrimSize(isFull() ? 0 : sel.a, isFull() ? dur : sel.b);
  const est = exact != null ? exact : (dur ? current.size * len / dur : 0), over = est > LIMIT();
  const S = $('#stats'); S.innerHTML = '';
  [['Duration', dur ? tfmt(len) : '—'], [full ? 'File size' : 'Est. share size', (!full ? '≈ ' : '') + mb(est), over]].forEach(([k, v, o]) => {
    const s = el('div', 'stat' + (o ? ' over' : '')); s.append(el('div', '', k), el('div', '', v)); S.append(s); });
  $('#barFill').style.width = Math.min(100, est / LIMIT() * 100) + '%'; $('#barFill').classList.toggle('over', over);
  $('#barHint').textContent = (over ? 'Copy compresses to the ' : 'Within the ') + info.limitMB + ' MB share target.';
  $('#copyHint').textContent = over ? 'Compresses it to fit, then press Ctrl+V'
                             : full ? 'Then press Ctrl+V in Discord' : 'Copies the current selection and mix';
  updateOrganizer();
}
const isFull = () => !dur || (sel.a < 0.05 && sel.b > dur - 0.05);
// Exact trimmed size: the same packets ffmpeg will copy, summed live as the handles move.
let pk = null, packetEpoch = -1;
function lowerBound(arr, x) { let lo = 0, hi = arr.length; while (lo < hi) { const m = (lo + hi) >> 1; if (arr[m] < x) lo = m + 1; else hi = m; } return lo; }
function prefix(arr) { const p = new Float64Array(arr.length + 1); for (let i = 0; i < arr.length; i++) p[i + 1] = p[i] + arr[i]; return p; }
async function loadTrackInfo(c, epoch) {
  try {
    const r = await api('/tracks/' + enc(c.name) + '?m=' + c.mtime);
    if (editorEpoch !== epoch || current?.name !== c.name) return;
    setupTracks(c, r.tracks);
    draw();
  } catch (e) {
    if (epoch === editorEpoch) toast('Audio controls unavailable', e.message, 'bad');
  }
}
async function loadPackets(c, epoch) {
  packetEpoch = epoch;
  try {
    const r = await api('/packets/' + enc(c.name) + '?m=' + c.mtime);
    if (editorEpoch !== epoch || !current || current.name !== c.name || !r.vt.length) return;
    pk = {name: c.name, vt: r.vt, vk: r.vk, at: r.at, vp: prefix(r.vs), ap: prefix(r.as)};
    draw();
  } catch (e) { /* Keep the duration-based size estimate. */ }
}
function exactTrimSize(a, b) {
  if (!pk || !current || pk.name !== current.name) return null;
  const first = pk.vt[0], ki = lowerBound(pk.vk, a + first + 1e-3 + 1e-9) - 1;
  const lo = ki >= 0 ? pk.vk[ki] : first, hi = a + first + (b - a);
  const v0 = lowerBound(pk.vt, lo - 1e-3), v1 = lowerBound(pk.vt, hi);
  if (!mixDefault()) {
    const audio = allMuted() ? 0 : 160000 / 8 * (hi - lo);
    return Math.floor((pk.vp[v1] - pk.vp[v0]) * 1.003 + Math.max(0, v1 - v0) * 24 + audio * 1.02 + 8192);
  }
  const a0 = lowerBound(pk.at, lo - 0.05), a1 = lowerBound(pk.at, hi);
  const bytes = (pk.vp[v1] - pk.vp[v0]) + (pk.ap[a1] - pk.ap[a0]), n = Math.max(0, v1 - v0) + Math.max(0, a1 - a0);
  return Math.floor(bytes * 1.003 + n * 24 + 8192);
}
function drawInfo() {
  if (!current) return;
  const M = $('#meta2'); M.innerHTML = '';
  const d = new Date(current.mtime * 1000);
  [d.toLocaleDateString(undefined, {month: 'short', day: 'numeric'}) + ', ' + clock(current.mtime),
   folderLabel(parentFolder(current.name)), dfmt(current.duration || dur), video.videoWidth ? video.videoWidth + '×' + video.videoHeight : '', mb(current.size)]
    .filter(Boolean).forEach(t => M.append(el('span', '', t)));
}
let tickId = 0;
function requestTick() { if (!tickId) tickId = requestAnimationFrame(tick); }
function drawHead() {
  const t = scrubTarget ?? (video.currentTime || 0), pos = position(t);
  const left = pos < 0 || pos > 1 ? '-20px' : pct(t);
  $('#ph').hidden = pos < 0 || pos > 1;
  $('#ph').style.left = left;
  document.querySelectorAll('#lanes .lph').forEach(e => e.style.left = left);
}
function tick() {
  tickId = 0;
  if (current && dur) {
    if ($('#loop').checked && !video.paused && !video.seeking && scrubTarget === null &&
        loopFrom < sel.b - 0.05 && video.currentTime >= sel.b - 0.03) video.currentTime = sel.a;
    drawHead();
    if (performance.now() - lastSync > 250) { lastSync = performance.now(); syncTracks(false); }
    const t = $('#time'), time = tfmt(scrubTarget ?? video.currentTime) + ' / ' + tfmt(dur);
    if (t.textContent !== time) t.textContent = time;
  }
  if (current && !video.paused && !video.seeking && !video.error) requestTick();
}
['play','pause','seeking','seeked','loadedmetadata','timeupdate'].forEach(event => video.addEventListener(event, requestTick));

// ---------------- Audio mixer ----------------
// One track = the whole clip's audio. Several = OBS convention: track 1 is everything, 2+ are separate sources.
let tracks = [], mix = {vols: [], mutes: []}, tracksReady = false, lastSync = 0, mixTimer = null, mixDirty = false;
const localMixes = {}, pool = [];
let actx = null, vGain = null, mixBus = null;
const trackGain = v => v > 1 ? Math.min(4, v * v) : v;
const editable = () => tracks.length <= 1 ? [0] : tracks.map((_t, k) => k).slice(1);
const mixDefault = () => !tracks.length || editable().every(k => Math.abs((mix.vols[k] ?? 1) - 1) < 0.005 && !mix.mutes[k]);
const allMuted = () => tracks.length && editable().every(k => mix.mutes[k] || (mix.vols[k] ?? 1) < 0.005);
const mixOut = () => mixDefault() ? null : {vols: tracks.map((_t, k) => mix.vols[k] ?? 1), mutes: tracks.map((_t, k) => !!mix.mutes[k])};
function trackLabel(k) {
  const n = tracks.length;
  if (n <= 1) return 'Audio';
  const mine = (info.trackNames || {})[String(k)], live = (info.obsTrackNames || {})[String(k)];
  const file = (tracks[k] && tracks[k].name) || '';
  if (mine || live || file) return mine || live || file;
  // unnamed: borrow the usual names if no other lane already has them
  const others = editable().filter(j => j !== k).map(j => ((info.trackNames || {})[String(j)] || (info.obsTrackNames || {})[String(j)] || (tracks[j] && tracks[j].name) || '').toLowerCase());
  const taken = w => others.some(o => o.includes(w));
  if (!taken('mic')) return 'Mic';
  if (!taken('desktop')) return 'Desktop';
  return 'Track ' + (k + 1);
}
function editTrackName(k, span) {
  const input = el('input', 'tname'); input.value = trackLabel(k); input.spellcheck = false;
  span.replaceWith(input); input.focus(); input.select();
  let done = false;
  const finish = async save => {
    if (done) return; done = true;
    if (save) { try { const r = await api('/api/trackname', {k, name: input.value}); info.trackNames = r.trackNames; } catch (e) {} }
    renderMixer();
  };
  input.onkeydown = e => { e.stopPropagation(); if (e.key === 'Enter') finish(true); if (e.key === 'Escape') finish(false); };
  input.onblur = () => finish(true);
}
function ensureCtx() {
  try {
    if (!actx) {
      const C = window.AudioContext || window.webkitAudioContext; if (!C) return;
      actx = new C();
      const src = actx.createMediaElementSource(video);
      mixBus = actx.createDynamicsCompressor();
      mixBus.threshold.value = -1; mixBus.knee.value = 0; mixBus.ratio.value = 20;
      mixBus.attack.value = 0.001; mixBus.release.value = 0.06;
      mixBus.connect(actx.destination);
      vGain = actx.createGain(); src.connect(vGain); vGain.connect(mixBus);
      pool.forEach(connectTrack);
    }
    if (actx.state === 'suspended') actx.resume().catch(() => {});
  } catch (e) {}
}
['pointerdown', 'keydown'].forEach(t => document.addEventListener(t, () => { if (actx && actx.state === 'suspended') actx.resume().catch(() => {}); }, true));
function connectTrack(p) {
  if (!actx || p.gain) return;
  try { const src = actx.createMediaElementSource(p.el); p.gain = actx.createGain(); p.gain.gain.value = 0;
    src.connect(p.gain); p.gain.connect(mixBus); p.el.muted = false; } catch (e) {}
}
function unloadTracks() {
  tracksReady = false;
  pool.forEach(p => { p.el.oncanplay = p.el.onerror = null; p.el.pause(); p.k = -1; if (p.el.getAttribute('src')) { p.el.removeAttribute('src'); p.el.load(); } });
}
function resetMixer(c) {
  unloadTracks(); tracks = []; setViewport(1, 0);
  const saved = c.name in localMixes ? localMixes[c.name] : c.mix;
  mix = saved ? {vols: [...saved.vols], mutes: [...saved.mutes]} : {vols: [], mutes: []};
  $('#lanes').innerHTML = ''; $('.tl').style.setProperty('--lw', '0px'); applyMix();
}
function setupTracks(c, list) {
  tracks = list;
  for (let k = 0; k < tracks.length; k++) { if (mix.vols[k] == null) mix.vols[k] = 1; if (mix.mutes[k] == null) mix.mutes[k] = false; }
  renderMixer();
  applyMix();
}
function loadStems(c) {
  if (tracks.length >= 2 && !pool.some(p => p.k >= 0)) {
    const epoch = editorEpoch;
    const want = editable(); let ready = 0;
    want.forEach((k, i) => {
      if (!pool[i]) { const el = new Audio(); el.preload = 'auto'; el.muted = true; pool[i] = {el, gain: null, k: -1}; connectTrack(pool[i]); }
      const p = pool[i]; p.k = k;
      p.el.oncanplay = () => { if (epoch !== editorEpoch || p.k !== k || !current || current.name !== c.name) return;
        p.el.oncanplay = null; if (++ready === want.length) { tracksReady = true; syncTracks(true); applyMix(); } };
      p.el.onerror = () => {
        if (epoch !== editorEpoch || p.k !== k) return;
        unloadTracks();
        vGain.gain.value = allMuted() ? 0 : 1;
        toast('Audio preview unavailable', 'Playing the original mix.', 'bad');
      };
      p.el.src = '/audio/' + enc(c.name) + '?k=' + k + '&m=' + c.mtime; p.el.load();
    });
  }
}
function applyMix() {
  const n = tracks.length;
  const volume = n === 1 ? (mix.mutes[0] ? 0 : (mix.vols[0] ?? 1)) : 1;
  if (!actx && volume <= 1 && (n <= 1 || mixDefault())) {
    video.volume = volume;
    return;
  }
  if (!actx) ensureCtx();
  if (!actx || !vGain) return;
  video.volume = 1;
  if (n <= 1) { vGain.gain.value = trackGain(volume); pool.forEach(p => p.gain && (p.gain.gain.value = 0)); return; }
  const custom = !mixDefault() && !allMuted();
  if (custom && current) loadStems(current);
  const separate = tracksReady && custom;
  if (!custom) pool.forEach(p => p.el.pause());
  else if (separate && !video.paused && pool.some(p => p.k >= 0 && p.el.paused)) syncTracks(true);
  vGain.gain.value = separate || allMuted() ? 0 : 1;                     // as recorded: play track 1 untouched
  pool.forEach(p => { if (!p.gain) return; p.gain.gain.value = separate && p.k > 0 && !mix.mutes[p.k] ? trackGain(mix.vols[p.k] ?? 1) : 0; });
}
function syncTracks(force) {
  if (!tracksReady || mixDefault() || allMuted()) return;
  for (const p of pool) {
    if (p.k < 0 || !p.el.getAttribute('src')) continue;
    if (force || Math.abs(p.el.currentTime - video.currentTime) > 0.12) { try { p.el.currentTime = video.currentTime; } catch (e) {} }
    if (video.paused || video.seeking) { if (!p.el.paused) p.el.pause(); }
    else if (p.el.paused) p.el.play().catch(() => {});
  }
}
const LANE_COLORS = ['#22b38e', '#3b8fd9', '#e0952e', '#b56be0', '#d9534f', '#8bb83a'];
const SPK_ON = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M11 5 6 9H3v6h3l5 4z" fill="currentColor"/><path d="M15.5 8.5a5 5 0 0 1 0 7M18.5 5.5a9 9 0 0 1 0 13"/></svg>';
const SPK_OFF = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M11 5 6 9H3v6h3l5 4z" fill="currentColor"/><path d="m16 9 5 6M21 9l-5 6"/></svg>';
function renderMixer() {
  const L = $('#lanes'); L.innerHTML = '';
  if (!tracks.length || !current) return;
  editable().forEach((k, i) => {
    const color = LANE_COLORS[i % LANE_COLORS.length], muted = !!mix.mutes[k], vol = mix.vols[k] ?? 1;
    const row = el('div', 'tlrow' + (muted ? ' muted' : '')); row.style.setProperty('--tc', color);
    const lab = el('div', 'tlab'), spk = el('button', 'spk'); spk.innerHTML = muted ? SPK_OFF : SPK_ON;
    spk.title = muted ? 'Unmute' : 'Mute';
    const name = el('span', 'tn', trackLabel(k));
    if (tracks.length > 1) { name.classList.add('edit'); name.title = 'Click to rename (applies to every clip)'; name.onclick = () => editTrackName(k, name); }
    else name.title = 'Desktop audio and mic are on one track in this clip. Record them on separate tracks in OBS to adjust them separately.';
    const range = el('input'), val = el('span', 'tv', Math.round(vol * 100) + '%');
    range.type = 'range'; range.min = 0; range.max = 200; range.step = 1; range.value = Math.round(vol * 100);
    range.title = trackLabel(k) + ' volume (200% = +12 dB, double-click for 100%)'; range.setAttribute('aria-label', trackLabel(k) + ' volume');
    range.style.setProperty('--f', range.value / 200);
    lab.append(spk, name, range, val);
    const lane = el('div', 'lane' + (muted ? ' muted' : '')), wv = el('div', 'wv');
    lane.style.setProperty('--tc', color);
    lane.append(wv, el('div', 'lsh l'), el('div', 'lsh r'), el('div', 'lph'));
    const epoch = editorEpoch, img = new Image(), src = '/wave/' + enc(current.name) + '?k=' + k + '&m=' + current.mtime;
    img.onload = () => { if (epoch !== editorEpoch || !wv.isConnected) return; wv.style.webkitMaskImage = wv.style.maskImage = 'url("' + src + '")'; wv.classList.add('ready'); };
    img.src = src;
    const setVol = v => { mix.vols[k] = v; val.textContent = Math.round(v * 100) + '%'; wv.style.transform = 'scaleY(' + Math.min(1.6, Math.max(0.04, v)) + ')'; mixChanged(); };
    wv.style.transform = 'scaleY(' + Math.min(1.6, Math.max(0.04, vol)) + ')';
    range.oninput = () => { range.style.setProperty('--f', range.value / 200); setVol(range.value / 100); };
    range.ondblclick = () => { range.value = 100; range.oninput(); };
    spk.onclick = () => { mix.mutes[k] = !mix.mutes[k]; const m = mix.mutes[k];
      row.classList.toggle('muted', m); lane.classList.toggle('muted', m); spk.innerHTML = m ? SPK_OFF : SPK_ON; spk.title = m ? 'Unmute' : 'Mute'; mixChanged(); };
    lane.onpointerdown = ev => {
      if (!dur || ev.button !== 0 || drag) return;
      beginScrub(true);
      scrubTo(timeAt(ev.clientX));
      scheduleSeek();
    };
    row.append(lab, lane); L.append(row);
  });
  // same width for every panel: as wide as the longest name (capped)
  L.style.removeProperty('--nw');
  const w = Math.max(0, ...[...L.querySelectorAll('.tn')].map(n => n.scrollWidth));
  if (w) L.style.setProperty('--nw', Math.min(140, Math.ceil(w) + 2) + 'px');
  const first = L.querySelector('.tlab');
  alignLabels.disconnect();
  if (first) alignLabels.observe(first);
  alignTimeline();
  drawLanes();
}
function alignTimeline() {
  const first = $('#lanes .tlab');
  $('.tl').style.setProperty('--lw', first ? first.getBoundingClientRect().width + 'px' : '0px');
}
const alignLabels = new ResizeObserver(alignTimeline);
function drawLanes() {
  document.querySelectorAll('#lanes .lane').forEach(l => {
    l.children[1].style.width = pct(sel.a); l.children[2].style.left = pct(sel.b);
  });
  drawHead();
}
function mixChanged() {
  applyMix(); draw();
  if (current) localMixes[current.name] = mixOut();
  mixDirty = true; clearTimeout(mixTimer); mixTimer = setTimeout(flushMix, 500);
}
function flushMix() {
  clearTimeout(mixTimer); if (!mixDirty || !current) return; mixDirty = false;
  const m = mixOut(); localMixes[current.name] = m; current.mix = m;
  persistDraft('/api/setmix', {name: current.name, mix: m});
}

// timeline dragging
function pointerFraction(x) {
  const r = track.getBoundingClientRect();
  return clamp01((x - r.left - track.clientLeft) / Math.max(1, track.clientWidth));
}
function timeAt(x) { return dur * clamp01(origin + pointerFraction(x) / zoom); }
let drag = null, scrubTarget = null, resumeScrub = false, seekTimer = null;
function cancelScrub() {
  clearTimeout(seekTimer);
  seekTimer = null;
  drag = null;
  scrubTarget = null;
  resumeScrub = false;
  $('#hov').style.display = 'none';
}
function beginScrub(allowResume) {
  clearTimeout(seekTimer);
  seekTimer = null;
  resumeScrub = allowResume && (resumeScrub || !video.paused);
  scrubTarget = null;
  if (!video.paused) video.pause();
}
function scrubTo(t) {
  scrubTarget = t;
  requestTick();
}
function scheduleSeek() {
  clearTimeout(seekTimer);
  seekTimer = setTimeout(() => {
    seekTimer = null;
    commitSeek();
  }, 90);
}
function commitSeek() {
  // Only the most recent destination matters. Wait for the decoder to finish
  // the previous seek before issuing another, including across rapid clicks.
  if (drag || seekTimer !== null || video.seeking || !current || video.error) return;
  if (scrubTarget !== null) {
    const target = scrubTarget;
    scrubTarget = null;
    video.currentTime = target;
    if (video.seeking) return;
  }
  if (resumeScrub) {
    resumeScrub = false;
    video.play().catch(() => {});
  }
}
track.addEventListener('pointerdown', ev => {
  if (!dur || !ev.isPrimary || ev.button !== 0) return;
  track.setPointerCapture(ev.pointerId);
  drag = ev.target.id === 'hA' || ev.target.id === 'hB' ? ev.target.id : 'seek';
  beginScrub(drag === 'seek');
  if (drag === 'seek') scrubTo(timeAt(ev.clientX));
  ev.preventDefault();
});
track.addEventListener('pointermove', ev => {
  if (!dur) return; const t = timeAt(ev.clientX), h = $('#hov');
  h.style.display = 'block'; h.textContent = tfmt(t);
  const tw = track.clientWidth, hw = h.offsetWidth, x = position(t) * tw;
  h.style.left = Math.max(hw / 2, Math.min(tw - hw / 2, x)) + 'px';
  if (!drag) return;
  if (drag === 'hA') { sel.a = Math.max(0, Math.min(t, sel.b - 0.3)); scrubTo(sel.a); }
  else if (drag === 'hB') { sel.b = Math.min(dur, Math.max(t, sel.a + 0.3)); scrubTo(sel.b); }
  else { scrubTo(t); return; }
  scheduleTrimSave();
  drawTimeline();
});
track.addEventListener('pointerleave', () => { if (!drag) $('#hov').style.display = 'none'; });
function endDrag() {
  if (!drag) return;
  if (drag !== 'seek') { rememberTrim(); draw(); }
  drag = null;
  $('#hov').style.display = 'none';
  scheduleSeek();
}
track.addEventListener('pointerup', endDrag);
track.addEventListener('pointercancel', endDrag);
track.addEventListener('lostpointercapture', endDrag);
window.addEventListener('mouseup', endDrag);
window.addEventListener('blur', endDrag);

function togglePlay() {
  if (!dur) return;
  if (seekTimer !== null || video.seeking || drag) {
    resumeScrub = !(resumeScrub || !video.paused);
    if (!video.paused) video.pause();
  } else if (video.paused) video.play().catch(() => {}); else video.pause();
}
let loopFrom = 0;   // where playback last started; loop only kicks in if that was before the end handle
video.addEventListener('play', () => { loopFrom = video.currentTime; if (!video.seeking) syncTracks(true); });
video.addEventListener('seeked', () => {
  loopFrom = video.currentTime;
  commitSeek();
  if (!drag && !video.seeking && seekTimer === null) syncTracks(true);
});
video.addEventListener('seeking', () => pool.forEach(p => p.el.pause()));
video.addEventListener('pause', () => pool.forEach(p => { if (!p.el.paused) p.el.pause(); }));
function setA() { if (!dur) return; sel.a = Math.max(0, Math.min(video.currentTime, sel.b - 0.3)); draw(); trimDirty = true; rememberTrim(); }
function setB() { if (!dur) return; sel.b = Math.min(dur, Math.max(video.currentTime, sel.a + 0.3)); draw(); trimDirty = true; rememberTrim(); }
const localTrims = {};   // trims set this session, so a list refresh mid-save can't lose them
let trimTimer = null, trimDirty = false;
function scheduleTrimSave() { trimDirty = true; clearTimeout(trimTimer); trimTimer = setTimeout(rememberTrim, 400); }
function flushTrim() { if (trimDirty) rememberTrim(); }
function rememberTrim() {
  clearTimeout(trimTimer); trimDirty = false;
  if (!current || !dur) return;
  const full = isFull(), t = full ? null : [+sel.a.toFixed(3), +sel.b.toFixed(3)];
  current.trim = t; localTrims[current.name] = t;
  persistDraft('/api/settrim', {name: current.name, start: t ? t[0] : null, end: t ? t[1] : null});
}
let draftWrite = Promise.resolve();
function persistDraft(path, data) {
  draftWrite = draftWrite.then(() => api(path, data)).catch(() => {});
}
$('#play').onclick = togglePlay;

function effectiveMix() {
  if (tracks.length) return mixOut();
  return current.name in localMixes ? localMixes[current.name] : current.mix || null;
}
function operationMode() {
  const hasTrim = dur ? !isFull() : !!(current.name in localTrims ? localTrims[current.name] : current.trim);
  return hasTrim || effectiveMix() || isOriginal(current.name) ? 'edit' : 'move';
}
function updateOrganizer() {
  if (!current) return;
  const select = $('#destFolder'), folders = info.folders || [], source = parentFolder(current.name);
  const sig = JSON.stringify([folders,source]);
  if (sig !== folderSig) {
    folderSig = sig; select.replaceChildren();
    for (const path of ['', ...folders.filter(f => f && !isOriginal(f))]) {
      select.add(new Option(folderLabel(path) + (path === source ? ' (current)' : ''), path));
    }
  }
  select.value = destination;
  if (select.selectedIndex < 0) { select.value = ''; destination = ''; }
  const edit = operationMode() === 'edit', archived = isOriginal(current.name);
  const keep = archived || $('#keepOriginal').checked;
  $('#keepRow').hidden = !edit || archived;
  $('#organize').disabled = !dur || (edit ? !info.ffmpeg : destination === source);
  $('#copy').disabled = !info.windows || !dur;
  $('#setIn').disabled = $('#setOut').disabled = !dur; $('#resetTrim').disabled = !dur || isFull();
  const hint = $('#organizeHint');
  hint.classList.toggle('warn', edit && !keep);
  if (!edit) hint.textContent = destination === source ? 'Choose a different folder to move this recording.' : 'Moves the whole recording with all audio tracks.';
  else if (archived) hint.textContent = 'The full recording stays in ' + source + '.';
  else if (keep) hint.textContent = 'Full recording goes to Originals' + (destination ? '/' + destination : '') + '.';
  else hint.textContent = info.windows ? 'After saving, the full recording goes to the Recycle Bin.' : 'After saving, the source recording is removed.';
}
$('#destFolder').onchange = e => { destination = e.target.value; updateOrganizer(); };
$('#keepOriginal').onchange = updateOrganizer;
$('#setIn').onclick = setA; $('#setOut').onclick = setB;
$('#resetTrim').onclick = () => { sel = {a:0, b:dur}; rememberTrim(); draw(); };
const pendingExports = new Map();
const pendingNames = new Set();
const isPending = name => pendingNames.has(name);
let queueRequest = 0, queueTimer;
function displayQueue(active) {
  const first = active[0];
  $('#jobs').hidden = !first;
  document.body.classList.toggle('exporting', !!first);
  if (!first) { $('#jobDetails').open = false; return; }
  $('#jobTitle').textContent = 'Exports (' + active.length + ') · ' + baseName(first.name);
  $('#jobTime').textContent = first.status === 'queued' ? 'Queued' :
    (first.percent || 0) + '%' + (first.eta == null ? '' : ' · ~' + tfmt(first.eta, 0) + ' left');
  $('#jobMeter').value = first.percent || 0;
  const list = $('#jobList');
  const signature = JSON.stringify(active.map(j => [j.job, j.status, j.label, j.percent]));
  if (list.dataset.ids !== signature) {
    list.dataset.ids = signature;
    list.replaceChildren();
    for (const job of active) {
      const row = el('div', '', job.name);
      row.append(el('span', '', job.status === 'queued' ? 'Waiting' : (job.label || 'Preparing…') + ' · ' + (job.percent || 0) + '%'));
      list.append(row);
    }
  }
}
async function syncQueue() {
  clearTimeout(queueTimer);
  const request = ++queueRequest;
  try {
    const {jobs} = await api('/api/queue');
    if (request !== queueRequest) return;
    const active = jobs.filter(j => j.status === 'queued' || j.status === 'running');
    const finished = jobs.filter(j => pendingExports.has(j.job) && !active.includes(j));
    const before = [...pendingExports.keys()].join(',');
    pendingExports.clear();
    pendingNames.clear();
    for (const j of active) {
      pendingExports.set(j.job, j.name);
      pendingNames.add(j.name);
    }
    displayQueue(active);
    for (const j of finished) {
      const r = j.result;
      if (j.status === 'error') {
        toast('Export failed', j.name + ' · ' + j.error, 'bad', null, 15000);
      } else {
        if (!r.warning && !isOriginal(j.name)) {
          delete localTrims[j.name]; delete localMixes[j.name];
        }
        toast('Clip saved', r.warning || r.name, r.warning ? 'warn' : 'ok',
          {label:'Open', fn:async () => { await loadClips(true); openClip(r.name); }}, r.warning ? 15000 : 4500);
      }
    }
    if (before !== [...pendingExports.keys()].join(',')) await loadClips(true);
  } catch (e) { /* Retry while there is an active export. */ }
  if (request === queueRequest && pendingExports.size) queueTimer = setTimeout(syncQueue, 650);
}

async function saveClip() {
  if (!current || isBusy() || $('#organize').disabled) return;
  const name = current.name, mode = operationMode(), folder = destination, keepOriginal = isOriginal(name) || $('#keepOriginal').checked;
  const next = adjacentClip(name), keep = {t:video.currentTime, a:sel.a, b:sel.b};
  const body = {name, start:sel.a, end:sel.b, mix:effectiveMix()};
  flushTrim(); flushMix(); editorEpoch++; unloadVideo();
  busy(mode === 'edit' ? 'Saving edited clip…' : 'Moving recording…');
  const reopen = () => {
    openClip(name, keep, folder); $('#keepOriginal').checked = keepOriginal; updateOrganizer();
  };
  try {
    await draftWrite;
    if (mode === 'edit') {
      const job = crypto.getRandomValues(new Uint32Array(4)).join('-');
      await api('/api/queue', {...body, job, folder, mode, keepOriginal});
      pendingExports.set(job, name);
      pendingNames.add(name);
      navList = navList.filter(c => !isPending(c.name));
      busy('');
      if (next && !isPending(next) && info.clips.some(c => c.name === next)) openClip(next, null, folder);
      else closeEditor();
      syncQueue();
      return;
    }
    const r = await api('/api/organize', {...body, folder, mode, keepOriginal});
    await loadClips(true);
    busy('');
    navList = navList.filter(c => c.name !== name);
    delete localTrims[name]; delete localMixes[name];
    toast('File moved', r.name, 'ok');
    if (next && info.clips.some(c => c.name === next)) openClip(next, null, folder);
    else closeEditor();
  } catch (e) { busy(''); reopen(); toast("Couldn't save clip", e.message, 'bad', null, 8000); }
}
$('#organize').onclick = saveClip;

// rename
const nameIn = $('#nameInput');
nameIn.addEventListener('keydown', e => {
  if (e.key === 'Enter') nameIn.blur();
  if (e.key === 'Escape') { nameIn.value = baseName(current.name); nameIn.blur(); }
  e.stopPropagation();
});
nameIn.addEventListener('blur', async () => {
  if (!current) return;
  const v = nameIn.value.trim(), old = current.name;
  if (!v || v === baseName(old)) { nameIn.value = baseName(old); return; }
  const keep = {t: video.currentTime, a: sel.a, b: sel.b};
  flushTrim(); flushMix(); busy('Renaming clip…'); editorEpoch++; unloadVideo(); await draftWrite;
  try { const r = await api('/api/rename', {name: old, newName: v}); await loadClips(true);
    navList = navList.map(c => c.name === old ? {...c, name:r.name} : c);
    busy(''); openClip(r.name, keep); toast('Renamed', r.name, 'ok'); }
  catch (e) { busy(''); toast('Rename failed', e.message, 'bad'); openClip(old, keep); }
});

$('#copy').onclick = async () => {
  if (!current || !dur) return;
  flushMix();
  const name = current.name, size = current.size, full = isFull(), mix = effectiveMix(), plain = full && !mix;
  const est = plain ? size : exactTrimSize(full ? 0 : sel.a, full ? dur : sel.b);
  if (!plain || size > LIMIT()) {
    const big = est == null || est > LIMIT(), secs = Math.max(0, sel.b - sel.a);
    video.pause();
    busy(big ? 'Compressing ' + secs.toFixed(0) + 's to fit Discord… this can take a bit' : 'Preparing your copy…');
    const job = monitorExport();
    try { const r = await api('/api/copy-trim', full ? {name, job, mix} : {name, job, start: sel.a, end: sel.b, mix});
      busy('');
      toast('Copied ' + mb(r.size) + '! Paste it in Discord with Ctrl+V',
            r.compressed ? 'Compressed to fit Discord. Your original clip is untouched.' : 'Nothing added to your library', 'ok', null, 6000); }
    catch (e) { busy(''); toast('Couldn\'t copy', e.message, 'bad', null, 7000); }
    return;
  }
  if (size > LIMIT()) { toast('Too big for Discord (' + mb(size) + ')', 'Trim it shorter to get under ' + info.limitMB + ' MB.', 'bad', null, 6000); return; }
  try { await api('/api/copy', {name}); toast('Copied ' + mb(size) + '! Paste it in Discord with Ctrl+V', name, 'ok'); }
  catch (e) { toast('Copy failed', e.message, 'bad'); }
};
$('#reveal').onclick = () => current && api('/api/reveal', {name: current.name}).catch(e => toast('Error', e.message, 'bad'));

let armTimer = null;
function disarmDelete() { clearTimeout(armTimer); $('#del').classList.remove('armed'); $('#del').textContent = 'Delete'; }
$('#del').onclick = async () => {
  const b = $('#del');
  if (!b.classList.contains('armed')) { b.classList.add('armed'); b.textContent = 'Click again'; armTimer = setTimeout(disarmDelete, 3000); return; }
  disarmDelete();
  const name = current.name;
  const list = navigationClips(), at = list.findIndex(c => c.name === name);
  const nextName = list.length > 1 ? list[at + 1]?.name || list[at - 1]?.name : null;
  unloadVideo(); busy('Moving to Recycle Bin…');
  try { await api('/api/delete', {name}); busy(''); toast('Moved to Recycle Bin', name);
    await loadClips(true);
    if (nextName && info.clips.some(c => c.name === nextName)) { navList = []; openClip(nextName); }
    else closeEditor(); }
  catch (e) { busy(''); toast('Delete failed', e.message, 'bad'); openClip(name); }
};

document.addEventListener('keydown', ev => {
  if (isBusy() || $('#folderDialog').open || $('#moveDialog').open || ev.ctrlKey || ev.metaKey || ev.target.closest('input,select,textarea,[contenteditable=true]')) return;
  if (!current) {
    if (ev.key === '/') { $('#search').focus(); ev.preventDefault(); }
    else if (ev.key === 'Escape' && picked.size) clearPicks();
    return;
  }
  const k = ev.key.toLowerCase(), fps = 1 / 60;
  if (isFs()) {
    if (k === 'escape') { exitFs(); ev.preventDefault(); return; }
    if (document.activeElement === video) return;
  }
  if (k === ' ' && ev.target.closest('button')) return;
  if (k === ' ') togglePlay();
  else if (k === 'i') setA();
  else if (k === 'o') setB();
  else if (k === 'escape') closeEditor();
  else if (k === 'arrowleft' && !ev.shiftKey) navigateClip(-1);
  else if (k === 'arrowright' && !ev.shiftKey) navigateClip(1);
  else if (k === 'arrowleft') video.currentTime = Math.max(0, video.currentTime - 5);
  else if (k === 'arrowright') video.currentTime = Math.min(dur, video.currentTime + 5);
  else if (k === ',') { video.pause(); video.currentTime = Math.max(0, video.currentTime - fps); }
  else if (k === '.') { video.pause(); video.currentTime = Math.min(dur, video.currentTime + fps); }
  else return;
  ev.preventDefault();
});

// ---------------- Live updates ----------------
async function poll() {
  try {
    const r = await api('/api/events?since=' + (lastEvent ?? 0));
    if (lastEvent === null || r.last < lastEvent) lastEvent = r.last;
    else if (r.events.length) {
      for (const e of r.events) if (e.type === 'saved') {
        newNames.add(e.name);
        toast('Clip saved', e.name, 'ok', {label: 'Open', fn: () => { if (!isBusy()) openClip(e.name); }});
      }
      if (r.events.some(e => e.type === 'queue')) syncQueue();
      lastEvent = r.last; await loadClips(true);
    }
  } catch (e) {}
  setTimeout(poll, 1000);
}
loadClips(true); poll(); syncQueue();
setInterval(() => { if (!isBusy() && !document.hidden) loadClips(); }, 8000);
</script></body></html>
"""
