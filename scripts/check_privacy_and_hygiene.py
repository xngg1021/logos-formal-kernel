# -*- coding: utf-8 -*-
"""Zero-size-cutoff line-by-line, Python AST, and full Git-object privacy & hygiene gate (v3).

Enforces:
- Git-index + untracked non-ignored enumeration (`git ls-files --cached --others --exclude-standard -z`),
  failing closed if any entry is a symlink, gitlink/submodule, or non-regular file;
- Strict UTF-8 + NUL-free text verification across all worktree files and Git blobs;
- Structural path, URI, credential, Bearer, secret-assignment, URL userinfo (identity-only and password),
  personal webmail, non-corpus email, ORCID, local network endpoint, and session trace-ID detection;
- Optional runtime caller/CI-supplied custom token/fingerprint checks without committing unsalted
  personal digests or host hardware signatures into the repository;
- Full Git object audit (`commit`, `tag`, binary `tree` entry parser across ALL trees, and `blob`
  line-by-line + Python AST constant-folding deobfuscation).
"""
from __future__ import annotations

import ast
import base64
import codecs
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
import unicodedata

ROOT = Path(__file__).resolve().parents[1]

CANONICAL_SLL_1_0_LICENSE_SHA256 = "f6c982dafe666ceb2b01df4bc4f146e4facbd6f62753b7ae4cfd324f1db7cda6"

FORBIDDEN_SUFFIXES = (
    ".pdf", ".zip", ".tar", ".gz", ".tgz", ".7z", ".rar",
    ".sqlite", ".sqlite3", ".db", ".wal", ".shm", ".pyc", ".pyo",
    ".raw.html", ".bak", ".orig",
)

# Arbitrary Windows drive roots and MSYS local mount roots
WIN_DRIVE_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_.:/-])[A-Za-z]:(?:\\|/)[A-Za-z0-9_.\-]+"
)
MSYS_DRIVE_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_.:/-])/(?:[cdetCDET])/(?:[Uu]sers|home|Program|Windows|workspace|repos|research)[/\\A-Za-z0-9_.-]*"
)
POSIX_LOCAL_HOME_RE = re.compile(
    r"(?<![A-Za-z0-9_.:/-])/(?:[Uu]sers|home)/[A-Za-z0-9_.-]+"
)
FILE_URI_RE = re.compile(r"(?i)\bfile\s*:\s*//")

CREDENTIAL_RE = re.compile(
    r"(?<![A-Za-z0-9_-])(?:sk-(?:proj-|ant-|live-|test-|svcacct-|(?=[A-Za-z0-9_-]{0,128}[A-Z0-9]))[A-Za-z0-9_-]{20,}"
    r"|gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|AKIA[0-9A-Z]{16}"
    r"|AIza[0-9A-Za-z_-]{30,}|xox[baprs]-[A-Za-z0-9-]{15,}|-----BEGIN [A-Z ]*PRIVATE KEY-----)"
)
BEARER_RE = re.compile(r"(?i)\bBearer\s+(?![$\{<])[A-Za-z0-9_-]{16,}(?:\.[A-Za-z0-9_-]{8,}){0,2}")
SECRET_ASSIGN_RE = re.compile(
    r"(?i)(?:api[_-]?key|password|passwd|access[_-]?token|refresh[_-]?token|private[_-]?key|client[_-]?secret)"
    r"[\"\']?\s*[=:]\s*[\"\']?(?![$\{<\[])[A-Za-z0-9/+_!@#$%^&*.-]{16,}"
)
SESSION_TRACE_RE = re.compile(
    r"\b(?:local-[0-9a-f]{12,}|proc_[0-9a-f]{6,}|call_\d{8,}|deleg_[0-9a-f]{6,})\b"
)
LOCAL_ENDPOINT_RE = re.compile(
    r"\b(?:127\.0\.0\.1:\d{2,5}|localhost:\d{2,5}|192\.168\.\d{1,3}\.\d{1,3}|10\.\d{1,3}\.\d{1,3}\.\d{1,3})\b"
)
ORCID_RE = re.compile(r"\b0000-000\d-\d{4}-\d{3}[\dX]\b")
PERSONAL_WEBMAIL_RE = re.compile(
    r"(?i)[A-Za-z0-9._%+-]+@(?:gmail\.com|googlemail\.com|outlook\.com|hotmail\.com|icloud\.com|qq\.com|163\.com|126\.com|proton\.me|protonmail\.com)\b"
)
ANY_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
ALLOWED_PLACEHOLDER_EMAILS = frozenset({
    "noreply@example.invalid",
    "noreply@github.com",
    "xngg1021@users.noreply.github.com",
    "22747926+xngg1021@users.noreply.github.com",
})

ENV_PLACEHOLDER_RE = re.compile(
    r"^(?:\$\{[A-Z][A-Z0-9_]*\}|\{\{[A-Z][A-Z0-9_]*\}\}|\$[A-Z][A-Z0-9_]*|<REDACTED[^>]*>|\[REDACTED\]|\*\*\*)$"
)
URL_SCHEME_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+.-")
AUTHORITY_STOP_CHARS = frozenset(" \t\r\n\"'<>)]/?#")


def _load_runtime_fingerprints() -> frozenset[str]:
    """Load optional extra token SHA-256 digests from untracked env var `LOGOS_PRIVACY_FINGERPRINTS`."""
    raw_env = os.environ.get("LOGOS_PRIVACY_FINGERPRINTS", "").strip()
    if not raw_env:
        return frozenset()
    return frozenset(x.strip().lower() for x in raw_env.split(",") if len(x.strip()) == 64)


def normalize_visible(text: str) -> str:
    norm = unicodedata.normalize("NFKC", text)
    return "".join(ch for ch in norm if unicodedata.category(ch) != "Cf")


def has_url_userinfo(text: str) -> bool:
    """Detect BOTH identity-only and password-bearing RFC 3986 authority userinfo."""
    if "://" not in text or "@" not in text:
        return False
    pos = 0
    n = len(text)
    while pos < n:
        idx = text.find("://", pos)
        if idx < 0:
            break
        s_start = idx
        while s_start > pos and text[s_start - 1] in URL_SCHEME_CHARS:
            s_start -= 1
        auth_start = idx + 3
        auth_end = auth_start
        while auth_end < n and text[auth_end] not in AUTHORITY_STOP_CHARS:
            auth_end += 1
        if s_start < idx and text[s_start].isalpha():
            authority = text[auth_start:auth_end]
            at_rel = authority.rfind("@")
            if at_rel > 0 and authority[at_rel + 1:]:
                userinfo = authority[:at_rel]
                user_part, _, pw_part = userinfo.partition(":")
                if user_part and not ENV_PLACEHOLDER_RE.match(user_part):
                    if not pw_part or not ENV_PLACEHOLDER_RE.match(pw_part):
                        return True
        pos = max(idx + 3, auth_end)
    return False


def _strip_http_urls(line: str) -> str:
    return re.sub(r"https?://[^\s\"'<>)]+", " ", line)


def scan_line_privacy(
    line: str,
    *,
    fingerprints: frozenset[str] = frozenset(),
    is_public_corpus_text: bool = False,
) -> set[str]:
    """Scan a single line across all structural privacy, path, email, session, and credential rules."""
    cats: set[str] = set()
    cleaned = normalize_visible(line)
    no_http = _strip_http_urls(cleaned)

    if WIN_DRIVE_PATH_RE.search(no_http):
        cats.add("windows-private-path")
    if MSYS_DRIVE_PATH_RE.search(no_http):
        cats.add("msys-private-path")
    if POSIX_LOCAL_HOME_RE.search(no_http):
        cats.add("posix-private-path")
    if FILE_URI_RE.search(cleaned):
        cats.add("file-uri")
    if CREDENTIAL_RE.search(cleaned):
        cats.add("credential")
    if BEARER_RE.search(cleaned):
        cats.add("bearer-token")
    if SECRET_ASSIGN_RE.search(cleaned):
        cats.add("secret-assignment")
    if SESSION_TRACE_RE.search(cleaned):
        cats.add("local-session-id")
    if LOCAL_ENDPOINT_RE.search(cleaned):
        cats.add("local-network-endpoint")
    if ORCID_RE.search(cleaned):
        cats.add("orcid-identifier")
    if PERSONAL_WEBMAIL_RE.search(cleaned):
        cats.add("personal-webmail")
    if not is_public_corpus_text:
        for em in ANY_EMAIL_RE.findall(cleaned):
            if em.casefold() not in ALLOWED_PLACEHOLDER_EMAILS:
                cats.add("non-corpus-email")
                break
    if has_url_userinfo(cleaned):
        cats.add("url-userinfo")
    if fingerprints:
        words = re.findall(r"[A-Za-z0-9_.-]+|[\u3400-\u9fff]+", cleaned.casefold())
        tokens = set(words)
        tokens.update(a + " " + b for a, b in zip(words, words[1:]))
        for word in words:
            if re.search(r"[\u3400-\u9fff]", word):
                tokens.update(word[i:i + k] for k in range(2, 5) for i in range(len(word) - k + 1))
        if any(hashlib.sha256(tok.encode("utf-8")).hexdigest() in fingerprints for tok in tokens):
            cats.add("private-identifier-fingerprint")
    return cats


def scan_text_privacy(
    text: str,
    *,
    fingerprints: frozenset[str] = frozenset(),
    is_public_corpus_text: bool = False,
) -> list[dict[str, Any]]:
    """Line-by-line scan with continuation-line folding and zero size cutoff."""
    findings: list[dict[str, Any]] = []
    lines = text.splitlines()
    for lineno, line in enumerate(lines, 1):
        cats = scan_line_privacy(line, fingerprints=fingerprints, is_public_corpus_text=is_public_corpus_text)
        if cats:
            findings.append({"line": lineno, "categories": sorted(cats)})
    if "\\\n" in text or "\\\r\n" in text:
        folded = re.sub(r"\\\r?\n[ \t]*", "", text)
        for lineno, line in enumerate(folded.splitlines(), 1):
            cats = scan_line_privacy(line, fingerprints=fingerprints, is_public_corpus_text=is_public_corpus_text)
            if cats:
                findings.append({"line": lineno, "categories": sorted(c + "-folded" for c in cats)})
    return findings


def audit_python_ast_obfuscation(
    source: str,
    *,
    fingerprints: frozenset[str] = frozenset(),
) -> list[dict[str, Any]]:
    """Reconstruct static Python AST expressions (`chr`, `fromhex`, `b64decode`, `codecs.decode`, `+`, `join`)."""
    findings: list[dict[str, Any]] = []
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return [{"line": 1, "categories": ["invalid-python-syntax"]}]

    env: dict[str, Any] = {}

    def eval_const(node: ast.AST, depth: int = 0) -> Any:
        if depth > 24:
            return None
        if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes, int)):
            return node.value
        if isinstance(node, ast.Name) and node.id in env:
            return env[node.id]
        if isinstance(node, (ast.List, ast.Tuple)) and len(node.elts) <= 1024:
            vals = [eval_const(e, depth + 1) for e in node.elts]
            return vals if all(v is not None for v in vals) else None
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            lval = eval_const(node.left, depth + 1)
            rval = eval_const(node.right, depth + 1)
            if type(lval) is type(rval) and isinstance(lval, (str, bytes)) and len(lval) + len(rval) <= 65536:
                return lval + rval
        if isinstance(node, ast.Call):
            fn = node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, "id", "")
            lineno = getattr(node, "lineno", 1)
            if fn == "chr" and len(node.args) == 1:
                c = eval_const(node.args[0], depth + 1)
                if type(c) is int and 0 <= c <= 0x10FFFF:
                    return chr(c)
            if fn == "join" and isinstance(node.func, ast.Attribute) and len(node.args) == 1:
                sep = eval_const(node.func.value, depth + 1)
                seq = eval_const(node.args[0], depth + 1)
                if isinstance(sep, str) and isinstance(seq, list) and all(isinstance(x, str) for x in seq):
                    return sep.join(seq)
            if fn == "fromhex" and len(node.args) == 1:
                arg = eval_const(node.args[0], depth + 1)
                if isinstance(arg, str):
                    findings.append({"line": lineno, "categories": ["obfuscated-fromhex-literal"]})
                    try:
                        return bytes.fromhex(arg)
                    except ValueError:
                        return None
            if fn in ("b64decode", "urlsafe_b64decode") and len(node.args) >= 1:
                arg = eval_const(node.args[0], depth + 1)
                if isinstance(arg, (str, bytes)):
                    findings.append({"line": lineno, "categories": ["obfuscated-b64decode-literal"]})
                    try:
                        dec = base64.urlsafe_b64decode if fn == "urlsafe_b64decode" else base64.b64decode
                        return dec(arg)
                    except Exception:
                        return None
            if fn == "decode" and len(node.args) >= 2 and isinstance(node.func, ast.Attribute):
                raw_a = eval_const(node.args[0], depth + 1)
                enc_a = eval_const(node.args[1], depth + 1)
                if isinstance(raw_a, (str, bytes)) and isinstance(enc_a, str):
                    findings.append({"line": lineno, "categories": ["obfuscated-codecs-decode"]})
                    try:
                        return codecs.decode(raw_a, enc_a)
                    except Exception:
                        return None
        return None

    def check_val(lineno: int, val: Any) -> None:
        if isinstance(val, bytes):
            txt = val.decode("utf-8", errors="replace")
        elif isinstance(val, str):
            txt = val
        elif isinstance(val, list) and val and all(isinstance(x, str) and len(x) == 1 for x in val):
            txt = "".join(val)
        else:
            return
        cats = scan_line_privacy(txt, fingerprints=fingerprints, is_public_corpus_text=False)
        if cats:
            findings.append({"line": lineno, "categories": sorted("obfuscated-" + c for c in cats)})

    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            v = eval_const(stmt.value)
            if v is not None:
                env[stmt.targets[0].id] = v
                check_val(stmt.lineno, v)
        for sub in ast.walk(stmt):
            if isinstance(sub, (ast.BinOp, ast.Call, ast.List)):
                v = eval_const(sub)
                if v is not None:
                    check_val(getattr(sub, "lineno", 1), v)
    return findings


def iter_worktree_entries(root: Path = ROOT) -> tuple[list[Path], list[dict[str, Any]]]:
    """Enumerate Git-tracked (mode-checked) + untracked non-ignored paths; fail closed on non-regular entries."""
    irregular: list[dict[str, Any]] = []
    out: list[Path] = []
    if (root / ".git").exists():
        res_stage = subprocess.run(
            ["git", "ls-files", "--stage", "-z"],
            cwd=str(root),
            check=True,
            capture_output=True,
        )
        staged_modes: dict[str, str] = {}
        for rec in res_stage.stdout.split(b"\x00"):
            if not rec:
                continue
            meta_b, _, path_b = rec.partition(b"\t")
            mode_s = meta_b.decode("ascii").split()[0]
            staged_modes[path_b.decode("utf-8")] = mode_s

        res_untracked = subprocess.run(
            ["git", "ls-files", "--others", "--exclude-standard", "-z"],
            cwd=str(root),
            check=True,
            capture_output=True,
        )
        untracked_rels = {p.decode("utf-8") for p in res_untracked.stdout.split(b"\x00") if p}
        rels = sorted(set(staged_modes.keys()) | untracked_rels)
        for r in rels:
            mode_s = staged_modes.get(r)
            p = root / r
            if (mode_s is not None and mode_s not in ("100644", "100755")) or p.is_symlink() or not p.is_file():
                irregular.append({"file": r, "line": 0, "categories": ["irregular-or-symlink-index-entry"]})
            else:
                out.append(p)
        return out, irregular
    for p in sorted(root.rglob("*")):
        if "__pycache__" in p.parts:
            continue
        if p.is_symlink():
            irregular.append({"file": p.relative_to(root).as_posix(), "line": 0, "categories": ["irregular-or-symlink-index-entry"]})
        elif p.is_file():
            out.append(p)
    return out, irregular


def parse_git_tree_entries_with_oids(data: bytes) -> list[tuple[str, str, str]]:
    """Parse raw Git `tree` payload (`<mode> <filename>\x00<oid_bytes>`) into `(mode, name, hex_oid)`."""
    entries: list[tuple[str, str, str]] = []
    idx = 0
    n = len(data)
    while idx < n:
        nul = data.find(b"\x00", idx)
        if nul < 0 or nul + 21 > n:
            raise ValueError("Malformed Git tree object")
        mode_and_name = data[idx:nul].decode("utf-8")
        mode_s, _, entry_name = mode_and_name.partition(" ")
        oid_hex = data[nul + 1:nul + 21].hex()
        entries.append((mode_s, entry_name, oid_hex))
        idx = nul + 21
    return entries


def parse_git_tree_entries(data: bytes) -> list[str]:
    return [name for _, name, _ in parse_git_tree_entries_with_oids(data)]


def audit_git_objects(
    root: Path = ROOT,
    *,
    fingerprints: frozenset[str] = frozenset(),
) -> tuple[list[dict[str, Any]], int]:
    """Two-pass full Git object audit: first map all tree entries across ALL trees, then scan every object."""
    git_dir = root / ".git"
    if not git_dir.exists():
        return [], 0

    raw_objects: list[tuple[str, str, bytes]] = []
    with subprocess.Popen(
        ["git", "cat-file", "--batch-all-objects", "--batch"],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:
        try:
            assert proc.stdout is not None
            while True:
                header = proc.stdout.readline()
                if not header:
                    break
                oid, kind, size_s = header.decode("ascii").strip().split()
                size = int(size_s)
                data = proc.stdout.read(size)
                trailing = proc.stdout.read(1)
                if len(data) != size or trailing != b"\n":
                    raise RuntimeError(f"Truncated git object {oid}")
                raw_objects.append((oid, kind, data))
            rc = proc.wait(timeout=120)
            if rc != 0:
                raise RuntimeError(f"git cat-file exited with {rc}")
        except BaseException:
            proc.kill()
            proc.wait()
            raise

    # Pass 1: map child OID -> leaf entry names AND separate corpus-only vs non-corpus blob membership
    tree_map: dict[str, list[tuple[str, str, str]]] = {}
    oid_leaf_names: dict[str, set[str]] = {}
    referenced_child_trees: set[str] = set()
    commit_root_trees: set[str] = set()
    for oid, kind, data in raw_objects:
        if kind == "commit":
            first_line = data.split(b"\n", 1)[0]
            if first_line.startswith(b"tree ") and len(first_line) >= 45:
                commit_root_trees.add(first_line[5:45].decode("ascii", errors="ignore"))
        elif kind == "tree":
            parsed = parse_git_tree_entries_with_oids(data)
            tree_map[oid] = parsed
            for mode_s, name, child_oid in parsed:
                oid_leaf_names.setdefault(child_oid, set()).add(name)
                if mode_s == "40000":
                    referenced_child_trees.add(child_oid)

    corpus_blob_oids: set[str] = set()
    non_corpus_blob_oids: set[str] = set()
    root_trees = sorted((set(tree_map.keys()) - referenced_child_trees) | (commit_root_trees & set(tree_map.keys()))) or sorted(tree_map.keys())

    stack: list[tuple[str, str]] = [(rt, "") for rt in root_trees]
    seen_tree_paths: set[tuple[str, str]] = set()
    while stack:
        t_oid, prefix = stack.pop()
        if (t_oid, prefix) in seen_tree_paths or t_oid not in tree_map:
            continue
        seen_tree_paths.add((t_oid, prefix))
        for mode_s, name, child_oid in tree_map[t_oid]:
            full_rel = f"{prefix}/{name}" if prefix else name
            if mode_s == "40000":
                stack.append((child_oid, full_rel))
            else:
                if full_rel.startswith("corpus/"):
                    corpus_blob_oids.add(child_oid)
                else:
                    non_corpus_blob_oids.add(child_oid)

    findings: list[dict[str, Any]] = []
    for oid, kind, data in raw_objects:
        if kind == "tree":
            for entry_idx, (mode_s, entry_name, _) in enumerate(tree_map[oid], 1):
                if mode_s in ("120000", "160000"):
                    findings.append({"git_object": oid, "kind": "tree", "line": entry_idx, "categories": ["symlink-or-gitlink-mode"]})
                low_name = entry_name.casefold()
                if any(low_name.endswith(sfx) for sfx in FORBIDDEN_SUFFIXES):
                    findings.append({"git_object": oid, "kind": "tree", "line": entry_idx, "categories": ["forbidden-artifact-suffix"]})
                cats = scan_line_privacy(entry_name, fingerprints=fingerprints, is_public_corpus_text=False)
                if cats:
                    findings.append({"git_object": oid, "kind": "tree", "line": entry_idx, "categories": sorted(cats)})
            continue

        if b"\x00" in data:
            findings.append({"git_object": oid, "kind": kind, "line": 1, "categories": ["binary-nul-byte-payload"]})
            continue

        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            findings.append({"git_object": oid, "kind": kind, "line": 1, "categories": ["unexpected-binary-or-non-utf8-object"]})
            continue

        leaf_names = oid_leaf_names.get(oid, set())
        is_sll_license = (
            kind == "blob"
            and leaf_names == {"LICENSE"}
            and hashlib.sha256(data).hexdigest() == CANONICAL_SLL_1_0_LICENSE_SHA256
        )
        effective_fps = frozenset() if is_sll_license else fingerprints
        is_pub_corpus = False

        for hit in scan_text_privacy(text, fingerprints=effective_fps, is_public_corpus_text=is_pub_corpus):
            findings.append({"git_object": oid, "kind": kind, **hit})

        if kind == "blob" and any(n.endswith(".py") for n in leaf_names):
            for obf_hit in audit_python_ast_obfuscation(text, fingerprints=effective_fps):
                findings.append({"git_object": oid, "kind": "blob", **obf_hit})

    return findings, len(raw_objects)


def check(root: Path = ROOT, *, extra_fingerprints: frozenset[str] | None = None) -> dict[str, Any]:
    active_fps = (extra_fingerprints if extra_fingerprints is not None else _load_runtime_fingerprints())
    files_list, findings = iter_worktree_entries(root)
    files_scanned = 0
    lines_scanned = 0
    python_files = 0

    for fp in files_list:
        rel = fp.relative_to(root).as_posix()
        low_rel = rel.casefold()
        if any(low_rel.endswith(sfx) for sfx in FORBIDDEN_SUFFIXES):
            findings.append({"file": rel, "line": 0, "categories": ["forbidden-artifact-suffix"]})

        path_cats = scan_line_privacy(rel, fingerprints=active_fps, is_public_corpus_text=False)
        if path_cats:
            findings.append({"file": rel, "line": 0, "categories": sorted(path_cats)})

        raw = fp.read_bytes()
        if b"\x00" in raw:
            findings.append({"file": rel, "line": 1, "categories": ["binary-nul-byte-payload"]})
            files_scanned += 1
            continue

        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            findings.append({"file": rel, "line": 1, "categories": ["unexpected-binary-or-non-utf8-file"]})
            files_scanned += 1
            continue

        is_sll_license = (
            rel == "LICENSE"
            and hashlib.sha256(raw).hexdigest() == CANONICAL_SLL_1_0_LICENSE_SHA256
        )
        effective_fps = frozenset() if is_sll_license else active_fps
        if rel.startswith("corpus/"):
            findings.append({"file": rel, "line": 0, "categories": ["disallowed-corpus-directory"]})
        is_pub_corpus = False
        lines_scanned += len(text.splitlines())
        for hit in scan_text_privacy(text, fingerprints=effective_fps, is_public_corpus_text=is_pub_corpus):
            findings.append({"file": rel, **hit})

        if fp.suffix == ".py":
            python_files += 1
            for obf_hit in audit_python_ast_obfuscation(text, fingerprints=effective_fps):
                findings.append({"file": rel, **obf_hit})

        files_scanned += 1

    git_findings, git_objects = audit_git_objects(root, fingerprints=active_fps)
    findings.extend(git_findings)

    self_hex64 = set(re.findall(r"\b[0-9a-f]{64}\b", Path(__file__).read_text(encoding="utf-8")))
    non_license_self_hex64 = sorted(self_hex64 - {CANONICAL_SLL_1_0_LICENSE_SHA256})

    return {
        "schema": "logos-privacy-hygiene-gate/v3.1",
        "status": "failed" if findings else "passed",
        "files_scanned": files_scanned,
        "lines_scanned": lines_scanned,
        "python_files_scanned": python_files,
        "git_objects_scanned": git_objects,
        "size_cutoff_bytes": None,
        "scoped_rules": {
            "allowed_non_corpus_placeholder_emails": sorted(ALLOWED_PLACEHOLDER_EMAILS),
            "corpus_non_webmail_emails_permitted": False,
            "canonical_sll_1_0_license_sha256": CANONICAL_SLL_1_0_LICENSE_SHA256,
            "non_license_sha256_literals_in_gate_script": len(non_license_self_hex64),
        },
        "findings_count": len(findings),
        "findings": findings,
    }


def main() -> int:
    for _stream in (sys.stdout, sys.stderr):
        if hasattr(_stream, "reconfigure"):
            try:
                _stream.reconfigure(encoding="utf-8")
            except (AttributeError, ValueError, OSError):
                pass
    report = check(ROOT)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
