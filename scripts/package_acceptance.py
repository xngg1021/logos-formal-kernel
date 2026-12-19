#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Out-of-Tree Packaging, Blank-Venv Portability, Portable Receipt & Dual-Framing MCP Acceptance Gate (`v1.0.0`).

Strictly read-only with respect to `REPO_ROOT`:
1. Validates Agent Plugins 1.0.0 manifest contracts (`plugin.json` & `mcp.json`).
2. Copies clean source tree into a temporary workspace and builds `sdist` + `wheel`.
3. Safely extracts `sdist` (`filter='data'`), verifies portable manifests, relative Markdown links,
   corpus/fixture/benchmark physical isolation, and receipt exchange inside `sdist`, then rebuilds a second `wheel`.
4. Verifies 25-member parity between direct `wheel` and `sdist`-rebuilt `wheel`, installs each into separate
   blank `venv`s (`--no-deps`), verifies `-I` import origin, `PEP 562` cold-import isolation,
   `PYTHONUTF8=0` `logos doctor`, standalone `wheel` `logos receipt` / `-m logos_engine.portable_receipts`,
   and all 14 `logos-mcp` tools over JSONL and `Content-Length` framing.
5. Fails closed if `REPO_ROOT` gained or modified any file during the run.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from typing import Optional
import venv
import zipfile


REPO_ROOT = Path(__file__).resolve().parent.parent
SUBPROC_TIMEOUT = 120
EXPECTED_VERSION = "1.0.0"


def _venv_bin(venv_dir: Path, name: str) -> Path:
    if os.name == "nt":
        for ext in (".exe", ".cmd", ""):
            cand = venv_dir / "Scripts" / f"{name}{ext}"
            if cand.exists():
                return cand
        return venv_dir / "Scripts" / f"{name}.exe"
    return venv_dir / "bin" / name


def _snapshot_repo_root() -> dict[str, str]:
    snap: dict[str, str] = {}
    skip_top = {".git", ".venv", "__pycache__", ".pytest_cache"}
    for entry in sorted(REPO_ROOT.iterdir(), key=lambda p: p.name):
        if entry.name in skip_top:
            continue
        if entry.is_file():
            snap[entry.name] = hashlib.sha256(entry.read_bytes()).hexdigest()
        elif entry.is_dir():
            for sub in sorted(entry.rglob("*")):
                if "__pycache__" in sub.parts or sub.suffix == ".pyc":
                    continue
                if sub.is_file():
                    rel = sub.relative_to(REPO_ROOT).as_posix()
                    snap[rel] = hashlib.sha256(sub.read_bytes()).hexdigest()
    return snap


def _validate_agent_plugin_manifests(root: Path) -> None:
    import re as _re

    plugin = json.loads((root / "plugin.json").read_text(encoding="utf-8"))
    allowed_plugin_keys = {
        "$schema", "name", "version", "description", "author",
        "homepage", "repository", "license", "keywords", "extensions",
    }
    assert plugin.get("$schema") == "https://agent-plugins.org/schemas/1.0.0/plugin.schema.json"
    assert {"name", "version"} <= set(plugin.keys()) <= allowed_plugin_keys
    assert _re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", plugin["name"]) and plugin["name"] == "logos-formal-kernel"
    assert _re.fullmatch(r"\d+\.\d+\.\d+(-[A-Za-z0-9.-]+)?(\+[A-Za-z0-9.-]+)?", plugin["version"]) and plugin["version"] == EXPECTED_VERSION
    if "author" in plugin:
        assert isinstance(plugin["author"], dict) and set(plugin["author"].keys()) <= {"name", "email", "url"}
        assert isinstance(plugin["author"].get("name"), str) and plugin["author"]["name"]
    for url_k in ("homepage", "repository"):
        if url_k in plugin:
            assert isinstance(plugin[url_k], str) and plugin[url_k].startswith("https://")
    if "keywords" in plugin:
        assert isinstance(plugin["keywords"], list) and all(isinstance(x, str) and x for x in plugin["keywords"])

    mcp = json.loads((root / "mcp.json").read_text(encoding="utf-8"))
    assert set(mcp.keys()) == {"$schema", "mcpServers"}
    assert mcp["$schema"] == "https://agent-plugins.org/schemas/1.0.0/mcp.schema.json"
    assert isinstance(mcp["mcpServers"], dict) and mcp["mcpServers"]
    srv = mcp["mcpServers"]["logos-formal-kernel"]
    assert set(srv.keys()) <= {"type", "command", "args", "env", "cwd"}
    assert srv.get("type") == "stdio" and srv.get("command") == "logos-mcp"
    assert isinstance(srv.get("args", []), list) and all(isinstance(x, str) for x in srv.get("args", []))

    skill_raw = (root / "skills" / "formal-verify" / "SKILL.md").read_text(encoding="utf-8")
    assert skill_raw.startswith("---\n") and skill_raw.count("\n---\n") >= 1
    fm_block, body_block = skill_raw[4:].split("\n---\n", 1)
    assert body_block.strip(), "SKILL.md body must be non-empty"
    top_fm: dict[str, object] = {}
    cur_map: Optional[dict[str, str]] = None
    for raw_ln in fm_block.splitlines():
        if not raw_ln.strip() or raw_ln.lstrip().startswith("#"):
            continue
        if raw_ln.startswith("  ") and not raw_ln.startswith("    "):
            assert cur_map is not None and ":" in raw_ln, f"Malformed nested YAML line: {raw_ln!r}"
            nk, nv = raw_ln.strip().split(":", 1)
            cur_map[nk.strip()] = nv.strip().strip('"')
        else:
            assert not raw_ln.startswith((" ", "\t")) and ":" in raw_ln, f"Malformed top YAML line: {raw_ln!r}"
            tk, tv = raw_ln.split(":", 1)
            tk, tv = tk.strip(), tv.strip()
            if not tv:
                cur_map = {}
                top_fm[tk] = cur_map
            else:
                cur_map = None
                top_fm[tk] = tv.strip('"')
    allowed_skill_keys = {"name", "description", "license", "compatibility", "metadata", "allowed-tools"}
    assert {"name", "description"} <= set(top_fm.keys()) <= allowed_skill_keys, f"Invalid SKILL.md top-level keys: {set(top_fm.keys())}"
    assert top_fm["name"] == "formal-verify" and isinstance(top_fm["description"], str) and top_fm["description"]
    if "metadata" in top_fm:
        assert isinstance(top_fm["metadata"], dict) and top_fm["metadata"].get("version") == EXPECTED_VERSION


def _strip_code_fences(md_text: str) -> str:
    return re.sub(r"```[\s\S]*?```", "", md_text)


def _check_sdist_links_and_isolation(sdist_root: Path, checkout: Path) -> None:
    for dirname in ("corpus", "fixtures", "benchmarks", "tests"):
        assert not (sdist_root / dirname).exists(), f"Unexpected repository data inside sdist: {dirname}"

    sdist_resolved = sdist_root.resolve()
    md_files = sorted(sdist_root.rglob("*.md"))
    assert md_files, "Expected Markdown files inside unpacked sdist"

    link_re = re.compile(r"!?\[[^\]]*\]\(([^)\s]+)\)")
    for md_path in md_files:
        text = _strip_code_fences(md_path.read_text(encoding="utf-8"))
        for raw_target in link_re.findall(text):
            if raw_target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            rel_part = raw_target.split("#", 1)[0]
            if not rel_part:
                continue
            resolved = (md_path.parent / rel_part).resolve()
            assert sdist_resolved == resolved or sdist_resolved in resolved.parents, (
                f"Link escapes sdist root in {md_path.relative_to(sdist_root)}: {raw_target}"
            )
            assert resolved.exists(), (
                f"Broken relative link inside unpacked sdist {md_path.relative_to(sdist_root)}: {raw_target}"
            )

    for rel in ("README.md", "README.zh-CN.md"):
        text = (sdist_root / rel).read_text(encoding="utf-8")
        for flag in ("--verify-proposal-jsonl", "--corpus-manifest", "--trusted-rules"):
            match = re.search(rf"{flag} (examples/anchored_audit/[^\s\\]+)", text)
            assert match and (sdist_root / match[1]).is_file(), f"Invalid {flag} path in {rel}"
        for script_rel in ("reviews/v1.0/replay.py", "scripts/verify_receipt_oracle.py"):
            assert script_rel in text and (sdist_root / script_rel).is_file(), f"Missing {script_rel} in {rel}"


def _clean_subproc_env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONHOME")}


def _exercise_wheel_in_blank_venv(wheel_path: Path, venv_dir: Path, empty_cwd: Path) -> int:
    clean_env = _clean_subproc_env()
    venv.EnvBuilder(with_pip=True, clear=True).create(venv_dir)
    v_py = _venv_bin(venv_dir, "python")
    subprocess.run(
        [str(v_py), "-m", "pip", "install", "--no-deps", "--no-index", str(wheel_path)],
        cwd=str(empty_cwd),
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
        timeout=SUBPROC_TIMEOUT,
    )

    origin_probe = (
        "import logos_engine, pathlib, sys; "
        "p = pathlib.Path(logos_engine.__file__).resolve(); "
        "v = pathlib.Path(sys.argv[1]).resolve(); "
        "assert v in p.parents, f'Unexpected import origin: {p} not under {v}'; "
        "loaded = {m for m in sys.modules if m.startswith('logos_engine.')}; "
        "assert loaded == {'logos_engine.l0_calculus'}, f'Cold import loaded extra modules: {loaded}'"
    )
    subprocess.run(
        [str(v_py), "-I", "-c", origin_probe, str(venv_dir)],
        cwd=str(empty_cwd),
        env=clean_env,
        check=True,
        timeout=SUBPROC_TIMEOUT,
    )

    v_logos = _venv_bin(venv_dir, "logos")
    v_mcp = _venv_bin(venv_dir, "logos-mcp")
    assert v_logos.exists() and v_mcp.exists()

    doc_env = dict(clean_env)
    doc_env["PYTHONUTF8"] = "0"
    doc_res = subprocess.run(
        [str(v_logos), "doctor"],
        cwd=str(empty_cwd),
        env=doc_env,
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=SUBPROC_TIMEOUT,
    )
    doc_json = json.loads(doc_res.stdout)
    assert doc_json["version"] == EXPECTED_VERSION and doc_json["status"] == "ok"

    # Exercise standalone wheel-installed portable receipt issuance & zero-solver verification from empty_cwd!
    p_atom = {"op": "atom", "predicate": "p", "args": []}
    q_atom = {"op": "atom", "predicate": "q", "args": []}
    imp_pq = {"op": "implies", "antecedent": p_atom, "consequent": q_atom}
    q_file = empty_cwd / "wheel_query.json"
    bad_q_file = empty_cwd / "wheel_wrong_query.json"
    q_payload = json.dumps({"premises": [imp_pq, p_atom], "conclusion": q_atom}).encode("utf-8")
    q_file.write_bytes(q_payload)
    bad_q_file.write_bytes(json.dumps({"premises": [imp_pq, p_atom], "conclusion": p_atom}).encode("utf-8"))

    issued = subprocess.run(
        [str(v_logos), "receipt", "issue", "-"],
        cwd=str(empty_cwd),
        env=clean_env,
        input=q_payload,
        check=True,
        capture_output=True,
        timeout=SUBPROC_TIMEOUT,
    )
    verified = subprocess.run(
        [str(v_py), "-IB", "-m", "logos_engine.portable_receipts", "verify", str(q_file), "-"],
        cwd=str(empty_cwd),
        env=clean_env,
        input=issued.stdout,
        check=True,
        capture_output=True,
        timeout=SUBPROC_TIMEOUT,
    )
    v_out = json.loads(verified.stdout.decode("utf-8"))
    assert v_out["verified"] is True and v_out["verdict"] == "ENTAILED"

    rejected = subprocess.run(
        [str(v_py), "-IB", "-m", "logos_engine.portable_receipts", "verify", str(bad_q_file), "-"],
        cwd=str(empty_cwd),
        env=clean_env,
        input=issued.stdout,
        capture_output=True,
        timeout=SUBPROC_TIMEOUT,
    )
    assert rejected.returncode == 2 and not rejected.stdout
    q_file.unlink()
    bad_q_file.unlink()

    # Exercise full JSONL session lifecycle + all 14 advertised MCP tools end-to-end (including positive `logos_verify_proposal`!)
    valid_proposal = {
        "sample_id": "s1",
        "lang": "en",
        "text_v1": "All items pass.",
        "text_v2": "Item a fails.",
        "v1_spans": ["All items pass"],
        "v2_spans": ["Item a fails"],
        "v1_source_claims": [
            {
                "op": "forall",
                "var": "x",
                "sort": "Item",
                "body": {"op": "atom", "predicate": "pass", "args": [{"kind": "var", "name": "x", "sort": "Item"}]},
            }
        ],
        "v2_source_claims": [
            {"op": "not", "sub": {"op": "atom", "predicate": "pass", "args": [{"kind": "const", "name": "a", "sort": "Item"}]}}
        ],
    }
    valid_tool_calls = [
        ("logos_doctor", {}),
        ("logos_check_entailment", {"premises": [imp_pq, p_atom], "conclusion": q_atom}),
        ("logos_check_consistency", {"premises": [p_atom]}),
        ("logos_check_purification", {"source_formulas": [p_atom], "purified_formulas": [p_atom]}),
        ("logos_compare_formalizations", {"candidate_a": [p_atom], "candidate_b": [p_atom]}),
        ("logos_lint_clauses", {"clauses": [{"clause_id": "C1", "text": "Base clause."}]}),
        ("logos_verify_proposal", {"proposal": valid_proposal}),
        ("logos_export_formal", {"target_format": "smtlib2", "premises": [p_atom], "conclusion": p_atom}),
        ("logos_solve_hybrid", {"premises": [imp_pq, p_atom], "conclusion": q_atom}),
        ("logos_cross_check_smt", {"premises": [imp_pq, p_atom], "conclusion": q_atom}),
        (
            "logos_audit_xbrl_json",
            {
                "report_doc": {
                    "documentInfo": {
                        "documentType": "https://xbrl.org/2021/xbrl-json",
                        "namespaces": {"eg": "https://example.org/x", "lei": "http://standards.iso.org/iso/17442", "u": "http://www.xbrl.org/2003/iso4217"},
                    },
                    "facts": {
                        "f1": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:A", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2026-01-01T00:00:00", "unit": "u:EUR"}},
                        "ft": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:T", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2026-01-01T00:00:00", "unit": "u:EUR"}},
                    },
                },
                "rule_manifest": {
                    "manifest_id": "m",
                    "version": "1",
                    "rounding_mode": "round_to_nearest",
                    "namespaces": {"eg": "https://example.org/x"},
                    "rules": [{"rule_id": "r1", "total_concept": "eg:T", "items": [{"concept": "eg:A", "weight": "1"}]}],
                },
            },
        ),
        (
            "logos_analyze_dmn_table",
            {
                "dmn_xml": (
                    '<definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d" name="N" namespace="urn:example:n">'
                    '<decision id="c" name="C"><decisionTable id="t" hitPolicy="UNIQUE">'
                    '<input id="i"><inputExpression typeRef="boolean"><text>b</text></inputExpression></input>'
                    '<output id="o" typeRef="string"/>'
                    '<rule id="r1"><inputEntry><text>true</text></inputEntry><outputEntry><text>"y"</text></outputEntry></rule>'
                    '<rule id="r2"><inputEntry><text>false</text></inputEntry><outputEntry><text>"n"</text></outputEntry></rule>'
                    "</decisionTable></decision></definitions>"
                )
            },
        ),
        (
            "logos_lint_akoma_ntoso",
            {
                "akn_xml": (
                    '<akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0" version="3.1">'
                    '<act name="a"><body><article eId="art_1"><content><p>Text.</p></content></article></body></act></akomaNtoso>'
                )
            },
        ),
        ("logos_audit_argumentation", {"format": "iccma_af", "payload": "p af 2\n1 2\n"}),
    ]
    jsonl_msgs = [
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-11-25",
                "capabilities": {},
                "clientInfo": {"name": "pkg-gate", "version": EXPECTED_VERSION},
            },
        },
        {"jsonrpc": "2.0", "method": "notifications/initialized"},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
    ]
    for idx_t, (tname, targs) in enumerate(valid_tool_calls, start=10):
        jsonl_msgs.append({"jsonrpc": "2.0", "id": idx_t, "method": "tools/call", "params": {"name": tname, "arguments": targs}})

    raw_jsonl = b"".join(json.dumps(m).encode("utf-8") + b"\n" for m in jsonl_msgs)
    mcp_res = subprocess.run(
        [str(v_mcp)],
        cwd=str(empty_cwd),
        env=clean_env,
        input=raw_jsonl,
        check=True,
        capture_output=True,
        timeout=SUBPROC_TIMEOUT,
    )
    out_lines = [json.loads(ln.decode("utf-8")) for ln in mcp_res.stdout.splitlines() if ln.strip()]

    def _check_session(responses: list[dict]) -> None:
        assert [r["id"] for r in responses] == [m["id"] for m in jsonl_msgs if "id" in m]
        assert responses[0]["result"]["protocolVersion"] == "2025-11-25"
        listed_names = [t["name"] for t in responses[1]["result"]["tools"]]
        assert len(listed_names) == 14 and set(listed_names) == {t for t, _ in valid_tool_calls}
        for call_resp in responses[2:]:
            assert call_resp["result"]["isError"] is False, f"Tool call failed in blank venv: {call_resp}"
        # Check the positive proposal path on both transports.
        prop_resp = next(r for r in responses[2:] if r["id"] == 16)
        assert prop_resp["result"]["structuredContent"]["gate_status"] == "VERIFIED_CLEAN"
        assert prop_resp["result"]["structuredContent"]["final_verdict"] == "CONFLICT_LITERAL"

    _check_session(out_lines)

    # Replay the same session and all tool calls with Content-Length framing.
    def _lsp_wrap(obj: dict) -> bytes:
        b = json.dumps(obj).encode("utf-8")
        return f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b

    def _decode_lsp_stream(raw: bytes) -> list[dict]:
        frames: list[dict] = []
        pos = 0
        while pos < len(raw):
            hdr_end = raw.index(b"\r\n\r\n", pos)
            hdr = raw[pos:hdr_end].decode("ascii")
            clen = int(hdr.split(":", 1)[1].strip())
            body_start = hdr_end + 4
            body_end = body_start + clen
            frames.append(json.loads(raw[body_start:body_end].decode("utf-8")))
            pos = body_end
        return frames

    lsp_stream = b"".join(map(_lsp_wrap, jsonl_msgs))
    lsp_res = subprocess.run(
        [str(v_mcp)],
        cwd=str(empty_cwd),
        env=clean_env,
        input=lsp_stream,
        check=True,
        capture_output=True,
        timeout=SUBPROC_TIMEOUT,
    )
    lsp_frames = _decode_lsp_stream(lsp_res.stdout)
    _check_session(lsp_frames)
    return len(valid_tool_calls)


def run_package_acceptance() -> dict:
    before_snap = _snapshot_repo_root()
    _validate_agent_plugin_manifests(REPO_ROOT)

    with tempfile.TemporaryDirectory(prefix="logos_pkg_accept_") as tmp_s:
        tmp = Path(tmp_s)
        src_copy = tmp / "src_repo"
        dist_dir = tmp / "dist"
        sdist_unpack = tmp / "sdist_unpacked"
        dist2_dir = tmp / "dist_from_sdist"
        empty_run_dir = tmp / "empty_cwd"

        shutil.copytree(
            REPO_ROOT,
            src_copy,
            ignore=shutil.ignore_patterns(".git", ".venv", "__pycache__", ".pytest_cache", "*.pyc"),
        )
        dist_dir.mkdir(parents=True, exist_ok=True)
        dist2_dir.mkdir(parents=True, exist_ok=True)
        empty_run_dir.mkdir(parents=True, exist_ok=True)

        clean_env = _clean_subproc_env()
        subprocess.run(
            [sys.executable, "-c", "import setuptools.build_meta as bm, sys; bm.build_sdist(sys.argv[1])", str(dist_dir)],
            cwd=str(src_copy),
            env=clean_env,
            check=True,
            capture_output=True,
            text=True,
            timeout=SUBPROC_TIMEOUT,
        )
        subprocess.run(
            [sys.executable, "-c", "import setuptools.build_meta as bm, sys; bm.build_wheel(sys.argv[1])", str(dist_dir)],
            cwd=str(src_copy),
            env=clean_env,
            check=True,
            capture_output=True,
            text=True,
            timeout=SUBPROC_TIMEOUT,
        )

        sdists = list(dist_dir.glob("*.tar.gz"))
        direct_wheels = list(dist_dir.glob("*.whl"))
        assert len(sdists) == 1 and len(direct_wheels) == 1

        with tarfile.open(sdists[0], "r:gz") as tf:
            tf.extractall(sdist_unpack, filter="data")
        unpacked_roots = [p for p in sdist_unpack.iterdir() if p.is_dir()]
        assert len(unpacked_roots) == 1
        sdist_root = unpacked_roots[0]

        for required_rel in (
            "LICENSE",
            "README.md",
            "README.zh-CN.md",
            "docs/index.html",
            "docs/case-studies.md",
            "docs/case-studies.zh-CN.md",
            "docs/portable-receipts-and-architecture.md",
            "docs/portable-receipts-and-architecture.zh-CN.md",
            "docs/mcp-and-solver-bridges.md",
            "docs/mcp-and-solver-bridges.zh-CN.md",
            "plugin.json",
            "mcp.json",
            "skills/formal-verify/SKILL.md",
        ):
            assert (sdist_root / required_rel).exists(), f"Missing `{required_rel}` inside unpacked sdist"
        _validate_agent_plugin_manifests(sdist_root)
        _check_sdist_links_and_isolation(sdist_root, src_copy)

        sdist_env = dict(clean_env)
        sdist_env["PYTHONPATH"] = str(sdist_root)
        for mode in ("emit", "check"):
            result = subprocess.run(
                [sys.executable, "-BS", "scripts/exchange_receipts.py", mode, str(tmp / "packets")],
                cwd=sdist_root,
                env=sdist_env,
                capture_output=True,
                timeout=SUBPROC_TIMEOUT,
            )
            assert result.returncode == 0, result.stderr
            exchange = json.loads(result.stdout)
            assert exchange["mode"] == mode and len(exchange["cases"]) == 5

        subprocess.run(
            [sys.executable, "-c", "import setuptools.build_meta as bm, sys; bm.build_wheel(sys.argv[1])", str(dist2_dir)],
            cwd=str(sdist_root),
            env=clean_env,
            check=True,
            capture_output=True,
            text=True,
            timeout=SUBPROC_TIMEOUT,
        )
        rebuilt_wheels = list(dist2_dir.glob("*.whl"))
        assert len(rebuilt_wheels) == 1

        with zipfile.ZipFile(direct_wheels[0]) as zf1, zipfile.ZipFile(rebuilt_wheels[0]) as zf2:
            assert len(zf1.namelist()) == len(set(zf1.namelist())) == 25
            assert "logos_engine/portable_receipts.py" in zf1.namelist()
            assert sorted(zf1.namelist()) == sorted(zf2.namelist())
            for name in zf1.namelist():
                assert not {"corpus", "fixtures", "benchmarks", "tests"}.intersection(name.split("/")), name
                assert hashlib.sha256(zf1.read(name)).digest() == hashlib.sha256(zf2.read(name)).digest(), name

        n_tools_1 = _exercise_wheel_in_blank_venv(direct_wheels[0], tmp / "venv_direct", empty_run_dir)
        n_tools_2 = _exercise_wheel_in_blank_venv(rebuilt_wheels[0], tmp / "venv_sdist", empty_run_dir)
        assert n_tools_1 == n_tools_2 == 14

        v_logos_sdist = _venv_bin(tmp / "venv_sdist", "logos")
        anchored_run = subprocess.run(
            [
                str(v_logos_sdist),
                "--verify-proposal-jsonl",
                str(sdist_root / "examples/anchored_audit/proposals.jsonl"),
                "--corpus-manifest",
                str(sdist_root / "examples/anchored_audit/corpus_manifest.json"),
                "--trusted-rules",
                str(sdist_root / "examples/anchored_audit/trusted_rules.json"),
                "--audit-profile",
                "anchored-v1",
            ],
            cwd=str(empty_run_dir),
            env=clean_env,
            check=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=SUBPROC_TIMEOUT,
        )
        anchored_rep = json.loads(anchored_run.stdout)
        assert [r["final_verdict"] for r in anchored_rep["results"]] == [
            "CONFLICT_LITERAL",
            "CONFLICT_ONLY_WITH_BRIDGE",
        ], anchored_rep

        after_snap = _snapshot_repo_root()
        assert before_snap == after_snap, f"Source checkout mutated during package acceptance: {set(before_snap.items()) ^ set(after_snap.items())}"

        return {
            "status": "PASS",
            "wheel": rebuilt_wheels[0].name,
            "wheel_bytes": rebuilt_wheels[0].stat().st_size,
            "wheel_members": 25,
            "sdist": sdists[0].name,
            "sdist_bytes": sdists[0].stat().st_size,
            "mcp_tools_verified": n_tools_2,
            "portable_receipts_in_wheel": True,
        }


if __name__ == "__main__":
    report = run_package_acceptance()
    print(json.dumps(report, indent=2))
