# -*- coding: utf-8 -*-
"""Consolidated v1.0.0 regression suite for 19-module lower-triangular architecture, API freeze contracts, stdio MCP, and CLI parity."""
from __future__ import annotations

import ast
import hashlib
import inspect
import io
import json
import os
from pathlib import Path
from shutil import copytree
import subprocess
import sys
import tomllib

import pytest

import logos_engine as kernel
from logos_engine import And, Atom, Const, Exists, Not, Says, Var, check_entailment, solver_bridge, verify_evaluation_receipt_proof
from logos_engine.json_ast import formula_to_dict
from logos_engine.l1_evaporator import evaporate_boilerplate
from logos_engine.mcp_server import MCPSessionState, TOOLS_CATALOG, _read_next_frame, handle_jsonrpc_message
from scripts.verify_receipt_demo import EXPECTED

ROOT = Path(__file__).resolve().parents[1]
ARCH_SCRIPT = ROOT / "scripts/check_architecture.py"
PROTOCOL = "2025-06-18"
P_PAID = Atom("paid")
Q_UNREL = Atom("unrelated")


def _subproc_env(**extra: str) -> dict[str, str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env.update(extra)
    return env


def _digest(data: object) -> str:
    raw = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def test_19_module_lower_triangular_architecture_and_surface_freeze() -> None:
    run = subprocess.run([sys.executable, "-IBS", str(ARCH_SCRIPT)], capture_output=True, text=True, check=False)
    assert run.returncode == 0, run.stderr or run.stdout
    report = json.loads(run.stdout)
    from scripts.check_architecture import ALLOWED_TARGETS, ORDER

    authority = ast.parse((ROOT / "tests/test_v070_detox_mothership.py").read_bytes())
    (order,) = [
        ast.literal_eval(n.value)
        for n in ast.walk(authority)
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "ordered_modules" for t in n.targets)
    ]
    assert tuple(order) == ORDER and len(ORDER) == 19
    edges = {tuple(edge) for edge in report["edges"]}
    assert edges == {(src, dst) for src, line, dst in report["sites"] if line > 0}
    assert set(ALLOWED_TARGETS) == set(ORDER)
    assert all(dst in ALLOWED_TARGETS[src] for src, dst in edges)
    assert not report["errors"]

    # Clean repository root: zero loose .py scripts outside logos_engine/, scripts/, benchmarks/, reviews/, tests/
    assert list(ROOT.glob("*.py")) == []

    project = tomllib.loads((ROOT / "pyproject.toml").read_text("utf-8"))["project"]
    assert project["version"] == kernel.__version__ == "1.0.0"
    assert project["dependencies"] == [] and "dependencies" not in project.get("dynamic", [])
    assert project["scripts"] == {"logos": "logos_engine.cli:main", "logos-mcp": "logos_engine.mcp_server:main"}

    # Backward-compatible v0.9 68-symbol surface + 12 portable-receipt exports = 80 symbols
    assert len(set(kernel.__all__)) == 80
    for name in kernel.__all__:
        assert hasattr(kernel, name), name
    stable = ("check_entailment", "check_consistency", "verify_evaluation_receipt_proof", "audit_commitments", "verify_countermodel_well_formed")
    signatures = {name: str(inspect.signature(getattr(kernel, name))) for name in stable}
    assert _digest(signatures) == "a6ed3d50a8dc1f025fa11bf11cff01def66ecdea4270bc8d2af841142712baac"
    schemas = {tool["name"]: tool["inputSchema"] for tool in TOOLS_CATALOG}
    assert len(TOOLS_CATALOG) == len(schemas) == 14
    assert _digest(schemas) == "c3d0b22cc709c35319b5f0d2d976be2ae132bd8bdbc3a9e62a3835249d0f11a3"

    # Frozen 5 examples & 5 receipts byte-exact wire compatibility
    files = {
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for folder in ("examples", "receipts")
        for p in (ROOT / folder).glob("*.json")
    }
    assert _digest(files) == "8a485b6193cb0dced755393ddcc27509b46e6bee31e8ac3e2f930a2430c07e4f"
    from logos_engine import portable_receipts as host
    for name, verdict in EXPECTED.items():
        q = host.loads((ROOT / "examples" / f"{name}.json").read_bytes())
        raw = (ROOT / "receipts" / f"{name}.json").read_bytes()
        pkt = host.loads(raw)
        assert pkt["protocol"] == "logos-receipt/pilot-1"
        assert host.verify(q, pkt)["verdict"] == verdict
        assert host.dumps(host.issue(q)) == raw


@pytest.fixture
def mut_pkg(tmp_path: Path) -> Path:
    return copytree(ROOT / "logos_engine", tmp_path / "logos_engine", ignore=lambda _, names: [n for n in names if n == "__pycache__"])


def _inject(pkg: Path, code: str, module: str = "l0_calculus") -> int:
    path = pkg / f"{module}.py"
    line = len(path.read_bytes().splitlines()) + 2
    with path.open("a", encoding="utf-8") as f:
        f.write("\n" + code + "\n")
    return line + len(code.splitlines()) - 1


def test_architecture_gate_rejects_cycles_forbidden_imports_and_verifier_solver_calls(mut_pkg: Path) -> None:
    from scripts.check_architecture import check_architecture

    for code in [
        "import logos_engine.cli",
        "from .cli import main",
        "from . import cli as command",
        "from logos_engine import cli",
        "import importlib\nimportlib.import_module('logos_engine.cli')",
        "from importlib import import_module as load\nload('.cli', __package__)",
        "__import__('logos_engine.cli')",
    ]:
        pkg_c = copytree(mut_pkg, mut_pkg.parent / f"c_{abs(hash(code))}")
        _inject(pkg_c, "from . import l0_calculus", "cli")
        ln = _inject(pkg_c, code)
        rep = check_architecture(pkg_c)
        assert any(f"l0_calculus.py:{ln}:" in e and "cli" in e for e in rep["errors"])

    for code, reason in [
        ("from . import l0_calculus", "l0_calculus"),
        ("import logos_engine", "__init__"),
        ("import logos_engine.unlisted", "unlisted"),
        ("from .. import outside", "outside"),
        ("from sqlite3.dbapi2 import connect", "sqlite3"),
        ("import z3", "z3"),
        ("import requests", "requests"),
        ("open('probe')", "open"),
        ("from pathlib import Path\nPath('probe').read_bytes()", "I/O"),
        ("from socket import create_connection", "I/O"),
    ]:
        pkg_f = copytree(mut_pkg, mut_pkg.parent / f"f_{abs(hash((code, reason)))}")
        _inject(pkg_f, code)
        assert any("l0_calculus.py:" in e and reason in e for e in check_architecture(pkg_f)["errors"])

    # portable_receipts verifier functions cannot call check_entailment or open()
    pkg_pr = copytree(mut_pkg, mut_pkg.parent / "pr_mut")
    _inject(pkg_pr, "def bad_verifier(x):\n    return l0.check_entailment([], x)", "portable_receipts")
    assert any("portable_receipts.py:" in e and "solver coupling" in e for e in check_architecture(pkg_pr)["errors"])

    pkg_io = copytree(mut_pkg, mut_pkg.parent / "pr_io")
    _inject(pkg_io, "def bad_io(p):\n    return open(p, 'rb')", "portable_receipts")
    assert any("portable_receipts.py:" in e and "library I/O coupling" in e for e in check_architecture(pkg_io)["errors"])


def test_git_commit_identity_preflight_never_prints_addresses() -> None:
    for bad in (None, "AUTHOR", "COMMITTER"):
        env = os.environ.copy()
        for role in ("AUTHOR", "COMMITTER"):
            env[f"GIT_{role}_NAME"] = "Fixture"
            env[f"GIT_{role}_EMAIL"] = ("unexpected" if role == bad else "noreply") + "@example.invalid"
        run = subprocess.run([sys.executable, "-IBS", "scripts/check_commit_identity.py"], cwd=ROOT, capture_output=True, env=env, timeout=10)
        assert run.returncode == (1 if bad else 0)
        assert b"@" not in run.stdout + run.stderr
        if bad:
            assert bad.encode() in run.stderr


def _q(premises, goal) -> dict:
    return {"premises": list(map(formula_to_dict, premises)), "conclusion": formula_to_dict(goal)}


def _call(req_id, args, tool: str = "logos_check_entailment") -> dict:
    return {"jsonrpc": "2.0", "id": req_id, "method": "tools/call", "params": {"name": tool, "arguments": args}}


def _exchange(*frames) -> list[dict]:
    init = {"jsonrpc": "2.0", "id": "init", "method": "initialize", "params": {"protocolVersion": PROTOCOL, "capabilities": {}, "clientInfo": {"name": "test", "version": "1"}}}
    ready = {"jsonrpc": "2.0", "method": "notifications/initialized"}
    transcript = [init, ready, *frames]
    data = "".join((f if isinstance(f, str) else json.dumps(f)) + "\n" for f in transcript)
    run = subprocess.run([sys.executable, "-B", "-m", "logos_engine.cli", "mcp"], cwd=ROOT, env=_subproc_env(), input=data, capture_output=True, encoding="utf-8", timeout=15, check=True)
    hello, *replies = map(json.loads, run.stdout.splitlines())
    assert hello["result"]["protocolVersion"] == PROTOCOL
    return replies


def _payload(reply: dict, *, error: bool = False) -> dict:
    assert "error" not in reply
    result = reply["result"]
    assert result["isError"] is error
    (text,) = result["content"]
    assert json.loads(text["text"]) == result["structuredContent"]
    return result["structuredContent"]


def _witness_regions(n: int):
    atoms = [Atom(k, (Var("x"),)) for k in "abc"]
    for mask in range(n):
        a, b, c = [atom if mask & (1 << i) else Not(atom) for i, atom in enumerate(atoms)]
        yield Exists("x", "Entity", And(a, And(b, c)))


def test_stdio_mcp_dual_framing_hybrid_recovery_and_header_caps(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    for pre, goal, expected, has_proof in [
        ([And(P_PAID, Q_UNREL)], P_PAID, "ENTAILED", True),
        ([Not(P_PAID)], P_PAID, "REFUTED", True),
        ([P_PAID, Not(P_PAID)], Q_UNREL, "INCONSISTENT", True),
        ([Says("clerk", P_PAID)], P_PAID, "NOT_ENTAILED", False),
        ([Says("clerk", P_PAID)], Says("clerk", P_PAID), "ENTAILED", False),
        (list(_witness_regions(6)), Q_UNREL, "NOT_ENTAILED", False),
        (list(_witness_regions(7)), Q_UNREL, "UNDETERMINED", False),
    ]:
        (rep,) = _exchange(_call("query", _q(pre, goal)))
        wire = _payload(rep)
        native = check_entailment(pre, goal)
        assert wire["verdict"] == native.verdict.value == expected
        if has_proof:
            assert verify_evaluation_receipt_proof(premises=pre, conclusion=goal, receipt=native)[0]

    free = Atom("item", (Var("x"),))
    valid = _q([P_PAID], Q_UNREL)
    malformed, ast_err, opt_err, recovered = _exchange(
        "{", _call("free-var", _q([], free)), _call("unsupported", dict(valid, include_receipt=True)), _call("after", valid)
    )
    assert malformed["error"]["code"] == -32700 and "result" not in malformed
    for r_e in (ast_err, opt_err):
        err = _payload(r_e, error=True)
        assert err["error"] == "ASTValidationError" and {"verdict", "parse_status"}.isdisjoint(err)
    assert _payload(recovered)["verdict"] == "NOT_ENTAILED"

    # Hybrid invalid input never escalates
    p_tk, bad_tk = Atom("票"), Atom("票", (Const("a"),))
    monkeypatch.setattr(solver_bridge, "evaluate_entailment_with_smt", lambda *a, **kw: pytest.fail("escalated invalid"))
    rep_hyb = solver_bridge.check_entailment_hybrid([p_tk], bad_tk)
    assert rep_hyb.logos_receipt.parse_status.value == "INVALID_INPUT" and rep_hyb.resolved_by == "invalid_input"

    for mode in ("jsonl", "lsp"):
        frames = [
            _call("invalid", _q([p_tk], bad_tk), "logos_solve_hybrid"),
            _call("horizon", _q(list(_witness_regions(7)), Says("K", p_tk)), "logos_solve_hybrid"),
            _call("after", _q([p_tk], p_tk), "logos_solve_hybrid"),
        ]
        if mode == "jsonl":
            replies = _exchange(*frames)
        else:
            hello = {"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": PROTOCOL, "capabilities": {}, "clientInfo": {"name": "qa", "version": "1"}}}
            ready = {"jsonrpc": "2.0", "method": "notifications/initialized"}
            bodies = [json.dumps(f, ensure_ascii=False).encode("utf-8") for f in (hello, ready, *frames)]
            wire_b = b"".join(f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b for b in bodies)
            proc = subprocess.run([sys.executable, "-B", "-m", "logos_engine.cli", "mcp"], cwd=ROOT, env=_subproc_env(), input=wire_b, capture_output=True, check=True, timeout=20)
            stream = io.BytesIO(proc.stdout)
            replies = []
            for _ in range(4):
                body_b, err_t, framing, fatal = _read_next_frame(stream)
                assert body_b is not None and err_t is None and framing == "lsp" and not fatal
                replies.append(json.loads(body_b))
            replies.pop(0)
        assert "verdict" not in _payload(replies[0], error=True)
        assert _payload(replies[1])["verdict"] == "UNDETERMINED"
        assert _payload(replies[2])["verdict"] == "ENTAILED"

    for fields_n, accepted in [(31, True), (32, False)]:
        w_hdr = b"X-Test: ok\r\n" * (fields_n - 1) + b"Content-Length: 2\r\n\r\n{}"
        b_out, e_out, m_out, fat_out = _read_next_frame(io.BytesIO(w_hdr))
        assert m_out == "lsp" and ((b_out == b"{}") if accepted else (b_out is None and fat_out))


def test_cli_file_contracts_bom_handling_and_l1_evaporator_context_facts(tmp_path: Path) -> None:
    p_d = {"op": "atom", "predicate": "P", "args": []}
    r_d = {"op": "atom", "predicate": "R", "args": []}
    pair = {"candidate_a": [p_d], "candidate_b": [r_d]}
    ref = {"clause_id": "条款一", "refs": ["条款二"]}
    tools = {"--lint-clauses": "logos_lint_clauses", "--compare-proposals": "logos_compare_formalizations"}

    def run_cli(flag: str, doc: dict, encoding: str = "utf-8") -> subprocess.CompletedProcess[str]:
        p = tmp_path / "input.json"
        p.write_text(json.dumps(doc, ensure_ascii=False), encoding=encoding)
        return subprocess.run([sys.executable, "-B", "-m", "logos_engine.cli", flag, str(p)], cwd=ROOT, env=_subproc_env(), capture_output=True, text=True, encoding="utf-8", timeout=30)

    def mcp_call(flag: str, doc: dict) -> dict:
        sess = MCPSessionState(negotiated_protocol="2025-03-26", initialized_notified=True)
        resp = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": tools[flag], "arguments": doc}}, sess)
        assert isinstance(resp, dict)
        return resp["result"]

    for flag, doc, key in [
        ("--lint-clauses", {"clauses": [{"clause_id": "一", "ref": ["二"]}]}, "ref"),
        ("--lint-clauses", {"clauses": [], "required_term": []}, "required_term"),
        ("--lint-clauses", {"clauses": [{"clause_id": "一", "refs": "二"}]}, "refs"),
        ("--lint-clauses", {"clauses": [], "schedules": [{"table_id": "T", "declared_total": 0, "row": []}]}, "row"),
        ("--compare-proposals", {**pair, "shared_backgrounds": [p_d, r_d]}, "shared_backgrounds"),
        ("--compare-proposals", {**pair, "require_shared_vocabulary": "false"}, "require_shared_vocabulary"),
        ("--compare-proposals", {**pair, "candidate_b": [{**r_d, "argument": []}]}, "argument"),
    ]:
        ctrl = mcp_call(flag, doc)
        assert ctrl["isError"] is True and key in ctrl["structuredContent"]["message"]
        c_res = run_cli(flag, doc)
        assert c_res.returncode == 1 and c_res.stdout == "" and key in c_res.stderr and "Traceback" not in c_res.stderr

    for flag, doc in [("--solve-hybrid", {"premises": [p_d], "conclusion": p_d}), ("--lint-clauses", {"clauses": [ref]}), ("--compare-proposals", pair)]:
        plain = run_cli(flag, doc)
        bom = run_cli(flag, doc, encoding="utf-8-sig")
        assert plain.returncode == bom.returncode == 0 and json.loads(bom.stdout) == json.loads(plain.stdout)

    # BOM still rejected on MCP wire
    bom_body = json.dumps({"jsonrpc": "2.0", "method": "ping", "id": 1}).encode("utf-8-sig")
    bom_frame = f"Content-Length: {len(bom_body)}\r\n\r\n".encode("ascii") + bom_body
    mcp_bom = subprocess.run([sys.executable, "-B", "-m", "logos_engine.cli", "mcp"], cwd=ROOT, env=_subproc_env(), input=bom_frame, capture_output=True, check=True, timeout=30)
    assert json.loads(mcp_bom.stdout.split(b"\r\n\r\n", 1)[1])["error"]["code"] == -32700

    # L1 evaporator preserves embedded factual conditions while stripping boilerplate
    for fact in ("未完成80%验收", "已完成80%验收", "已完成90%验收", "已批准", "未批准"):
        for wrap in ("在当前{}的背景下", "随着{}的持续推进"):
            cln = evaporate_boilerplate(f"{wrap.format(fact)}，申请付款。综上所述，未来可期。")
            assert fact in cln.dehydrated_text and "申请付款" in cln.dehydrated_text and "综上所述" not in cln.dehydrated_text
    for clause in ("并非未来可期。", "注入新动能不足三成。"):
        assert evaporate_boilerplate(clause).dehydrated_text == clause
