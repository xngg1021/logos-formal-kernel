# -*- coding: utf-8 -*-
"""Comprehensive regression, review-counterexample & live Z3 suite for Logos Formal Kernel v0.8.0."""
from __future__ import annotations

import ast
import importlib.util
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading

import pytest

import logos_engine as lg
from logos_engine.invariants import TemporalConstraint
from logos_engine.l0_calculus import eval_in_model
from logos_engine.json_ast import (
    ASTValidationError,
    countermodel_from_dict,
    countermodel_to_dict,
    formula_from_dict,
    formula_to_dict,
)
from logos_engine.mcp_server import (
    DEFAULT_PROTOCOL_VERSION,
    MAX_BLANK_PREAMBLE_BYTES,
    MCPSessionState,
    SUPPORTED_PROTOCOLS,
    TOOLS_CATALOG,
    dispatch_tool_call,
    handle_jsonrpc_message,
    serve_stdio,
)
from logos_engine.proofcheck import verify_evaluation_receipt_proof
from logos_engine.solver_bridge import (
    UnsupportedBridgeFragmentError,
    _is_valid_single_query_smt2,
    check_entailment_hybrid,
    cross_check_entailment_with_smt,
    evaluate_entailment_with_smt,
    probe_external_solvers,
    solve_smtlib2_text,
    to_dimacs_cnf,
    to_lean4_challenge,
    to_smtlib2,
    to_tptp_tff,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
HAS_Z3 = importlib.util.find_spec("z3") is not None


def test_horn_dag_closure_proof_and_verifier_depth_ceiling():
    """Verifies 170-premise Horn DAG emits a verified proof and >=257-step chains never emit invalid proofs."""
    atoms_170 = [lg.Atom(f"node_{i}", ()) for i in range(171)]
    premises_170 = [atoms_170[0]]
    for i in range(170):
        if i % 3 == 0 and i >= 3:
            premises_170.append(lg.Implies(lg.And(atoms_170[i - 2], atoms_170[i]), atoms_170[i + 1]))
        else:
            premises_170.append(lg.Implies(atoms_170[i], atoms_170[i + 1]))

    rec_170 = lg.check_entailment(premises_170, atoms_170[170])
    assert rec_170.verdict == lg.QueryVerdict.ENTAILED
    assert rec_170.proof_certificate is not None
    ok_170, msg_170 = verify_evaluation_receipt_proof(
        premises=premises_170, conclusion=atoms_170[170], receipt=rec_170
    )
    assert ok_170 is True, msg_170

    # Exact 256-link linear Horn chain hits the exact verifier depth boundary (`depth == 256 <= 256`)
    atoms_256 = [lg.Atom(f"c256_{i}", ()) for i in range(257)]
    prems_256 = [atoms_256[0], *(lg.Implies(atoms_256[i], atoms_256[i + 1]) for i in range(256))]
    rec_256 = lg.check_entailment(prems_256, atoms_256[256])
    assert rec_256.verdict == lg.QueryVerdict.ENTAILED
    assert rec_256.proof_certificate is not None
    ok_256, msg_256 = verify_evaluation_receipt_proof(
        premises=prems_256, conclusion=atoms_256[256], receipt=rec_256
    )
    assert ok_256 is True, msg_256

    # 257-link Horn chain exceeds `proofcheck.py` depth cap (256): must return `proof_certificate=None`
    # rather than emitting a proof certificate that `proofcheck.py` rejects!
    atoms_257 = [lg.Atom(f"c257_{i}", ()) for i in range(258)]
    prems_257 = [atoms_257[0], *(lg.Implies(atoms_257[i], atoms_257[i + 1]) for i in range(257))]
    rec_257 = lg.check_entailment(prems_257, atoms_257[257])
    assert rec_257.verdict == lg.QueryVerdict.ENTAILED
    assert rec_257.proof_certificate is None


def test_four_standard_formal_exports_bijective_symbols_and_soundness_guards():
    """Checks SMT-LIB, DIMACS, TPTP, Lean 4 exports, collision-free symbol allocation, and modal/injection guards."""
    x = lg.Var("x", "Obj")
    c_fruit = lg.Const("apple", "Obj", concept_scope="fruit")
    c_corp = lg.Const("apple", "Obj", concept_scope="company")

    p_univ = lg.ForAll("x", "Obj", lg.Implies(lg.Atom("edible", (x,)), lg.Atom("organic", (x,))))
    p_fact = lg.Atom("edible", (c_fruit,))
    p_non = lg.Not(lg.Atom("edible", (c_corp,)))
    goal = lg.Atom("organic", (c_fruit,))

    smt2 = to_smtlib2(
        [p_univ, p_fact, p_non],
        goal,
        temporal_constraints=[TemporalConstraint("t1", "<", "t2", "src")],
        produce_unsat_cores=True,
    )
    assert "(set-logic UFLIA)" in smt2
    assert "(declare-sort S_Obj 0)" in smt2
    assert "(< t_ev_t1 t_ev_t2)" in smt2
    assert smt2.count("(declare-const c_Obj_apple_") == 2

    # Reject SMT-LIB logic injection and fragment-incompatible logic overrides (e.g. `QF_UF` on quantified input)
    with pytest.raises(ValueError, match="Unsupported SMT-LIB logic"):
        to_smtlib2([p_fact], goal, logic="QF_UF)\n(assert false")
    with pytest.raises(ValueError, match="quantified SMT-LIB logic"):
        to_smtlib2([p_univ], goal, logic="QF_UF")
    with pytest.raises(ValueError, match="integer arithmetic logic"):
        to_smtlib2([p_fact], goal, temporal_constraints=[TemporalConstraint("t1", "<", "t2", "src")], logic="QF_UF")

    # Verify Atom("ForAllItems", ()) does NOT false-trigger quantified logic UF
    qf_smt = to_smtlib2([lg.Atom("ForAllItems", ())], lg.Atom("ExistsCheck", ()))
    assert "(set-logic QF_UF)" in qf_smt

    # Collision counterexamples: `seen_ev_intake` (no event) vs `seen` (`event_id="intake"`),
    # `p_global` vs `p` (no event), underscore-ambiguous constants, and punctuation-only names
    c_amb1 = lg.Const("a_b", "Obj", concept_scope="c")
    c_amb2 = lg.Const("a", "Obj", concept_scope="b_c")
    c_punct1 = lg.Const("_", "Obj")
    c_punct2 = lg.Const("+", "Obj")
    collision_prems = [
        lg.Atom("seen_ev_intake", ()),
        lg.Not(lg.Atom("seen", (), event_id="intake")),
        lg.Atom("p_global", ()),
        lg.Not(lg.Atom("p", ())),
        lg.Atom("tag", (c_amb1,)),
        lg.Not(lg.Atom("tag", (c_amb2,))),
        lg.Atom("tag", (c_punct1,)),
        lg.Not(lg.Atom("tag", (c_punct2,))),
    ]
    assert lg.check_consistency(collision_prems).verdict.value in ("CONSISTENT", "SATISFIABLE")

    smt_coll = to_smtlib2(collision_prems, produce_unsat_cores=True)
    assert smt_coll.index("(set-option :produce-models true)") < smt_coll.index("(set-logic ")
    assert smt_coll.index("(set-option :produce-unsat-cores true)") < smt_coll.index("(set-logic ")
    decl_consts = re.findall(r"^\(declare-(?:const|fun|sort)\s+([^\s()]+)", smt_coll, flags=re.MULTILINE)
    assert len(decl_consts) == len(set(decl_consts)), f"Duplicate SMT declarations: {decl_consts}"

    tptp_coll = to_tptp_tff(collision_prems, lg.Atom("seen_ev_intake", ()))
    tptp_rule_names = re.findall(r"^tff\(([A-Za-z0-9_]+)\s*,", tptp_coll, flags=re.MULTILINE)
    tptp_typed_syms = re.findall(r"^tff\([A-Za-z0-9_]+\s*,\s*type\s*,\s*([A-Za-z0-9_]+)\s*:", tptp_coll, flags=re.MULTILINE)
    assert len(tptp_rule_names) == len(set(tptp_rule_names))
    assert len(tptp_typed_syms) == len(set(tptp_typed_syms))

    lean_coll = to_lean4_challenge(collision_prems, lg.Atom("seen_ev_intake", ()), namespace="AuditSuite", theorem_name="apple_organic")
    lean_decls = re.findall(r"^(?:axiom|theorem)\s+([^\s:(]+)", lean_coll, flags=re.MULTILINE)
    assert "opaque " not in lean_coll
    assert len(lean_decls) == len(set(lean_decls))
    assert "_" not in lean_decls
    assert "namespace LogosExport.Ns_AuditSuite" in lean_coll and "theorem thm_apple_organic" in lean_coll
    assert "Nonempty Sort_Obj" in lean_coll
    assert all(d.startswith(("Sort_", "instNonempty_", "c_", "P_", "thm_")) for d in lean_decls)

    # Reject Lean 4 identifier injection, trailing newline (`$`), command keywords, `*_by` clauses, and Prelude root namespaces
    for bad_ns, bad_thm in (
        ("Bad\naxiom boom : False\n--", "goal"),
        ("ValidName\n", "goal"),
        ("theorem", "goal"),
        ("match", "goal"),
        ("universe", "goal"),
        ("Audit", "set_option"),
        ("Nat", "add"),
        ("And", "left"),
        ("Audit", "notation"),
        ("Audit", "termination_by"),
        ("decreasing_by", "goal"),
        ("infix", "goal"),
        ("Audit", "macro_rules"),
        ("Audit", "example"),
        ("SameName", "SameName"),
        ("_", "goal"),
    ):
        with pytest.raises(ValueError):
            to_lean4_challenge([p_fact], goal, namespace=bad_ns, theorem_name=bad_thm)

    # Nullary propositional atoms are valid in `QF_LIA`, whereas integer temporal constraints reject real-only `QF_LRA`/`LRA`
    nullary_lia = to_smtlib2([lg.Atom("p0", ())], lg.Atom("p0", ()), logic="QF_LIA")
    assert "(set-logic QF_LIA)" in nullary_lia
    for real_only_logic in ("QF_LRA", "LRA"):
        with pytest.raises(ValueError):
            to_smtlib2(
                [lg.Atom("p0", ())],
                lg.Atom("p0", ()),
                temporal_constraints=[TemporalConstraint("e1", "<", "e2", "c1")],
                logic=real_only_logic,
            )

    # DIMACS CNF delimiter-collision counterexample: L0-consistent opposing ground atoms must NOT share a var!
    at_delim_1 = lg.Atom("p", (lg.Const("a:S@x", "S", concept_scope="y"),))
    at_delim_2 = lg.Atom("p", (lg.Const("a", "S", concept_scope="x,y"),))
    assert at_delim_1 != at_delim_2
    enc_sat = to_dimacs_cnf([at_delim_1, lg.Not(at_delim_2)])
    assert len(enc_sat.var_to_atom) == 2

    # Optional live Lean 4 CLI check when installed on host
    lean_bin = shutil.which("lean")
    if lean_bin:
        tmp_lean = REPO_ROOT / ".pytest_cache"
        tmp_lean.mkdir(exist_ok=True)
        lf = tmp_lean / "_smoke_check.lean"
        try:
            lf.write_text(lean_coll, encoding="utf-8")
            subprocess.run([lean_bin, str(lf)], check=True, capture_output=True, timeout=30)
        finally:
            lf.unlink(missing_ok=True)

    # Quantifiers rejected in propositional DIMACS; modals rejected across all classical bridges
    with pytest.raises(UnsupportedBridgeFragmentError):
        to_dimacs_cnf([p_univ], goal)

    modal_fm = lg.Says("alice", lg.Atom("p_a", ()))
    for exporter in (
        lambda: to_smtlib2([modal_fm], lg.Atom("p_a", ())),
        lambda: to_dimacs_cnf([modal_fm], lg.Atom("p_a", ())),
        lambda: to_tptp_tff([modal_fm], lg.Atom("p_a", ())),
        lambda: to_lean4_challenge([modal_fm], lg.Atom("p_a", ())),
    ):
        with pytest.raises(UnsupportedBridgeFragmentError):
            exporter()


def test_hybrid_temporal_modal_guards_and_independent_cross_check(monkeypatch):
    """Verifies temporal+modal orthogonality, upfront conclusion validation, and strict independence in cross-check."""
    import logos_engine.solver_bridge as sb

    a = lg.Atom("p", ())
    modal_prem = lg.Says("alice", a)

    # 1. Contradictory temporal cycle + modal formula -> INCONSISTENT via `logos_invariants`
    bad_cycle = [
        TemporalConstraint("t1", "<", "t2", "c1"),
        TemporalConstraint("t2", "<", "t1", "c2"),
    ]
    hyb_cyc = check_entailment_hybrid([modal_prem], modal_prem, temporal_constraints=bad_cycle)
    assert hyb_cyc.verdict == lg.QueryVerdict.INCONSISTENT
    assert hyb_cyc.resolved_by == "logos_invariants"

    # 2. Satisfiable temporal constraint + decisive L0 verdict (`p |= p` or `Says(a,p) |= Says(a,p)`) -> preserves L0 verdict!
    sat_tc = [TemporalConstraint("t1", "<", "t2", "c1")]
    hyb_sat_fol = check_entailment_hybrid([a], a, temporal_constraints=sat_tc, allow_subprocess=False)
    assert hyb_sat_fol.verdict == lg.QueryVerdict.ENTAILED and hyb_sat_fol.resolved_by == "logos_l0"

    hyb_sat_mod = check_entailment_hybrid([modal_prem], modal_prem, temporal_constraints=sat_tc, allow_subprocess=False)
    assert hyb_sat_mod.verdict == lg.QueryVerdict.ENTAILED and hyb_sat_mod.resolved_by == "logos_l0"

    # 3. Differential `cross_check_entailment_with_smt` must NOT substitute Logos premise witness when external premise check returns `unknown`!
    call_idx = {"n": 0}

    def _stub_unknown_then_unsat(smt_txt: str, **kwargs):
        call_idx["n"] += 1
        # 1st call: premise consistency `Gamma` -> `unknown`; 2nd call (if reached via witness bug): `Gamma & ~phi` -> `unsat`
        if call_idx["n"] == 1:
            return sb.ExternalSMTReceipt("stub-smt", "unknown", "1" * 64, 0.1, detail="solver_unknown")
        return sb.ExternalSMTReceipt("stub-smt", "unsat", "2" * 64, 0.1)

    monkeypatch.setattr(sb, "solve_smtlib2_text", _stub_unknown_then_unsat)
    cc_indep = cross_check_entailment_with_smt([a], a, backend="auto")
    assert cc_indep.logos_verdict == lg.QueryVerdict.ENTAILED
    assert cc_indep.external_verdict == lg.QueryVerdict.UNDETERMINED
    assert cc_indep.status == "EXTERNAL_UNAVAILABLE_OR_UNKNOWN"

    # Also verify non-zero CLI exit code is never trusted even if stdout starts with `unsat`, and version tag strips `-build`
    assert sb._extract_safe_version("Z3 version 4.13.0 - 64 bit (4.13.0-privatebuild)") == "4.13.0"
    monkeypatch.undo()
    monkeypatch.setattr(shutil, "which", lambda exe: "/usr/bin/z3" if exe == "z3" else None)
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *a, **kw: subprocess.CompletedProcess(a[0], returncode=1, stdout="unsat\nfatal\n", stderr="err"),
    )
    bad_cli_rec = solve_smtlib2_text("(check-sat)\n", backend="z3-cli", allow_subprocess=True)
    assert bad_cli_rec.raw_status == "error"

    # Also verify `allow_subprocess=False` never cold-imports `z3` if not already in `sys.modules`
    saved_z3 = sys.modules.pop("z3", None)
    try:
        pr_cold = probe_external_solvers(allow_subprocess=False)
        assert pr_cold["z3_python"]["available"] is False and "z3" not in sys.modules
    finally:
        if saved_z3 is not None:
            sys.modules["z3"] = saved_z3

    # 4. `evaluate_entailment_with_smt` validates `conclusion` up front even if `premises` are inconsistent
    with pytest.raises(UnsupportedBridgeFragmentError):
        evaluate_entailment_with_smt([a, lg.Not(a)], modal_prem)

    # 5. `logos_export_formal` rejects `temporal_constraints` when `target_format` is not `smtlib2`
    a_dict = formula_to_dict(a)
    for non_smt_fmt in ("dimacs", "tptp", "lean4"):
        with pytest.raises(UnsupportedBridgeFragmentError):
            dispatch_tool_call(
                "logos_export_formal",
                {
                    "target_format": non_smt_fmt,
                    "premises": [a_dict],
                    "conclusion": a_dict,
                    "temporal_constraints": [{"left_event": "e1", "kind": "<", "right_event": "e2"}],
                },
            )


def test_mcp_hardened_framing_protocols_batches_and_zero_host_fs(monkeypatch):
    """Verifies 4 MCP protocols, session-gated batches, all 10 tools with zero subprocesses/PATH scans, and deadlines."""
    import logos_engine.solver_bridge as sb

    # 1. Static AST check: zero HERMES_* coupling across all logos_engine/*.py
    for py_file in (REPO_ROOT / "logos_engine").glob("*.py"):
        src = py_file.read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                assert "HERMES_" not in node.value, f"Host coupling found in {py_file.name}: {node.value}"

    # 2. Protocol negotiation across all 4 supported revisions, incomplete init rejection, and `server/discover`
    assert SUPPORTED_PROTOCOLS == ("2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25")
    client_meta = {"capabilities": {}, "clientInfo": {"name": "audit-client", "version": "1.0.0"}}
    for proto in SUPPORTED_PROTOCOLS:
        sess = MCPSessionState()
        resp = handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": proto, **client_meta}},
            session=sess,
        )
        assert isinstance(resp, dict) and resp["result"]["protocolVersion"] == proto
        assert sess.negotiated_protocol == proto
        # Before `notifications/initialized`, operational `tools/list` must be rejected and duplicate `initialize` rejected!
        premature = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 90, "method": "tools/list"}, session=sess)
        assert isinstance(premature, dict) and premature["error"]["code"] == -32002
        dup_init = handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": 91, "method": "initialize", "params": {"protocolVersion": proto, **client_meta}},
            session=sess,
        )
        assert isinstance(dup_init, dict) and dup_init["error"]["code"] == -32600
        assert handle_jsonrpc_message({"jsonrpc": "2.0", "method": "notifications/initialized"}, session=sess) is None
        assert sess.initialized_notified is True
        ready_list = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 92, "method": "tools/list"}, session=sess)
        assert isinstance(ready_list, dict) and len(ready_list["result"]["tools"]) == 14

    fb = handle_jsonrpc_message(
        {"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {"protocolVersion": "1999-01-01", **client_meta}}
    )
    assert isinstance(fb, dict) and fb["result"]["protocolVersion"] == DEFAULT_PROTOCOL_VERSION

    # Incomplete `initialize` (missing `capabilities` / `clientInfo`) and `id: null` rejected
    inc_init = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 22, "method": "initialize", "params": {"protocolVersion": "2025-11-25"}})
    assert isinstance(inc_init, dict) and inc_init["error"]["code"] == -32602
    null_id = handle_jsonrpc_message({"jsonrpc": "2.0", "id": None, "method": "ping"})
    assert isinstance(null_id, dict) and null_id["error"]["code"] == -32600

    disc = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 3, "method": "server/discover"})
    assert isinstance(disc, dict) and disc["result"]["supportedVersions"] == list(SUPPORTED_PROTOCOLS)

    # Calling `handle_jsonrpc_message` with `session=None` (default) also enforces session initialization & batch gating!
    default_uninit = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 31, "method": "tools/list"})
    assert isinstance(default_uninit, dict) and default_uninit["error"]["code"] == -32002
    default_batch_uninit = handle_jsonrpc_message([{"jsonrpc": "2.0", "id": 32, "method": "ping"}])
    assert isinstance(default_batch_uninit, dict) and default_batch_uninit["error"]["code"] == -32002

    # 3. Protocol-gated JSON-RPC 2.0 batching (`2025-03-26` only; `2024-11-05`, `2025-06-18`, `2025-11-25` & batched `initialize` rejected!)
    sess_0326 = MCPSessionState(negotiated_protocol="2025-03-26", initialized_notified=True)
    batch_resp = handle_jsonrpc_message(
        [
            {"jsonrpc": "2.0", "id": 10, "method": "ping"},
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 11, "method": "tools/list"},
        ],
        session=sess_0326,
    )
    assert isinstance(batch_resp, list) and [r["id"] for r in batch_resp] == [10, 11]

    batched_init = handle_jsonrpc_message(
        [{"jsonrpc": "2.0", "id": 12, "method": "initialize", "params": {"protocolVersion": "2025-03-26", **client_meta}}],
        session=sess_0326,
    )
    assert isinstance(batched_init, list) and batched_init[0]["error"]["code"] == -32600

    uninit_batch = handle_jsonrpc_message([{"jsonrpc": "2.0", "id": 13, "method": "ping"}], session=MCPSessionState())
    assert isinstance(uninit_batch, dict) and uninit_batch["error"]["code"] == -32002

    for non_batch_proto in ("2024-11-05", "2025-06-18", "2025-11-25"):
        sess_nb = MCPSessionState(negotiated_protocol=non_batch_proto, initialized_notified=True)
        nb_batch = handle_jsonrpc_message([{"jsonrpc": "2.0", "id": 10, "method": "ping"}], session=sess_nb)
        assert isinstance(nb_batch, dict) and nb_batch["error"]["code"] == -32600

    empty_batch = handle_jsonrpc_message([])
    assert isinstance(empty_batch, dict) and empty_batch["error"]["code"] == -32600

    # 4. Exercise ALL 10 advertised MCP tools while forbidding `subprocess.run` and `shutil.which`!
    def _forbid_host_exec(*args, **kwargs):
        raise AssertionError("MCP tool attempted host PATH lookup or subprocess execution!")

    monkeypatch.setattr(sb.shutil, "which", _forbid_host_exec)
    monkeypatch.setattr(sb.subprocess, "run", _forbid_host_exec)

    assert len(TOOLS_CATALOG) == 14
    p_dict = formula_to_dict(lg.Implies(lg.Atom("p", ()), lg.Atom("q", ())))
    a_dict = formula_to_dict(lg.Atom("p", ()))
    q_dict = formula_to_dict(lg.Atom("q", ()))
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
    mini_ns = {"eg": "https://example.org/x", "lei": "http://standards.iso.org/iso/17442", "u": "http://www.xbrl.org/2003/iso4217"}
    mini_dims = {"entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2026-01-01T00:00:00", "unit": "u:EUR"}
    all_10_valid = [
        ("logos_doctor", {}),
        ("logos_check_entailment", {"premises": [p_dict, a_dict], "conclusion": q_dict}),
        ("logos_check_consistency", {"premises": [a_dict]}),
        ("logos_check_purification", {"source_formulas": [a_dict], "purified_formulas": [a_dict]}),
        ("logos_compare_formalizations", {"candidate_a": [a_dict], "candidate_b": [a_dict]}),
        ("logos_lint_clauses", {"clauses": [{"clause_id": "C1", "text": "Clause text."}]}),
        ("logos_verify_proposal", {"proposal": valid_proposal}),
        ("logos_export_formal", {"target_format": "smtlib2", "premises": [a_dict], "conclusion": a_dict}),
        ("logos_solve_hybrid", {"premises": [p_dict, a_dict], "conclusion": q_dict}),
        ("logos_cross_check_smt", {"premises": [p_dict, a_dict], "conclusion": q_dict}),
        (
            "logos_audit_xbrl_json",
            {
                "report_doc": {
                    "documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": mini_ns},
                    "facts": {
                        "f1": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:A", **mini_dims}},
                        "ft": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:T", **mini_dims}},
                    },
                },
                "rule_manifest": {
                    "manifest_id": "m",
                    "version": "1",
                    "rounding_mode": "round_to_nearest",
                    "namespaces": mini_ns,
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
    assert {k for k, _ in all_10_valid} == {t["name"] for t in TOOLS_CATALOG}
    sess_ready = MCPSessionState(negotiated_protocol="2025-11-25", initialized_notified=True)
    for tname, targs in all_10_valid:
        out_r = handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": 50, "method": "tools/call", "params": {"name": tname, "arguments": targs}},
            session=sess_ready,
        )
        assert isinstance(out_r, dict) and out_r["result"]["isError"] is False, f"Failed tool {tname}: {out_r}"
        if tname == "logos_verify_proposal":
            assert out_r["result"]["structuredContent"]["gate_status"] == "VERIFIED_CLEAN"
            assert out_r["result"]["structuredContent"]["final_verdict"] == "CONFLICT_LITERAL"

    # Verify non-conservative purification (`∃x -> ∀x` AND `[p] -> [p, q]` under default conjunction semantics) is caught via MCP!
    vx = lg.Var("x", "S")
    ex_d = formula_to_dict(lg.Exists("x", "S", lg.Atom("w", (vx,))))
    fa_d = formula_to_dict(lg.ForAll("x", "S", lg.Atom("w", (vx,))))
    pur_bad = dispatch_tool_call("logos_check_purification", {"source_formulas": [ex_d], "purified_formulas": [fa_d]})
    assert pur_bad["conservative"] is False and pur_bad["countermodel"] is not None

    pur_added_q = dispatch_tool_call(
        "logos_check_purification",
        {"source_formulas": [a_dict], "purified_formulas": [a_dict, q_dict]},
    )
    assert pur_added_q["conservative"] is False and pur_added_q["list_semantics"] == "conjunction"

    pur_disj_ok = dispatch_tool_call(
        "logos_check_purification",
        {"source_formulas": [a_dict], "purified_formulas": [a_dict, q_dict], "list_semantics": "disjunction_readings"},
    )
    assert pur_disj_ok["conservative"] is True

    # Empty purified list still validates joint signature consistency of `source_formulas`, and 64-atom conjunction stays balanced!
    with pytest.raises(ASTValidationError):
        dispatch_tool_call(
            "logos_check_purification",
            {
                "source_formulas": [
                    {"op": "atom", "predicate": "same_pred", "args": []},
                    {"op": "atom", "predicate": "same_pred", "args": [{"kind": "const", "name": "a", "sort": "S"}]},
                ],
                "purified_formulas": [],
            },
        )
    atoms_64 = [{"op": "atom", "predicate": f"p_{i}", "args": []} for i in range(64)]
    pur_64 = dispatch_tool_call("logos_check_purification", {"source_formulas": atoms_64, "purified_formulas": atoms_64})
    assert pur_64["conservative"] is True

    # Source prose `1e300` inside `text_v1` must NOT be mistaken for a ledger Decimal overflow,
    # whereas an out-of-bounds ledger Decimal (`1e999999`) is rejected cleanly by `invariants.to_exact_decimal`!
    prose_prop = {
        **valid_proposal,
        "text_v1": "1e300",
        "v1_spans": ["1e300"],
    }
    prose_ok = dispatch_tool_call("logos_verify_proposal", {"proposal": prose_prop})
    assert prose_ok["gate_status"] == "VERIFIED_CLEAN"

    from decimal import Decimal
    from logos_engine.invariants import exact_decimal_context
    from logos_engine.json_ast import countermodel_from_dict, strict_json_loads
    from logos_engine.mcp_server import MAX_MCP_FRAME_BYTES, _read_next_frame

    normal_dec_prop = dispatch_tool_call(
        "logos_verify_proposal",
        {
            "proposal": {
                **valid_proposal,
                "conservation_ledgers": [
                    {"ledger_id": "L1", "unit": "u", "total_bound": 10, "bound_source_id": "b0", "parts": [{"name": "p", "value": 5, "claim_id": "c0"}]}
                ],
            }
        },
    )
    assert normal_dec_prop["gate_status"] == "VERIFIED_CLEAN"

    huge_dec_prop = dispatch_tool_call(
        "logos_verify_proposal",
        {
            "proposal": {
                **valid_proposal,
                "conservation_ledgers": [
                    {"ledger_id": "L1", "unit": "u", "total_bound": Decimal("1e5000"), "bound_source_id": "b0", "parts": [{"name": "p", "value": 5, "claim_id": "c0"}]}
                ],
            }
        },
    )
    assert huge_dec_prop["gate_status"] == "REJECTED_INVALID_CONSERVATION_SPEC"
    assert huge_dec_prop["final_verdict"] == "ABSTAIN_INVALID_PROPOSAL"

    with pytest.raises(ASTValidationError):
        strict_json_loads("1" * 513)
    with pytest.raises(ValueError):
        with exact_decimal_context([Decimal("1e4097")]):
            pass

    # Empty `source_formulas` entails logical tautology `P -> P`, while contingent `P` is non-conservative with countermodel!
    taut_pp = formula_to_dict(lg.Implies(lg.Atom("p", ()), lg.Atom("p", ())))
    pur_taut = dispatch_tool_call("logos_check_purification", {"source_formulas": [], "purified_formulas": [taut_pp]})
    assert pur_taut["conservative"] is True and pur_taut["countermodel"] is None
    pur_cont = dispatch_tool_call("logos_check_purification", {"source_formulas": [], "purified_formulas": [a_dict]})
    assert pur_cont["conservative"] is False and pur_cont["countermodel"] is not None

    # 256-char legal sort name yields a witness that replays cleanly through `countermodel_from_dict`!
    sort_256 = "S" * 256
    ex_256 = formula_to_dict(lg.Exists("x", sort_256, lg.Atom("p", (lg.Var("x", sort_256),))))
    cons_256 = dispatch_tool_call("logos_check_consistency", {"premises": [ex_256]})
    assert cons_256["verdict"] == "CONSISTENT" and cons_256["model_witness"] is not None
    replayed_cm = countermodel_from_dict(cons_256["model_witness"])
    assert sort_256 in replayed_cm.domains

    # 4,096-row schedule with unit values passes exact Decimal lint cleanly (carry is log10(N), not N)!
    lint_4096 = dispatch_tool_call(
        "logos_lint_clauses",
        {
            "clauses": [{"clause_id": "C1", "text": "ok"}],
            "schedules": [{"table_id": "T4096", "declared_total": "4096", "rows": [[f"r{i}", "1"] for i in range(4096)]}],
        },
    )
    assert lint_4096["is_clean"] is True

    # Shared 512-node AST budget across multi-field MCP calls & N-ary `and.items` internal connector accounting!
    atoms_512 = [{"op": "atom", "predicate": f"p_{i}", "args": []} for i in range(512)]
    with pytest.raises(ASTValidationError):
        dispatch_tool_call("logos_export_formal", {"target_format": "smtlib2", "premises": atoms_512, "conclusion": a_dict})
    with pytest.raises(ASTValidationError):
        lg.json_ast.formula_from_dict({"op": "and", "items": atoms_512[:257]})

    # Linear O(K) minimal conservation witness over 3,900 distinct claim IDs executes in milliseconds (no quadratic sum)!
    lin_led_prop = dispatch_tool_call(
        "logos_verify_proposal",
        {
            "proposal": {
                **valid_proposal,
                "conservation_ledgers": [
                    {
                        "ledger_id": "L_lin",
                        "unit": "u",
                        "total_bound": 3899,
                        "bound_source_id": "b0",
                        "parts": [{"name": "p", "value": 1, "claim_id": f"c_{i}"} for i in range(3900)],
                    }
                ],
            }
        },
    )
    assert lin_led_prop["final_verdict"] == "CONFLICT_LITERAL"
    assert len(lin_led_prop["conservation_ledger_details"][0]["minimal_witness_ids"]) == 3901

    # Verify oversized JSON-RPC batch (> 64 notifications) is rejected up front
    sess_batch = MCPSessionState(negotiated_protocol="2025-03-26", initialized_notified=True)
    huge_notif_batch = [{"jsonrpc": "2.0", "method": "notifications/ping"} for _ in range(70)]
    batch_err = handle_jsonrpc_message(huge_notif_batch, session=sess_batch)
    assert isinstance(batch_err, dict) and batch_err["error"]["code"] == -32600

    # Disallowed `corpus_manifest`, unsupported `anchored-v1` in MCP, CLI backends in MCP, & bad scalar/Decimal/ident budgets
    for tool_n, bad_args in (
        ("logos_verify_proposal", {"proposal": {}, "corpus_manifest": "/etc/passwd"}),
        ("logos_verify_proposal", {"proposal": {}, "audit_profile": "anchored-v1"}),
        ("logos_solve_hybrid", {"premises": [a_dict], "conclusion": a_dict, "backend": "z3-cli"}),
        ("logos_check_entailment", {"premises": None, "conclusion": a_dict}),
        ("logos_check_entailment", {"premises": [{"op": "atom", "predicate": "p" * 300, "args": []}], "conclusion": a_dict}),
        ("logos_check_entailment", {"premises": [a_dict], "conclusion": a_dict, "allow_infinite_model": "false"}),
        ("logos_cross_check_smt", {"premises": [a_dict], "conclusion": a_dict, "timeout_ms": True}),
        ("logos_doctor", {"unexpected": 1}),
        ("logos_lint_clauses", {"clauses": [{"clause_id": 123, "text": "ok"}]}),
        (
            "logos_lint_clauses",
            {
                "clauses": [{"clause_id": "C1", "text": "ok"}],
                "schedules": [{"table_id": "T1", "declared_total": "1e999999", "rows": [["r1", "1"]]}],
            },
        ),
    ):
        err_r = handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": 99, "method": "tools/call", "params": {"name": tool_n, "arguments": bad_args}},
            session=sess_ready,
        )
        assert isinstance(err_r, dict) and err_r["result"]["isError"] is True

    # 5. Multi-header LSP framing, pre-init guard in `serve_stdio`, truncated frames, oversized drain truncation, and zero background thread leaks
    threads_before = threading.active_count()
    uninit_req = json.dumps({"jsonrpc": "2.0", "id": 5, "method": "tools/list"}).encode("utf-8") + b"\n"
    uninit_out = io.BytesIO()
    assert serve_stdio(io.BytesIO(uninit_req), uninit_out) == 0
    assert json.loads(uninit_out.getvalue().decode("utf-8"))["error"]["code"] == -32002

    init_obj = {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", **client_meta}}
    init_b = json.dumps(init_obj).encode("utf-8")
    multi_hdr = (
        f"3gpp-test: 1\r\ntraceparent: 00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01\r\nContent-Length: {len(init_b)}\r\n\r\n".encode("ascii")
        + init_b
    )
    lsp_out = io.BytesIO()
    assert serve_stdio(io.BytesIO(multi_hdr), lsp_out) == 0
    assert lsp_out.getvalue().startswith(b"Content-Length:") and b"-32700" not in lsp_out.getvalue()

    # Exact 10 MiB JSONL payload (+ `\n`) succeeds symmetrically, whereas leading whitespace (even before bare `\r`) pushing raw line body > 10 MiB fails!
    exact_10m_body = b'{"x":"' + (b"a" * (MAX_MCP_FRAME_BYTES - 8)) + b'"}'
    assert len(exact_10m_body) == MAX_MCP_FRAME_BYTES
    rb_ok, f_err_ok, mode_ok, _ = _read_next_frame(io.BytesIO(exact_10m_body + b"\n"))
    assert f_err_ok is None and mode_ok == "jsonl" and len(rb_ok) == MAX_MCP_FRAME_BYTES
    _, f_err_ws, _, _ = _read_next_frame(io.BytesIO(b" " + exact_10m_body + b"\n"))
    assert f_err_ws is not None and f_err_ws[0] == -32600
    _, f_err_cr_ws, _, _ = _read_next_frame(io.BytesIO(b" " * 10 + b"\r" + exact_10m_body + b"\n"))
    assert f_err_cr_ws is not None and f_err_cr_ws[0] == -32600

    # Non-JSON non-header garbage line (`hello\n`) emits a single JSONL `-32700` error and preserves the next valid JSONL frame!
    garb_in = io.BytesIO(b"hello\n" + init_b + b"\n")
    garb_out = io.BytesIO()
    assert serve_stdio(garb_in, garb_out) == 0
    garb_lines = [json.loads(ln.decode("utf-8")) for ln in garb_out.getvalue().splitlines() if ln.strip()]
    assert len(garb_lines) == 2 and garb_lines[0]["error"]["code"] == -32700 and "result" in garb_lines[1]

    # Infinite-only dense linear order premises yield `ENTAILED` without emitting a finite-only `logos-proof/v1` certificate (`verified=False`)!
    vx_t, vy_t, vz_t = lg.Var("x", "T"), lg.Var("y", "T"), lg.Var("z", "T")
    irrefl_t = lg.ForAll("x", "T", lg.Not(lg.Atom("lt", (vx_t, vx_t))))
    trans_t = lg.ForAll("x", "T", lg.ForAll("y", "T", lg.ForAll("z", "T", lg.Implies(lg.And(lg.Atom("lt", (vx_t, vy_t)), lg.Atom("lt", (vy_t, vz_t))), lg.Atom("lt", (vx_t, vz_t))))))
    serial_t = lg.ForAll("x", "T", lg.Exists("y", "T", lg.Atom("lt", (vx_t, vy_t))))
    inf_ent = dispatch_tool_call(
        "logos_check_entailment",
        {"premises": [formula_to_dict(f) for f in (irrefl_t, trans_t, serial_t)], "conclusion": formula_to_dict(irrefl_t), "allow_infinite_model": True},
    )
    assert inf_ent["verdict"] == "ENTAILED"
    assert inf_ent["proof_certificate_present"] is False and inf_ent["proof_certificate_verified"] is None

    # Deeply nested quantifiers over a 2-element finite domain (`2^18 = 262,144 > 200,000` evaluations) deterministically exhaust `MAX_MODEL_EVAL_STEPS` -> `UNDETERMINED`!
    c1_e, c2_e = lg.Const("e1", "E"), lg.Const("e2", "E")
    p_true = lg.Atom("p_true", ())
    seed_fms = [formula_to_dict(lg.Atom("seed", (c1_e,))), formula_to_dict(lg.Atom("seed", (c2_e,))), formula_to_dict(p_true)]
    deep_q: lg.Formula = p_true
    for qi in range(18):
        deep_q = lg.ForAll(f"x{qi}", "E", deep_q)
    bounded_eval_res = dispatch_tool_call("logos_check_consistency", {"premises": [*seed_fms, formula_to_dict(deep_q)]})
    assert bounded_eval_res["verdict"] == "UNDETERMINED"
    pur_undet = dispatch_tool_call(
        "logos_check_purification",
        {"source_formulas": [*seed_fms, formula_to_dict(deep_q)], "purified_formulas": [formula_to_dict(lg.Atom("other_goal", ()))]},
    )
    assert pur_undet["conservative"] is False and "UNDETERMINED" in pur_undet["reason"]

    # External audit P1-01 (stdlib lexer), P1-02 (VT/FF & header colon whitespace), P1-03 (unsat reading in disjunction_readings),
    # P2-01 (asymmetric depth-32 `and.items`), P2-02 (implicit list-fold connector node budget), & ordinary model constant 256-char cap
    assert _is_valid_single_query_smt2("(set-logic QF_UF)\n(|check-sat|)\n") is False
    assert _is_valid_single_query_smt2("(set-logic QF_UF)\n(check-sat\u00a0)\n") is False
    assert _is_valid_single_query_smt2("(set-logic QF_UF)\n(declare-const |check-sat| Bool)\n(assert |check-sat|)\n(check-sat)\n") is True

    ping5 = b'{"jsonrpc":"2.0","method":"ping","id":5}'
    ping6 = b'{"jsonrpc":"2.0","method":"ping","id":6}'
    for bad_ws in (b"\x0b", b"\x0c"):
        for body_bad in (bad_ws + ping5, ping5 + bad_ws):
            jl_buf = io.BytesIO()
            assert serve_stdio(io.BytesIO(body_bad + b"\n" + ping6 + b"\n"), jl_buf) == 0
            jl_msgs = [json.loads(ln.decode("utf-8")) for ln in jl_buf.getvalue().splitlines() if ln.strip()]
            assert jl_msgs[0]["error"]["code"] == -32700 and jl_msgs[1]["id"] == 6 and jl_msgs[1]["result"] == {}

            cl_buf = io.BytesIO()
            cl_in = f"Content-Length: {len(body_bad)}\r\n\r\n".encode("ascii") + body_bad + ping6 + b"\n"
            assert serve_stdio(io.BytesIO(cl_in), cl_buf) == 0
            assert b'"code":-32700' in cl_buf.getvalue() and b'"id":6,"result":{}' in cl_buf.getvalue()

    sp_hdr_buf = io.BytesIO()
    sp_hdr_in = f"X-Note: a\r\nContent-Length : {len(ping5)}\r\n\r\n".encode("ascii") + ping5
    assert serve_stdio(io.BytesIO(sp_hdr_in), sp_hdr_buf) == 1
    assert b"-32700" in sp_hdr_buf.getvalue()

    p_atom, q_atom = lg.Atom("P", ()), lg.Atom("Q", ())
    p_d, q_d = formula_to_dict(p_atom), formula_to_dict(q_atom)
    d_unsat = formula_to_dict(lg.And(p_atom, lg.Not(p_atom)))
    d_or_q = formula_to_dict(lg.Or(lg.And(p_atom, lg.Not(p_atom)), q_atom))
    for eq_src in ([q_d], [d_unsat, q_d], [d_or_q]):
        pur_eq = dispatch_tool_call("logos_check_purification", {"source_formulas": eq_src, "purified_formulas": [q_d], "list_semantics": "disjunction_readings"})
        assert pur_eq["conservative"] is True
    pur_all_unsat = dispatch_tool_call("logos_check_purification", {"source_formulas": [d_unsat], "purified_formulas": [q_d], "list_semantics": "disjunction_readings"})
    assert pur_all_unsat["conservative"] is False and "INCONSISTENT" in pur_all_unsat["reason"]

    n31_d: dict = p_d
    for _ in range(31):
        n31_d = {"op": "not", "sub": n31_d}
    n32_d = {"op": "not", "sub": n31_d}
    assert formula_from_dict({"op": "and", "items": [n31_d, p_d, p_d]}) == formula_from_dict(
        {"op": "and", "left": n31_d, "right": {"op": "and", "left": p_d, "right": p_d}}
    )
    with pytest.raises(ASTValidationError):
        formula_from_dict({"op": "and", "items": [n32_d, p_d, p_d]})

    pad_exact_508 = {"op": "not", "sub": {"op": "and", "items": [p_d] * 254}}
    pad_exact_509 = {"op": "or", "left": p_d, "right": {"op": "and", "items": [p_d] * 254}}
    pad_exact_510 = {"op": "not", "sub": {"op": "and", "items": [p_d] * 255}}
    for sem_mode in ("conjunction", "disjunction_readings"):
        ok_512 = dispatch_tool_call("logos_check_purification", {"source_formulas": [p_d], "purified_formulas": [p_d, pad_exact_509], "list_semantics": sem_mode})
        assert ok_512["conservative"] is True
        with pytest.raises(ASTValidationError):
            dispatch_tool_call("logos_check_purification", {"source_formulas": [p_d], "purified_formulas": [p_d, pad_exact_510], "list_semantics": sem_mode})

    cmp_512 = dispatch_tool_call("logos_compare_formalizations", {"candidate_a": [p_d], "candidate_b": [p_d] * 256})
    assert cmp_512["verdict"] == "SEMANTICALLY_EQUIVALENT_UNDER_GAMMA" and cmp_512["difference_scenarios"] == []
    with pytest.raises(ASTValidationError):
        dispatch_tool_call("logos_compare_formalizations", {"candidate_a": [p_d, p_d], "candidate_b": [p_d, pad_exact_508]})
    with pytest.raises(ASTValidationError):
        dispatch_tool_call("logos_compare_formalizations", {"candidate_a": [p_d], "candidate_b": [p_d] * 257})
    assert lg.compare_formalizations([p_atom], [p_atom] * 257).verdict == "REJECTED_INVALID_AST"
    assert lg.compare_formalizations([lg.Atom("u" * 257, ())], [lg.Atom("u" * 257, ())]).verdict == "REJECTED_INVALID_AST"

    cm_base = lg.check_consistency([lg.Exists("x", "S", lg.Atom("u", (lg.Var("x", "S"),)))]).countermodel
    assert cm_base is not None
    cm_dict_bad = countermodel_to_dict(cm_base)
    cm_dict_bad["domains"]["S"] = [{"kind": "const", "name": "v" * 257, "sort": "S"}]
    with pytest.raises(ASTValidationError):
        countermodel_from_dict(cm_dict_bad)

    # Re-audit R1 (full-input countermodel vocabulary & replay), R2 (purification implicit fold depth 32/33), & R3 (256-char model channel caps)
    for foreign_fm in (
        lg.Atom("R", (lg.Const("c", "S"),)),
        lg.Says("Desk", p_atom),
        lg.Knows("Desk", p_atom),
    ):
        for src_seq in ([p_atom, foreign_fm], [foreign_fm, p_atom], [lg.Or(p_atom, foreign_fm)]):
            r1_res = dispatch_tool_call(
                "logos_check_purification",
                {
                    "source_formulas": [formula_to_dict(f) for f in src_seq],
                    "purified_formulas": [q_d],
                    "list_semantics": "disjunction_readings",
                },
            )
            assert r1_res["conservative"] is False and r1_res["countermodel"] is not None
            r1_cm = countermodel_from_dict(r1_res["countermodel"])
            assert lg.verify_countermodel_well_formed(r1_cm, formulas=[*src_seq, q_atom]) == (True, "OK")
            assert any(eval_in_model(r1_cm, r1_cm.root_world, sf, strict_vocabulary=True) for sf in src_seq) is True
            assert eval_in_model(r1_cm, r1_cm.root_world, q_atom, strict_vocabulary=True) is False

    # Shared-sort universal quantifier + extra foreign constant fallback in R1
    fa_u = lg.ForAll("x", "S", lg.Atom("U", (lg.Var("x", "S"),)))
    rc_s = lg.Atom("R", (lg.Const("c_new", "S"),))
    r1_sh = dispatch_tool_call(
        "logos_check_purification",
        {
            "source_formulas": [formula_to_dict(fa_u), formula_to_dict(rc_s)],
            "purified_formulas": [q_d],
            "list_semantics": "disjunction_readings",
        },
    )
    assert r1_sh["conservative"] is False and r1_sh["countermodel"] is not None
    r1_sh_cm = countermodel_from_dict(r1_sh["countermodel"])
    assert lg.verify_countermodel_well_formed(r1_sh_cm, formulas=[fa_u, rc_s, q_atom]) == (True, "OK")
    assert any(eval_in_model(r1_sh_cm, r1_sh_cm.root_world, sf, strict_vocabulary=True) for sf in (fa_u, rc_s)) is True
    assert eval_in_model(r1_sh_cm, r1_sh_cm.root_world, q_atom, strict_vocabulary=True) is False

    # R2: implicit purification list fold matches explicit And/Or at normalized depth 32 (accept) and depth 33 (reject)
    for sem_mode, op_k in (("conjunction", "and"), ("disjunction_readings", "or")):
        exp_32 = {"op": op_k, "left": n31_d, "right": p_d}
        assert (
            dispatch_tool_call("logos_check_purification", {"source_formulas": [p_d], "purified_formulas": [n31_d, p_d], "list_semantics": sem_mode})["conservative"]
            == dispatch_tool_call("logos_check_purification", {"source_formulas": [p_d], "purified_formulas": [exp_32], "list_semantics": sem_mode})["conservative"]
        )
        assert (
            dispatch_tool_call("logos_check_purification", {"source_formulas": [n31_d, p_d], "purified_formulas": [p_d], "list_semantics": sem_mode})["conservative"]
            == dispatch_tool_call("logos_check_purification", {"source_formulas": [exp_32], "purified_formulas": [p_d], "list_semantics": sem_mode})["conservative"]
        )
        with pytest.raises(ASTValidationError):
            dispatch_tool_call("logos_check_purification", {"source_formulas": [p_d], "purified_formulas": [n32_d, p_d], "list_semantics": sem_mode})
        with pytest.raises(ASTValidationError):
            dispatch_tool_call("logos_check_purification", {"source_formulas": [n32_d, p_d], "purified_formulas": [p_d], "list_semantics": sem_mode})

    # R3: speaker, speaker_event, and epistemic_agent channel names enforce 256-char cap identically in `countermodel_from_dict`
    w0_base = cm_base.root_world
    for ch_len, should_pass in ((256, True), (257, False)):
        ch_id = "字" * ch_len
        for mut_fn in (
            lambda d, k=ch_id: d.update({"speaker_edges": [{"speaker": k, "event_id": None, "edges": [[w0_base, w0_base]]}]}),
            lambda d, k=ch_id: d.update({"speaker_edges": [{"speaker": "desk", "event_id": k, "edges": [[w0_base, w0_base]]}]}),
            lambda d, k=ch_id: d.update({"agent_epistemic_edges": {k: [[w0_base, w0_base]]}}),
        ):
            d_cand = countermodel_to_dict(cm_base)
            mut_fn(d_cand)
            if should_pass:
                assert countermodel_from_dict(d_cand) is not None
            else:
                with pytest.raises(ASTValidationError):
                    countermodel_from_dict(d_cand)

    trunc_in = io.BytesIO(b"Content-Length: 100\r\n\r\n{\"jsonrpc\":")
    trunc_out = io.BytesIO()
    assert serve_stdio(trunc_in, trunc_out) == 1
    assert trunc_out.getvalue().startswith(b"Content-Length:") and b"-32700" in trunc_out.getvalue()

    # Truncated oversized LSP body (between 10 MiB and 64 MiB) must terminate fatally (`rc == 1`) rather than misaligning stream!
    trunc_over_in = io.BytesIO(b"Content-Length: 12000000\r\n\r\nshort")
    trunc_over_out = io.BytesIO()
    assert serve_stdio(trunc_over_in, trunc_over_out) == 1
    assert b"Truncated oversized Content-Length body" in trunc_over_out.getvalue()

    dup_in = io.BytesIO(f"Content-Length: {len(init_b)}\r\nContent-Length: {len(init_b)}\r\n\r\n".encode("ascii") + init_b)
    dup_out = io.BytesIO()
    assert serve_stdio(dup_in, dup_out) == 1
    assert b"Duplicate Content-Length" in dup_out.getvalue()

    blank_in = io.BytesIO(b"\n" * (MAX_BLANK_PREAMBLE_BYTES + 2))
    blank_out = io.BytesIO()
    assert serve_stdio(blank_in, blank_out) == 1
    assert b"Excessive blank preamble" in blank_out.getvalue()

    trunc_jsonl_in = io.BytesIO(b'{"jsonrpc":"2.0","id":1')
    trunc_jsonl_out = io.BytesIO()
    assert serve_stdio(trunc_jsonl_in, trunc_jsonl_out) == 1
    assert b"Truncated JSONL frame" in trunc_jsonl_out.getvalue()
    assert threading.active_count() == threads_before


def test_cross_agent_manifest_schema_conformance():
    """Ensures plugin.json, mcp.json, pyproject.toml, and SKILL.md conform to Agent Plugins 1.0.0 & Agent Skills contracts."""
    plugin = json.loads((REPO_ROOT / "plugin.json").read_text(encoding="utf-8"))
    mcp_cfg = json.loads((REPO_ROOT / "mcp.json").read_text(encoding="utf-8"))
    pyproject_txt = (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
    skill_txt = (REPO_ROOT / "skills" / "formal-verify" / "SKILL.md").read_text(encoding="utf-8")

    assert plugin["$schema"] == "https://agent-plugins.org/schemas/1.0.0/plugin.schema.json"
    assert "skills" not in plugin and "mcpServers" not in plugin
    assert plugin["version"] == lg.__version__ == "1.0.0"
    assert plugin["author"]["name"] == "Junfu Shi (SJF, xngg1021)"

    assert set(mcp_cfg.keys()) == {"$schema", "mcpServers"}
    assert mcp_cfg["$schema"] == "https://agent-plugins.org/schemas/1.0.0/mcp.schema.json"
    srv = mcp_cfg["mcpServers"]["logos-formal-kernel"]
    assert srv["type"] == "stdio" and srv["command"] == "logos-mcp"

    fm_block = skill_txt.split("---\n", 2)[1]
    top_fm_keys = {
        ln.split(":", 1)[0].strip()
        for ln in fm_block.splitlines()
        if ln.strip() and not ln.startswith((" ", "\t", "#"))
    }
    assert top_fm_keys <= {"name", "description", "license", "compatibility", "metadata", "allowed-tools"}
    assert 'version: "1.0.0"' in fm_block

    assert 'Junfu Shi (SJF, xngg1021)' in pyproject_txt
    assert '"setuptools>=77.0.3"' in pyproject_txt


@pytest.mark.skipif(not HAS_Z3, reason="z3-solver not installed in this environment")
def test_live_z3_differential_soundness_and_infinite_horizon_escalation(tmp_path):
    """Exercises real Z3 5.x execution: differential agreement, collision-free SMT, DIMACS round-trips, and Zeno escalation."""
    import z3  # type: ignore[import-not-found]

    solvers = probe_external_solvers()
    assert solvers["z3_python"]["available"] is True

    # 1. Verify collision-prone event-scoped SMT script & `produce_unsat_cores=True` on BOTH SAT and UNSAT inputs solve soundly in live Z3!
    coll_smt = to_smtlib2([
        lg.Atom("seen_ev_intake", ()),
        lg.Not(lg.Atom("seen", (), event_id="intake")),
    ], produce_unsat_cores=True)
    assert "(get-unsat-core)" not in coll_smt and ":named" in coll_smt
    coll_rec = solve_smtlib2_text(coll_smt, backend="z3-python")
    assert coll_rec.raw_status == "sat"

    unsat_core_smt = to_smtlib2([lg.Atom("p", ()), lg.Not(lg.Atom("p", ()))], produce_unsat_cores=True)
    unsat_core_rec = solve_smtlib2_text(unsat_core_smt, backend="z3-python")
    assert unsat_core_rec.raw_status == "unsat" and set(unsat_core_rec.unsat_core) == {"prem_0", "prem_1"}

    assuming_rec = solve_smtlib2_text("(declare-const p Bool)\n(check-sat-assuming (p))\n", backend="z3-python")
    assert assuming_rec.raw_status == "error" and assuming_rec.detail == "unsupported_smt2_command"
    for bad_smt in (
        '(echo "sat")\n(assert false)\n(check-sat)\n',
        '(set-info :note "unclosed_quote)\n(check-sat)\n',
        "(assert false)\n(exit)\n(check-sat)\n",
        "stray_token\n(check-sat)\n",
        "(check-sat extra_arg)\n",
        "(check-sat)\n(exit extra_arg)\n",
        "(declare-const p Bool)\n(assert p)\n(check-sat)\n(assert (not p))\n(check-sat)\n",
        "(declare-const p Bool)\n(push 1)\n(assert p)\n(pop 1)\n(check-sat)\n",
    ):
        r_bad = solve_smtlib2_text(bad_smt, backend="auto")
        assert r_bad.raw_status == "error" and r_bad.detail == "unsupported_smt2_command"

    # Also verify a fresh `serve_stdio` process never imports native `z3` (zero cwd/PATH native-loader scan)
    no_z3_probe = (
        "import io, json, sys; "
        "from logos_engine.mcp_server import serve_stdio; "
        "serve_stdio(io.BytesIO(b'{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\\n'), io.BytesIO()); "
        "assert 'z3' not in sys.modules, 'serve_stdio imported z3!'"
    )
    subprocess.run([sys.executable, "-c", no_z3_probe], cwd=str(REPO_ROOT), check=True, capture_output=True, timeout=30)

    # 2. Differential agreement across ENTAILED and NOT_ENTAILED
    x, y, z = lg.Var("x", "Node"), lg.Var("y", "Node"), lg.Var("z", "Node")
    c1, c2, c3 = lg.Const("n1", "Node"), lg.Const("n2", "Node"), lg.Const("n3", "Node")
    trans = lg.ForAll(
        "x", "Node",
        lg.ForAll(
            "y", "Node",
            lg.ForAll(
                "z", "Node",
                lg.Implies(lg.And(lg.Atom("edge", (x, y)), lg.Atom("edge", (y, z))), lg.Atom("edge", (x, z))),
            ),
        ),
    )
    cc_ent = cross_check_entailment_with_smt(
        [trans, lg.Atom("edge", (c1, c2)), lg.Atom("edge", (c2, c3))],
        lg.Atom("edge", (c1, c3)),
        backend="z3-python",
    )
    assert cc_ent.status == "AGREEMENT" and cc_ent.logos_verdict == lg.QueryVerdict.ENTAILED

    vk = lg.Var("k", "NomK")
    va, vb, vc = lg.Var("a", "State"), lg.Var("b", "State"), lg.Var("c", "State")
    s1, s2, s3 = lg.Const("s1", "State"), lg.Const("s2", "State"), lg.Const("s3", "State")
    sim_ab = lg.Exists("k", "NomK", lg.Atom("InTheta", (s1, vk, s2)))
    sim_bc = lg.Exists("k", "NomK", lg.Atom("InTheta", (s2, vk, s3)))
    sim_ac = lg.Exists("k", "NomK", lg.Atom("InTheta", (s1, vk, s3)))
    ax_trans_same_k = lg.ForAll(
        "k", "NomK",
        lg.ForAll(
            "a", "State",
            lg.ForAll(
                "b", "State",
                lg.ForAll(
                    "c", "State",
                    lg.Implies(
                        lg.And(lg.Atom("InTheta", (va, vk, vb)), lg.Atom("InTheta", (vb, vk, vc))),
                        lg.Atom("InTheta", (va, vk, vc)),
                    ),
                ),
            ),
        ),
    )
    cc_ak = cross_check_entailment_with_smt([ax_trans_same_k, sim_ab, sim_bc], sim_ac, backend="z3-python")
    assert cc_ak.status == "AGREEMENT" and cc_ak.logos_verdict == lg.QueryVerdict.NOT_ENTAILED

    # 3. Hybrid temporal + FOL check: cycle caught by `logos_invariants`, satisfiable temporal + Zeno escalated to Z3
    ev_a = lg.Atom("signed", (), event_id="t_sign")
    ev_b = lg.Atom("archived", (), event_id="t_arch")
    hyb_cyc = check_entailment_hybrid(
        [lg.Implies(ev_a, ev_b), ev_a],
        ev_b,
        temporal_constraints=[
            TemporalConstraint("t_sign", "<", "t_arch", "c1"),
            TemporalConstraint("t_arch", "<", "t_sign", "c2"),
        ],
        backend="z3-python",
    )
    assert hyb_cyc.verdict == lg.QueryVerdict.INCONSISTENT
    assert hyb_cyc.resolved_by == "logos_invariants"

    px, py, pz, pw = lg.Var("x", "Pt"), lg.Var("y", "Pt"), lg.Var("z", "Pt"), lg.Var("w", "Pt")
    pa, pb = lg.Const("a", "Pt"), lg.Const("b", "Pt")
    zeno_prems = [
        lg.ForAll("x", "Pt", lg.Not(lg.Atom("lt", (px, px)))),
        lg.ForAll(
            "x", "Pt",
            lg.ForAll(
                "y", "Pt",
                lg.ForAll(
                    "z", "Pt",
                    lg.Implies(lg.And(lg.Atom("lt", (px, py)), lg.Atom("lt", (py, pz))), lg.Atom("lt", (px, pz))),
                ),
            ),
        ),
        lg.ForAll("x", "Pt", lg.Exists("y", "Pt", lg.Atom("lt", (px, py)))),
        lg.Atom("lt", (pa, pb)),
    ]
    zeno_goal = lg.Exists("w", "Pt", lg.And(lg.Atom("lt", (pa, pw)), lg.Atom("lt", (pb, pw))))
    assert lg.check_entailment(zeno_prems, zeno_goal, allow_infinite_model=False).verdict == lg.QueryVerdict.UNDETERMINED
    hyb_zeno = check_entailment_hybrid(zeno_prems, zeno_goal, backend="z3-python", allow_infinite_model=False)
    assert hyb_zeno.verdict == lg.QueryVerdict.ENTAILED
    assert hyb_zeno.resolved_by == "hybrid:logos_witness+z3-python"
    assert hyb_zeno.logos_premise_witness is not None and hyb_zeno.logos_premise_witness.verdict.value in ("CONSISTENT", "SATISFIABLE")

    # 4. Both UNSAT and SAT DIMACS CNF round-trips in Z3 Boolean solver
    def _solve_dimacs_in_z3(dimacs_txt: str, n_vars: int):
        s_bool = z3.Solver()
        bvars = {i: z3.Bool(f"v_{i}") for i in range(1, n_vars + 1)}
        for line in dimacs_txt.splitlines():
            if not line or line.startswith(("c", "p")):
                continue
            lits = [int(tok) for tok in line.split() if tok != "0"]
            s_bool.add(z3.Or([bvars[abs(l)] if l > 0 else z3.Not(bvars[abs(l)]) for l in lits]))
        return s_bool.check()

    p, q, r = lg.Atom("p", ()), lg.Atom("q", ()), lg.Atom("r", ())
    dimacs_unsat = to_dimacs_cnf([lg.Implies(p, q), lg.Implies(q, r), p], r)
    assert _solve_dimacs_in_z3(dimacs_unsat.dimacs_text, dimacs_unsat.num_vars) == z3.unsat

    at_d1 = lg.Atom("p", (lg.Const("a:S@x", "S", concept_scope="y"),))
    at_d2 = lg.Atom("p", (lg.Const("a", "S", concept_scope="x,y"),))
    dimacs_sat = to_dimacs_cnf([at_d1, lg.Not(at_d2)])
    assert _solve_dimacs_in_z3(dimacs_sat.dimacs_text, dimacs_sat.num_vars) == z3.sat

    # 5. CLI `--cross-check-smt` end-to-end
    q_file = tmp_path / "query.json"
    q_file.write_text(
        json.dumps({
            "premises": [formula_to_dict(lg.Implies(p, q)), formula_to_dict(p)],
            "conclusion": formula_to_dict(q),
            "backend": "z3-python",
        }),
        encoding="utf-8",
    )
    cli_res = subprocess.run(
        [sys.executable, "-m", "logos_engine.cli", "--cross-check-smt", str(q_file)],
        cwd=str(REPO_ROOT),
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    cli_payload = json.loads(cli_res.stdout)
    assert cli_payload["status"] == "AGREEMENT" and cli_payload["external_verdict"] == "ENTAILED"

    exp_file = tmp_path / "export_query.json"
    exp_file.write_text(
        json.dumps({"premises": [formula_to_dict(lg.Implies(p, q)), formula_to_dict(p)], "conclusion": formula_to_dict(q)}),
        encoding="utf-8",
    )
    dimacs_cli = subprocess.run(
        [sys.executable, "-m", "logos_engine.cli", "--export-formal", "dimacs", str(exp_file)],
        cwd=str(REPO_ROOT),
        check=True,
        capture_output=True,
    )
    exp_enc = to_dimacs_cnf([lg.Implies(p, q), p], q)
    assert b"\r\n" not in dimacs_cli.stdout
    assert dimacs_cli.stdout == exp_enc.dimacs_text.encode("utf-8")

    # 6. `solve_smtlib2_text` blocks embedded NUL / control chars / bare CR (which Z3 5.5.0 lexer treats as comment continuation!) while supporting LF & CRLF
    nul_res = solve_smtlib2_text("(set-logic QF_UF)\n(assert false)\x00(assert true)\n(check-sat)", backend="z3-python")
    assert nul_res.raw_status == "error"
    ctrl_res = solve_smtlib2_text("(set-logic QF_UF)\n(declare-const |\x07| Bool)\n(check-sat)", backend="z3-python")
    assert ctrl_res.raw_status == "error"
    cr_false_res = solve_smtlib2_text("; cr-only comment\r(set-logic QF_UF)\r(assert false)\r(check-sat)", backend="z3-python")
    assert cr_false_res.raw_status == "error" and cr_false_res.detail == "unsupported_smt2_command"
    crlf_false_res = solve_smtlib2_text("; crlf comment\r\n(set-logic QF_UF)\r\n(assert false)\r\n(check-sat)", backend="z3-python")
    assert crlf_false_res.raw_status == "unsat"

    # 7. Live Z3 verification of P1-01: quoted `|check-sat|` command head & NBSP rejected up front; quoted user symbol in decl solves to `sat`
    q_head_res = solve_smtlib2_text("(set-logic QF_UF)\n(|check-sat|)\n", backend="z3-python")
    assert q_head_res.raw_status == "error" and q_head_res.detail == "unsupported_smt2_command"
    nbsp_res = solve_smtlib2_text("(set-logic QF_UF)\n(check-sat\u00a0)\n", backend="z3-python")
    assert nbsp_res.raw_status == "error" and nbsp_res.detail == "unsupported_smt2_command"
    q_decl_res = solve_smtlib2_text("(set-logic QF_UF)\n(declare-const |check-sat| Bool)\n(assert |check-sat|)\n(check-sat)\n", backend="z3-python")
    assert q_decl_res.raw_status == "sat"
