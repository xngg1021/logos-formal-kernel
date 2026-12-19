"""Deterministic v1.0.0 temporal-governance and multi-seed portable receipt replay runner."""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from logos_engine import portable_receipts as host
from logos_engine.universal_pipeline import verify_proposal_record

VECTORS = json.loads((HERE / "vectors.json").read_bytes())
STRICT = "ABSTAIN_INVALID_PROPOSAL"
BREACH = "COMPLIANCE_VIOLATION"
ANSWERS = {
    STRICT: {1, 3, 5, 8, 10, 11, 17, 25, 26},
    "CONFLICT_LITERAL": {2},
    "SINGLE_SIDE_SELF_CONTRADICTION": {4},
    "CONSISTENT": {7, 19},
    BREACH: {6, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24},
    "CONFLICT_ONLY_WITH_BRIDGE": {9},
    "UNDETERMINED": {23},
}
REQUESTS = "b9d0880aafc148b664a3f1cdfa7b17dddb7694f112cbdeca1cdc094062155004"
QUESTIONS = "c7a52035b6483ad7f87b818225ae8e88e9e5b72fd2eb6a3db964383c0269cad7"
PACKETS = "fbbcc9b41017f1098528bb7bfc53ec8eb78336fcf2e8857467de1ba362007b0c"


def canonical(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":"))


def digest(value: Any) -> str:
    return sha256(canonical(value).encode("utf-8")).hexdigest()


def literal(positive: bool, name: str = "p") -> dict[str, Any]:
    atom = dict(op="atom", predicate=name, args=[])
    return atom if positive else dict(op="not", sub=atom)


def proposal(
    name: str,
    left: list[Any],
    right: list[Any],
    query: dict[str, Any],
    selector: dict[str, Any] | None = None,
    *,
    legacy: bool = False,
    bridge: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    corpus: dict[str, Any] = {}
    doc: dict[str, Any] = dict(sample_id=name)
    opts: dict[str, Any] = dict(
        strict_governance=True,
        audit_profile="legacy-v04" if legacy else "anchored-v1",
        expected_comparison=query,
        trusted_corpus=None if legacy else corpus,
    )
    if selector:
        doc["comparison"] = selector
    if bridge:
        rule = dict(op="implies", antecedent=literal(True), consequent=literal(True, "q"))
        spec = dict(basis_kind="host_axiom", formula_sha256=digest(rule))
        doc.update(candidate_bridges=[rule], bridge_specs=[dict(spec, bridge_ptr="candidate_bridges[0]", rule_ref="R")])
        opts["trusted_rules"] = {"R": dict(spec, formula=rule)}
    for side, speaker, rows in [("v1", "s", left), ("v2", "t", right)]:
        doc[side + "_source_claims"] = [formula for formula, _ in rows]
        metadata = doc[side + "_claim_metadata"] = []
        spans = []
        for i, (formula, day) in enumerate(rows):
            date = f"2026-01-{day:02d}"
            cid = f"{side}-{i}"
            metadata.append(
                dict(
                    speaker=speaker,
                    utterance_date=date,
                    claim_id=cid,
                    validity_window=dict(start=date, end=date),
                )
            )
            text = canonical(formula)
            if legacy:
                spans.append(text)
                continue
            locator = "doc-" + cid
            corpus[locator] = dict(
                clean_text=text,
                meta=dict(revision_id="r1", lang="en", rights_state="full-snapshot-permitted"),
            )
            spans.append(
                dict(
                    doc_id=locator,
                    revision_id="r1",
                    span_id=cid,
                    original_lang="en",
                    source_kind="body",
                    start=0,
                    end=len(text),
                    quote=text,
                    quote_sha256=digest(formula),
                )
            )
            doc.setdefault("evidence_bindings", []).append(dict(target_ptr=f"{side}_source_claims[{i}]", span_ids=[cid]))
        if legacy:
            doc["text_" + side] = "\n".join(spans)
            doc[side + "_spans"] = spans
        else:
            doc[side + "_span_offsets"] = spans
    return doc, opts


def cases():
    for prefix in ("A", "L"):
        for i, row in enumerate(VECTORS["focus"], 1):
            name = f"PL-{prefix}{i:02d}"
            (expected,) = [answer for answer, indices in ANSWERS.items() if i in indices]
            yield name, proposal(name, *row, legacy=prefix == "L", bridge=i in (8, 9)), expected
    axes = product(
        ("v1", "v2"),
        ("focus_ptr", "focus_claim_id"),
        (False, True),
        (False, True),
        (1, 2),
        (1, 2),
        ("base", "same", "other"),
    )
    for i, (side, key, required, observed, when, day, shape) in enumerate(axes):
        name = f"PL-M{i:03d}"
        ref = f"{side}_source_claims[0]" if key == "focus_ptr" else side + "-0"
        duty = [(dict(op="modal", kind="DEONTIC_OBLIGATORY", body=literal(required)), when)]
        fact = [(literal(observed), day)]
        pair = (duty + fact * (shape == "same"), fact * (2 if shape == "other" else 1))
        left, right = pair if side == "v1" else pair[::-1]
        possible = {x[when - 1] for x in product((False, True), repeat=2) if x[day - 1] == observed}
        answer = STRICT if len(possible) == 2 else "CONSISTENT" if required in possible else BREACH
        yield name, proposal(name, left, right, {"kind": "compliance", key: ref}), answer


def layouts():
    for group, split, mode in product(range(3), (True, False), ("window", "indexed", "overlap")):
        name = f"V{group}-{int(split)}-{mode}"
        first, last = 1, 2 + group
        symbol = f"state{group}"
        pair = [
            (literal(True, symbol + ("_early" if mode == "indexed" else "")), first),
            (literal(False, symbol + ("_late" if mode == "indexed" else "")), last),
        ]
        doc, opts = proposal(
            name,
            pair[:1] if split else pair,
            pair[1:] if split else [],
            {"kind": "joint_consistency"},
        )
        for item in doc["v2_claim_metadata"]:
            item["speaker"] = "s"
        expected = STRICT if mode == "window" else "CONSISTENT"
        if mode == "overlap":
            doc["v1_claim_metadata"][0]["validity_window"] = dict.fromkeys(("start", "end"), f"2026-01-{last:02d}")
            expected = "CONFLICT_LITERAL" if split else "SINGLE_SIDE_SELF_CONTRADICTION"
        yield name, (doc, opts), expected


def pipeline() -> None:
    inputs = list(cases())
    assert len(inputs) == 244 and digest({k: v for k, v, _ in inputs}) == REQUESTS, "input drift"
    results, issues, counts = {}, [], Counter()
    for name, (doc, opts), expected in inputs + list(layouts()):
        result = verify_proposal_record(doc, **opts)
        actual = result.final_verdict
        results[name] = [actual, result.gate_status]
        if actual != expected:
            issues.append(name)
        if name.startswith("PL-M"):
            counts["matrix"] += 1
            counts["wrong"] += actual != expected
            counts["false_positive"] += actual == BREACH and expected != BREACH
            counts["miss"] += actual != BREACH and expected == BREACH
            if expected == STRICT:
                counts["wrong_date_gate"] += result.gate_status != "REJECTED_TEMPORAL_FLATTENING"
            else:
                counts["skipped_required"] += result.solver_receipts["compliance_without_bridge"]["evaluated"] is not True
    by_group = dict(matrix=0, focus=0, layouts=0)
    for name in issues:
        group = "matrix" if name.startswith("PL-M") else "focus" if name.startswith("PL-") else "layouts"
        by_group[group] += 1
    assert by_group["matrix"] == counts["wrong"]
    print(
        canonical(
            dict(
                rows=len(results),
                mismatches=len(issues),
                by_group=by_group,
                first=issues[:6],
                counts=counts,
                outcomes_sha256=digest(results),
            )
        ),
        flush=True,
    )
    assert len(results) == 262 and counts["matrix"] == 192 and not issues
    assert not counts["wrong_date_gate"] and not counts["skipped_required"]
    assert digest(results) == "420181b53ec376f0871853d75eaee3941e18d62d371e8d85623f9534771f3d0b"


def receipts() -> None:
    templates = [canonical(t) for t in VECTORS["templates"]]
    queries = [
        json.loads(templates[i].replace("ID_", key + "_"))
        for key, ids in VECTORS["groups"]
        for i in ids
    ]
    assert len(queries) == 330 and digest(queries) == QUESTIONS, "question drift"
    packets = [host.issue(json.loads(canonical(q))) for q in queries]
    assert digest(packets) == PACKETS, "canonical issued packets differ from reference"
    labels: Counter[str] = Counter()
    for index, (q, packet) in enumerate(zip(queries, packets, strict=True)):
        checked = host.verify(q, host.loads(host.dumps(packet)))
        assert checked["verified"] is True and checked["verdict"] == packet["evidence"]["verdict"], index
        labels[checked["verdict"]] += 1
    print(canonical(dict(seed=os.getenv("PYTHONHASHSEED"), verified=len(queries), labels=labels)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions required")
    if sys.argv[1:] == ["--receipts"]:
        receipts()
    elif not sys.argv[1:]:
        pipeline()
        for seed in ("0", "17", "43", "99991"):
            env = {k: v for k, v in os.environ.items() if not k.upper().startswith("PYTHON")}
            subprocess.run(
                [sys.executable, "-BPS", str(HERE / "replay.py"), "--receipts"],
                check=True,
                env=dict(env, PYTHONHASHSEED=seed),
                timeout=120,
            )
    else:
        sys.exit("Usage: replay.py [--receipts]")
