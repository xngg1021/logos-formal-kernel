"""Independent 560-query propositional truth-mask oracle for portable zero-solver receipts."""
from __future__ import annotations

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from logos_engine import And, Atom, Implies, Not, Or, l0_calculus as l0, portable_receipts as host
from logos_engine.json_ast import formula_to_dict, strict_json_loads


def oracle() -> dict[str, int]:
    if not __debug__:
        raise RuntimeError("Use normal Python without -O")
    p, q = Atom("p"), Atom("q")
    # Four valuations in order 00, 01, 10, 11; low bit is valuation 00.
    terms = [
        (p, 12),
        (q, 10),
        (Not(p), 3),
        (Not(q), 5),
        (And(p, q), 8),
        (Or(p, q), 14),
        (Implies(p, q), 11),
        (Implies(q, p), 13),
        (Implies(p, p), 15),
        (And(p, Not(p)), 0),
    ]
    counts: Counter[str] = Counter()
    for size in range(3):
        for premises in combinations(terms, size):
            valid = 15
            for _, mask in premises:
                valid &= mask
            for goal, mask in terms:
                if not valid:
                    expected = "INCONSISTENT"
                elif valid & mask == valid:
                    expected = "ENTAILED"
                elif not (valid & mask):
                    expected = "REFUTED"
                else:
                    expected = "NOT_ENTAILED"
                qdict = dict(
                    premises=[formula_to_dict(f) for f, _ in premises],
                    conclusion=formula_to_dict(goal),
                )
                packet = host.issue(qdict)
                out = strict_json_loads(json.dumps(packet))
                with (
                    patch.object(l0, "_solve_signed_tableau", side_effect=AssertionError("search")),
                    patch.object(l0, "_build_narrow_fol_closure_proof", side_effect=AssertionError("proof build")),
                    patch.object(l0, "check_entailment", side_effect=AssertionError("resubmission")),
                    patch.object(l0, "check_consistency", side_effect=AssertionError("consistency search")),
                ):
                    answer = host.verify(qdict, out)
                assert answer["verified"] is True and answer["verdict"] == expected, (qdict, expected, answer)
                counts[expected] += 1
    assert sum(counts.values()) == 560 and len(counts) == 4
    print(json.dumps(counts, sort_keys=True))
    return dict(counts)


if __name__ == "__main__":
    oracle()
