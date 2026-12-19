"""Verify the five frozen portable receipt fixtures over binary stdio pipes without temporary files."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CMD = [sys.executable, "-BS", "-m", "logos_engine.portable_receipts"]
EXPECTED = {
    "entailed": "ENTAILED",
    "refuted": "REFUTED",
    "independent": "NOT_ENTAILED",
    "inconsistent": "INCONSISTENT",
    "first_order": "ENTAILED",
}


def invoke(*args: object, data: bytes | None = None, reject: bool = False) -> bytes:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    run = subprocess.run(
        [*CMD, *(str(a) for a in args)],
        cwd=ROOT,
        env=env,
        input=data,
        capture_output=True,
        timeout=20,
    )
    if run.returncode != (2 if reject else 0) or (reject and run.stdout):
        raise RuntimeError(f"Unexpected portable_receipts response: rc={run.returncode} stderr={run.stderr!r}")
    return run.stdout


def demo() -> dict[str, str]:
    if not __debug__:
        raise RuntimeError("Run without -O")
    checked: dict[str, str] = {}
    for label, verdict in EXPECTED.items():
        query = ROOT / "examples" / f"{label}.json"
        saved = ROOT / "receipts" / query.name
        frozen = json.loads(invoke("verify", query, saved))
        raw = invoke("issue", "-", data=query.read_bytes())
        assert raw == saved.read_bytes(), f"Canonical wire drift on {label}"
        fresh = json.loads(invoke("verify", query, "-", data=raw))
        assert fresh == frozen and fresh["verified"] is True and fresh["verdict"] == verdict
        assert fresh["sha256"] == json.loads(raw)["sha256"]
        other = "refuted" if label == "entailed" else "entailed"
        invoke("verify", ROOT / "examples" / f"{other}.json", "-", data=raw, reject=True)
        checked[label] = verdict
        print(label, verdict, "saved = transmitted; wrong question rejected")
    return checked


if __name__ == "__main__":
    demo()
