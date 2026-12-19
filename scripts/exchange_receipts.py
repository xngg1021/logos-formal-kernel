"""Exchange and verify the five frozen portable receipt fixtures across independent checkouts."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from logos_engine import portable_receipts as host
from scripts.verify_receipt_demo import EXPECTED


def exchange(mode: str, folder: Path) -> dict[str, object]:
    if mode == "emit":
        folder.mkdir(exist_ok=False)
    elif folder.is_symlink() or {p.name for p in folder.iterdir()} != {k + ".json" for k in EXPECTED}:
        raise ValueError("Expected five files in a real directory")
    results: dict[str, dict[str, str]] = {}
    for name, verdict in EXPECTED.items():
        path = folder / f"{name}.json"
        question = host.loads((ROOT / "examples" / path.name).read_bytes())
        frozen = (ROOT / "receipts" / path.name).read_bytes()
        if mode == "emit":
            raw = host.dumps(host.issue(question))
        else:
            if path.is_symlink() or not path.is_file():
                raise ValueError("Expected a regular packet file")
            with path.open("rb") as stream:
                raw = stream.read(host.MAX_RECEIPT_BYTES + 1)
        packet = host.loads(raw)
        out = host.verify(question, packet)
        if out["verified"] is not True or out["verdict"] != verdict or raw != frozen:
            raise ValueError("Unexpected result or wire bytes: " + name)
        wrong = dict(question, conclusion={"op": "atom", "predicate": "Other", "args": []})
        try:
            host.verify(wrong, packet)
        except ValueError:
            pass
        else:
            raise ValueError("Accepted a different question")
        if mode == "emit":
            with path.open("xb") as stream:
                stream.write(raw)
        results[name] = dict(
            file_sha256=hashlib.sha256(raw).hexdigest(),
            body_sha256=out["sha256"],
            verdict=verdict,
        )
    return dict(mode=mode, system=platform.system(), python=platform.python_version(), cases=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("emit", "check"))
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(exchange(args.mode, args.directory), sort_keys=True))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"Exchange rejected: {type(exc).__name__}\n")
