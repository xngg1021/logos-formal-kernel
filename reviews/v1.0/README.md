# Logos `v1.0.0` Temporal-Governance & Portable Receipt Replay Vectors

[English](README.md) · [简体中文](README.zh-CN.md) · [Case Studies & Empirical Receipts](../../docs/case-studies.md) · [Back to English Homepage](../../README.md)

This directory packages the `262` normalized temporal-governance vectors and `330` parameterized portable-receipt templates in [`vectors.json`](vectors.json) together with the pure-standard-library deterministic replay harness [`replay.py`](replay.py).

## Run Deterministic Replay

```bash
python -IBS reviews/v1.0/replay.py
```

`replay.py` verifies two deterministic contracts across process and hash-seed boundaries:

1. **Temporal-governance & focus-selector matrix (`262` vectors)**:
   - `52` focus-selector and bridge-window probes (`PL-A01..A26` under `anchored-v1`, `PL-L01..L26` under `legacy-v04`);
   - `192` two-date exhaustively enumerated compliance trajectories (`PL-M000..M191`);
   - `18` chronological placement and overlap topologies (`V0..V2`);
   - Pins input digest `b9d0880a...` and outcome digest `420181b5...` (`mismatches = 0`).
2. **Cross-seed portable receipt determinism (`330` queries × `4` `PYTHONHASHSEED` subprocesses)**:
   - Instantiates `31` logical templates across `60` audited event schemas (`330` concrete queries, digest `c7a52035...`);
   - Issues canonical `logos-receipt/pilot-1` packets (digest `fbbcc9b4...`) and re-verifies every packet (`141 ENTAILED`, `127 NOT_ENTAILED`, `62 REFUTED`) under `PYTHONHASHSEED` values `0`, `17`, `43`, and `99991`.
