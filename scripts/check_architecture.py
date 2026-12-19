"""Check the 19-module Logos lower-triangular dependency matrix and zero-solver verifier boundaries via Python AST."""
from __future__ import annotations

import argparse
import ast
import json
import sys
from pathlib import Path

PACKAGE = "logos_engine"
DEFAULT = Path(__file__).resolve().parents[1] / PACKAGE

# Mirrored from test_slice3_mit_axiomatic_lower_triangular_import_matrix_and_full_essence_inventory.
ORDER = (
    "invariants",
    "l0_calculus",
    "json_ast",
    "proofcheck",
    "l1_evaporator",
    "l4_typology",
    "l2_fallacy",
    "l3_ledger",
    "portable_receipts",
    "reglint",
    "compare",
    "solver_bridge",
    "universal_pipeline",
    "upstream_core",
    "upstream_xbrl",
    "upstream_dmn",
    "mcp_server",
    "cli",
    "__init__",
)

ALLOWED_TARGETS = {
    "invariants": (),
    "l0_calculus": (),
    "json_ast": ("invariants", "l0_calculus"),
    "proofcheck": ("invariants", "l0_calculus"),
    "l1_evaporator": ("l0_calculus",),
    "l4_typology": ("l0_calculus",),
    "l2_fallacy": ("l0_calculus",),
    "l3_ledger": ("invariants", "l0_calculus", "json_ast"),
    "portable_receipts": ("l0_calculus", "json_ast", "proofcheck", "l3_ledger"),
    "reglint": ("invariants",),
    "compare": ("l0_calculus", "json_ast"),
    "solver_bridge": ("invariants", "l0_calculus", "json_ast"),
    "universal_pipeline": ("invariants", "l0_calculus", "json_ast", "proofcheck"),
    "upstream_core": ("json_ast", "l3_ledger", "reglint"),
    "upstream_xbrl": ("invariants", "json_ast", "upstream_core"),
    "upstream_dmn": ("invariants", "upstream_core"),
    "mcp_server": (
        "invariants",
        "l0_calculus",
        "json_ast",
        "proofcheck",
        "reglint",
        "compare",
        "solver_bridge",
        "universal_pipeline",
        "upstream_core",
        "upstream_xbrl",
        "upstream_dmn",
    ),
    "cli": (
        "invariants",
        "l0_calculus",
        "json_ast",
        "l1_evaporator",
        "l4_typology",
        "l2_fallacy",
        "l3_ledger",
        "portable_receipts",
        "reglint",
        "compare",
        "universal_pipeline",
        "upstream_core",
        "upstream_xbrl",
        "upstream_dmn",
        "mcp_server",
    ),
    "__init__": (
        "invariants",
        "l0_calculus",
        "proofcheck",
        "l3_ledger",
        "portable_receipts",
        "reglint",
        "compare",
        "solver_bridge",
        "upstream_core",
        "upstream_xbrl",
        "upstream_dmn",
        "mcp_server",
    ),
}

L0_IO = set(
    "os io _io pathlib tempfile shutil glob subprocess socket _socket ssl urllib "
    "http ftplib smtplib socketserver asyncio multiprocessing fileinput".split()
)

SOLVER_CALLS = {
    "_solve_signed_tableau",
    "_build_narrow_fol_closure_proof",
    "check_entailment",
    "check_consistency",
    "check_entailment_ambiguous",
    "check_conservative_purification",
}


def dynamic_target(call: ast.Call, builtin: bool) -> str | None:
    """Only accept a fully literal module name; reject dynamic prefixes or fromlists."""
    if call.keywords or not call.args or len(call.args) > (1 if builtin else 2):
        return None
    name = call.args[0]
    if not isinstance(name, ast.Constant) or not isinstance(name.value, str) or not name.value:
        return None
    if not name.value.startswith("."):
        return name.value
    if not builtin and len(call.args) == 2 and not name.value.startswith(".."):
        package = call.args[1]
        if (isinstance(package, ast.Name) and package.id == "__package__") or (
            isinstance(package, ast.Constant) and package.value == PACKAGE
        ):
            return (PACKAGE + name.value).rstrip(".")
    return None


def _audit_receipt_and_proof_boundaries(src: str, tree: ast.Module, reject) -> None:
    if src == "proofcheck":
        for n in ast.walk(tree):
            if isinstance(n, ast.Name) and n.id in SOLVER_CALLS and isinstance(n.ctx, ast.Load):
                reject(n, f"proofcheck solver coupling: {n.id}")
            elif isinstance(n, ast.Attribute) and n.attr in SOLVER_CALLS:
                reject(n, f"proofcheck solver coupling: {n.attr}")
    elif src == "portable_receipts":
        for stmt in tree.body:
            fn_name = stmt.name if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) else ""
            allow_solver = fn_name == "issue"
            allow_cli_io = fn_name in {"_read", "main"}
            for n in ast.walk(stmt):
                sym = n.id if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load) else (
                    n.attr if isinstance(n, ast.Attribute) else None
                )
                if sym in SOLVER_CALLS and not allow_solver:
                    reject(n, f"portable_receipts verifier solver coupling: {sym}")
                if sym in {"open", "stdin", "stdout", "read_text", "write_text", "read_bytes", "write_bytes"} and not allow_cli_io:
                    reject(n, f"portable_receipts library I/O coupling: {sym}")


def scan(src: str, tree: ast.Module, sites: list[tuple[str, int, str]], errors: list[str]) -> None:
    def reject(n: ast.AST, msg: str) -> None:
        errors.append(f"{src}.py:{getattr(n, 'lineno', 1)}: {msg}")

    def dependency(n: ast.AST, name: str) -> None:
        root, _, dst = name.partition(".")
        if root == PACKAGE:
            dst = dst or "__init__"
            if dst not in ORDER:
                reject(n, f"unknown kernel target {name}")
                return
            sites.append((src, getattr(n, "lineno", 1), dst))
            if ORDER.index(dst) >= ORDER.index(src):
                reject(n, f"non-descending import of {dst}")
            elif dst not in ALLOWED_TARGETS[src]:
                reject(n, f"unreviewed import of {dst}")
        elif name.startswith("importlib.") or root in {"pkgutil", "runpy"}:
            reject(n, f"unknown loader: {name}")
        elif root in {"sqlite3", "_sqlite3"} and src != "l3_ledger":
            reject(n, f"{name} outside ledger")
        elif root not in sys.stdlib_module_names and not (name == "z3" and src == "solver_bridge"):
            reject(n, f"external dependency {name}")
        elif src in {"l0_calculus", "proofcheck", "portable_receipts"} and root in L0_IO:
            reject(n, f"{src} I/O dependency {name}")

    nodes = list(ast.walk(tree))
    namespaces = {"importlib", "builtins"}
    loaders, builtins_loaders = set(), {"__import__"}
    io_names = {"open", "read_text", "write_text", "read_bytes", "write_bytes", "urlopen"}
    for n in nodes:
        if isinstance(n, ast.Import):
            for a in n.names:
                dependency(n, a.name)
                if a.name in {"importlib", "builtins"}:
                    namespaces.add(a.asname or a.name)
        elif isinstance(n, ast.ImportFrom):
            if n.level > 1:
                reject(n, f"outside kernel: {ast.unparse(n)}")
                continue
            base = n.module or ""
            if n.level:
                base = f"{PACKAGE}.{base}" if base else PACKAGE
            if base != PACKAGE:
                dependency(n, base)
            for a in n.names:
                bound = a.asname or a.name
                if base == PACKAGE:
                    dependency(n, f"{base}.{a.name}")
                elif base == "importlib" and a.name == "import_module":
                    loaders.add(bound)
                elif base == "builtins" and a.name == "__import__":
                    builtins_loaders.add(bound)
                elif base == "builtins" and a.name == "open":
                    io_names.add(bound)
                elif base == "importlib" or (base == "builtins" and a.name == "*"):
                    reject(n, f"unknown loader: {ast.unparse(n)}")

    calls = {n.func: n for n in nodes if isinstance(n, ast.Call)}
    qualified = {
        n.value
        for n in nodes
        if isinstance(n, ast.Attribute) and n.attr in {"import_module", "__import__", "open"}
    }
    for n in nodes:
        if isinstance(n, ast.Name):
            name = n.id
            if name in namespaces and n not in qualified:
                reject(n, f"unknown loader use: {name}")
        elif isinstance(n, ast.Attribute):
            name = n.attr
        else:
            continue
        if src in {"l0_calculus", "proofcheck"} and name in io_names and isinstance(n.ctx, ast.Load):
            reject(n, f"{src} I/O: {name}")
        if name in loaders | builtins_loaders or (isinstance(n, ast.Attribute) and name == "import_module"):
            call = calls.get(n)
            target = dynamic_target(call, name in builtins_loaders) if call else None
            if target is None:
                reject(n, f"unknown dynamic target: {ast.unparse(call or n)}")
            else:
                dependency(n, target)

    _audit_receipt_and_proof_boundaries(src, tree, reject)


def check_architecture(package: str | Path = DEFAULT) -> dict[str, object]:
    """Return concrete internal import sites, distinct edges and diagnostics."""
    package = Path(package)
    sites: list[tuple[str, int, str]] = []
    errors: list[str] = []
    paths = {p.relative_to(package).as_posix() for p in package.rglob("*.py")}
    expected = {f"{src}.py" for src in ORDER}
    errors.extend(f"missing {p}" for p in sorted(expected - paths))
    errors.extend(f"unknown kernel file {p}" for p in sorted(paths - expected))
    for p in sorted(expected & paths):
        try:
            tree = ast.parse((package / p).read_bytes(), filename=p)
        except (SyntaxError, OSError, ValueError) as exc:
            errors.append(f'{p}:{getattr(exc, "lineno", "?")}: {exc}')
            continue
        scan(Path(p).stem, tree, sites, errors)
    edges = sorted({(src, dst) for src, _, dst in sites})
    return dict(
        module_count=len(ORDER),
        site_count=len(sites),
        edge_count=len(edges),
        sites=sorted(sites),
        edges=edges,
        errors=errors,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", default=DEFAULT, help="logos_engine directory")
    report = check_architecture(parser.parse_args().package)
    print(json.dumps(report, indent=2))
    raise SystemExit(bool(report["errors"]))
