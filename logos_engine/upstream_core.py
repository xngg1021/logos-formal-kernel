# -*- coding: utf-8 -*-
"""Row 12 Shared Safe Upstream Primitives, Akoma Ntoso Linter & Argumentation Adapters (`upstream_core.py`).

MIT Axiomatic Design Lower-Triangular Matrix (Row 12):
- Pure Python standard library (`dependencies = []`), zero network I/O, zero subprocesses, zero SQLite.
- Unidirectional imports ONLY from lower rows (`invariants`, `json_ast`, `l3_ledger`, `reglint`).
- Provides:
    * Shared 1-D exact Decimal open/closed interval arithmetic (`_ExactInterval`);
    * DTD/Entity/XXE/Depth-hardened UTF-8 Expat XML reader (`_safe_parse_xml`) and strict JSON loader;
    * OASIS `Akoma Ntoso` (`AKN 3.0` / `3.1` / Senate `CSD03`) FRBR & structural clause linter;
    * `ICCMA 2025/2027` `p af <n>` grounded solver adapter & `AIFdb/OVA3` loss-aware projector.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from decimal import Context, Decimal, MAX_EMAX, MIN_EMIN
import hashlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union
from xml.parsers import expat

from .json_ast import ASTValidationError, strict_json_loads
from .l3_ledger import solve_dung_grounded_extension
from .reglint import ClauseEntry, ReglintDiagnostic, ReglintReport, lint_clause_document

MAX_UPSTREAM_TEXT_BYTES = 2 * 1024 * 1024
MAX_XML_DEPTH = 64
MAX_XML_ELEMENTS = 16384
MAX_XML_ATTRS_PER_ELEMENT = 64
MAX_AF_ARGUMENTS = 4096
MAX_AF_ATTACKS = 65536
MAX_AIF_NODES = 16384
MAX_AIF_EDGES = 32768

AKN_ALLOWED_NAMESPACES: Dict[str, str] = {
    "http://docs.oasis-open.org/legaldocml/ns/akn/3.0": "AKN-3.0",
    "http://docs.oasis-open.org/legaldocml/ns/akn/3.1": "AKN-3.1",
    "http://docs.oasis-open.org/legaldocml/ns/akn/3.0/CSD03": "AKN-3.0-CSD03",
    "http://docs.oasis-open.org/legaldocml/ns/akn/3.0/WD17": "AKN-3.0-WD17",
}
AIF_ALLOWED_NODE_TYPES = frozenset({"I", "RA", "CA", "PA", "L", "TA", "YA", "MA"})
AIF_ASSERTING_ANCHORS = frozenset({"Asserting"})
_AIF_ARGUMENT_SCHEMES = frozenset({"RA", "CA", "PA", "MA"})
_AIF_DIALOGUE_EDGES = frozenset({("L", "TA"), ("TA", "L"), ("L", "YA"), ("TA", "YA"), ("YA", "I")})
_ISO_DATE_ONLY_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


class UpstreamStandardError(ValueError):
    """Fail-closed error raised on malformed, unsafe, or out-of-profile upstream standard payloads."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


@dataclass(frozen=True)
class UpstreamDiagnostic:
    code: str
    severity: str
    location_id: str
    message: str
    witness_items: Tuple[str, ...] = ()


def _add_exact(a: Decimal, b: Decimal) -> Decimal:
    """Align both finite coefficients and reserve one carry digit."""
    exponent = min(int(a.as_tuple().exponent), int(b.as_tuple().exponent))
    precision = max(a.adjusted(), b.adjusted()) - exponent + 2
    return Context(prec=precision, Emin=MIN_EMIN, Emax=MAX_EMAX, clamp=0).add(a, b)


def _multiply_exact(a: Decimal, b: Decimal) -> Decimal:
    """A finite product needs at most the sum of its coefficient lengths."""
    precision = len(a.as_tuple().digits) + len(b.as_tuple().digits)
    return Context(prec=precision, Emin=MIN_EMIN, Emax=MAX_EMAX, clamp=0).multiply(a, b)


@dataclass(frozen=True)
class _ExactInterval:
    """Shared 1-D exact Decimal interval supporting open/closed endpoints and unbounded rays (`None`)."""

    lo: Optional[Decimal]
    hi: Optional[Decimal]
    lo_closed: bool = True
    hi_closed: bool = True

    def is_empty(self) -> bool:
        if self.lo is not None and self.hi is not None:
            return (self.lo > self.hi) or (self.lo == self.hi and not (self.lo_closed and self.hi_closed))
        return False

    def intersect(self, other: "_ExactInterval") -> "_ExactInterval":
        if self.lo is None or (other.lo is not None and other.lo > self.lo):
            lo, lo_c = other.lo, other.lo_closed
        elif other.lo is None or self.lo > other.lo:
            lo, lo_c = self.lo, self.lo_closed
        else:
            lo, lo_c = self.lo, (self.lo_closed and other.lo_closed)

        if self.hi is None or (other.hi is not None and other.hi < self.hi):
            hi, hi_c = other.hi, other.hi_closed
        elif other.hi is None or self.hi < other.hi:
            hi, hi_c = self.hi, self.hi_closed
        else:
            hi, hi_c = self.hi, (self.hi_closed and other.hi_closed)
        return _ExactInterval(lo, hi, lo_c, hi_c)

    def scale(self, weight: Decimal) -> "_ExactInterval":
        if weight == 0:
            return _ExactInterval(Decimal(0), Decimal(0), True, True)
        lo = None if self.lo is None else _multiply_exact(self.lo, weight)
        hi = None if self.hi is None else _multiply_exact(self.hi, weight)
        if weight < 0:
            return _ExactInterval(hi, lo, self.hi_closed, self.lo_closed)
        return _ExactInterval(lo, hi, self.lo_closed, self.hi_closed)

    def add(self, other: "_ExactInterval") -> "_ExactInterval":
        lo = None if self.lo is None or other.lo is None else _add_exact(self.lo, other.lo)
        hi = None if self.hi is None or other.hi is None else _add_exact(self.hi, other.hi)
        return _ExactInterval(lo, hi, self.lo_closed and other.lo_closed, self.hi_closed and other.hi_closed)

    def format_math(self) -> str:
        lb = "[" if (self.lo is not None and self.lo_closed) else "("
        rb = "]" if (self.hi is not None and self.hi_closed) else ")"
        ls = "-INF" if self.lo is None else format(self.lo, "f")
        rs = "+INF" if self.hi is None else format(self.hi, "f")
        return f"{lb}{ls}, {rs}{rb}"


def _load_json_or_mapping(payload: Union[str, Mapping[str, Any]], label: str) -> Mapping[str, Any]:
    if isinstance(payload, str):
        if len(payload.encode("utf-8")) > MAX_UPSTREAM_TEXT_BYTES:
            raise UpstreamStandardError("UPSTREAM_PAYLOAD_TOO_LARGE", f"`{label}` exceeds maximum byte budget")
        try:
            parsed = strict_json_loads(payload)
        except (ASTValidationError, ValueError) as exc:
            raise UpstreamStandardError("UPSTREAM_INVALID_JSON", f"Invalid JSON in `{label}`: {exc}") from exc
    elif isinstance(payload, Mapping):
        parsed = payload
    else:
        raise UpstreamStandardError("UPSTREAM_INVALID_JSON", f"`{label}` must be a JSON string or mapping")
    if not isinstance(parsed, Mapping):
        raise UpstreamStandardError("UPSTREAM_INVALID_JSON", f"`{label}` root must be a JSON object")
    return parsed


@dataclass(frozen=True)
class _XmlNode:
    ns: str
    local: str
    attrs: Tuple[Tuple[str, str, str], ...]
    text: str
    children: Tuple["_XmlNode", ...]
    segments: Tuple[Union[str, "_XmlNode"], ...] = ()

    def attr(self, local_name: str, ns: str = "") -> Optional[str]:
        for a_ns, a_loc, val in self.attrs:
            if a_loc == local_name and a_ns == ns:
                return val
        return None

    def full_text(self) -> str:
        parts: List[str] = []
        stack: List[Union["_XmlNode", str]] = [self]
        while stack:
            cur = stack.pop()
            if isinstance(cur, str):
                parts.append(cur)
            elif cur.segments:
                for seg in reversed(cur.segments):
                    stack.append(seg)
            else:
                for ch in reversed(cur.children):
                    stack.append(ch)
                if cur.text:
                    parts.append(cur.text)
        return "".join(parts)


def _split_expat_name(expanded: str) -> Tuple[str, str]:
    return tuple(expanded.rsplit("\n", 1)) if "\n" in expanded else ("", expanded)  # type: ignore[return-value]


def _safe_parse_xml(raw_xml: str, label: str = "xml") -> _XmlNode:
    """Parses UTF-8 XML via stdlib `expat` while blocking DTD/ENTITY declarations and bounding tree depth/nodes."""
    if not isinstance(raw_xml, str) or not raw_xml.strip():
        raise UpstreamStandardError("XML_EMPTY_PAYLOAD", f"`{label}` must be a non-empty XML string")
    if "\x00" in raw_xml:
        raise UpstreamStandardError("XML_NUL_FORBIDDEN", f"`{label}` contains forbidden NUL character")
    raw_bytes = raw_xml.encode("utf-8")
    if len(raw_bytes) > MAX_UPSTREAM_TEXT_BYTES:
        raise UpstreamStandardError("UPSTREAM_PAYLOAD_TOO_LARGE", f"`{label}` exceeds {MAX_UPSTREAM_TEXT_BYTES} bytes")

    parser = expat.ParserCreate("UTF-8", "\n")
    if hasattr(parser, "SetReparseDeferralEnabled"):
        parser.SetReparseDeferralEnabled(True)

    def _forbid_dtd(*_args: Any) -> None:
        raise UpstreamStandardError("XML_DTD_OR_ENTITY_FORBIDDEN", f"XML DTD and ENTITY declarations are forbidden in `{label}`")

    parser.StartDoctypeDeclHandler = _forbid_dtd
    parser.EntityDeclHandler = _forbid_dtd
    parser.UnparsedEntityDeclHandler = _forbid_dtd
    parser.NotationDeclHandler = _forbid_dtd
    parser.ExternalEntityRefHandler = lambda *_a: (_forbid_dtd(), 0)[1]

    stack: List[List[Any]] = []
    roots: List[_XmlNode] = []
    elem_count = text_bytes = 0

    def _on_start(name: str, attributes: Mapping[str, str]) -> None:
        nonlocal elem_count
        elem_count += 1
        if elem_count > MAX_XML_ELEMENTS:
            raise UpstreamStandardError("XML_ELEMENT_BUDGET_EXCEEDED", f"`{label}` exceeds {MAX_XML_ELEMENTS} XML elements")
        if len(stack) >= MAX_XML_DEPTH:
            raise UpstreamStandardError("XML_DEPTH_EXCEEDED", f"`{label}` exceeds maximum XML nesting depth ({MAX_XML_DEPTH})")
        if len(attributes) > MAX_XML_ATTRS_PER_ELEMENT:
            raise UpstreamStandardError("XML_ATTR_BUDGET_EXCEEDED", f"Element in `{label}` exceeds attribute budget")
        ns, loc = _split_expat_name(name)
        attrs_t = tuple((*_split_expat_name(ak), av) for ak, av in attributes.items())
        stack.append([ns, loc, attrs_t, [], [], []])

    def _on_end(_name: str) -> None:
        ns, loc, attrs_t, txt_chunks, ch_list, seg_list = stack.pop()
        node = _XmlNode(ns=ns, local=loc, attrs=attrs_t, text="".join(txt_chunks), children=tuple(ch_list), segments=tuple(seg_list))
        if stack:
            stack[-1][4].append(node)
            stack[-1][5].append(node)
        else:
            roots.append(node)

    def _on_char(data: str) -> None:
        nonlocal text_bytes
        if stack and data:
            text_bytes += len(data)
            if text_bytes > MAX_UPSTREAM_TEXT_BYTES:
                raise UpstreamStandardError("UPSTREAM_PAYLOAD_TOO_LARGE", f"Decoded character data in `{label}` exceeds budget")
            stack[-1][3].append(data)
            stack[-1][5].append(data)

    parser.StartElementHandler = _on_start
    parser.EndElementHandler = _on_end
    parser.CharacterDataHandler = _on_char

    try:
        parser.Parse(raw_bytes, True)
    except UpstreamStandardError:
        raise
    except expat.ExpatError as exc:
        raise UpstreamStandardError("XML_PARSE_ERROR", f"Malformed XML in `{label}`: {exc}") from exc

    if len(roots) != 1:
        raise UpstreamStandardError("XML_PARSE_ERROR", f"`{label}` did not produce a single XML root element")
    return roots[0]


@dataclass(frozen=True)
class AknLintReport:
    dialect: str
    root_namespace: str
    source_sha256: str
    frbr_work_uri: Optional[str]
    frbr_expression_uri: Optional[str]
    frbr_manifestation_uri: Optional[str]
    lifecycle_dates: Tuple[str, ...]
    external_refs: Tuple[str, ...]
    reglint_report: ReglintReport


def lint_akoma_ntoso_xml(
    raw_xml: str,
    *,
    required_terms: Sequence[str] = (),
    explicit_definition_refs: Optional[Mapping[str, Sequence[str]]] = None,
) -> AknLintReport:
    """Extracts FRBR provenance & clause/definition graphs from Akoma Ntoso XML and runs `reglint`."""
    root = _safe_parse_xml(raw_xml, "akoma_ntoso_xml")
    if root.local != "akomaNtoso" or root.ns not in AKN_ALLOWED_NAMESPACES:
        raise UpstreamStandardError(
            "AKN_UNSUPPORTED_NAMESPACE",
            f"Root must be `<akomaNtoso>` in an approved OASIS AKN namespace, got `{{{root.ns}}}{root.local}`",
        )
    akn_ns = root.ns
    dialect = "AKN-3.1" if (akn_ns.endswith("/3.0") and root.attr("version") == "3.1") else AKN_ALLOWED_NAMESPACES[akn_ns]
    src_sha256 = hashlib.sha256(raw_xml.encode("utf-8")).hexdigest()

    frbr_map: Dict[str, Optional[str]] = {"FRBRWork": None, "FRBRExpression": None, "FRBRManifestation": None}
    lifecycle_dates: List[str] = []
    body_nodes: List[_XmlNode] = []

    walk_stack: List[_XmlNode] = [root]
    while walk_stack:
        cur = walk_stack.pop()
        if cur.ns != akn_ns:
            raise UpstreamStandardError("AKN_UNSUPPORTED_EXTENSION_ELEMENT", f"Foreign XML element `{{{cur.ns}}}{cur.local}` forbidden")
        if cur.local in frbr_map and frbr_map[cur.local] is None:
            uri_v = next((c.attr("value") for c in cur.children if c.local == "FRBRuri" and c.attr("value")), None)
            this_v = next((c.attr("value") for c in cur.children if c.local == "FRBRthis" and c.attr("value")), None)
            frbr_map[cur.local] = uri_v or this_v
        elif cur.local == "eventRef":
            d_attr = (cur.attr("date") or "").strip()
            if _ISO_DATE_ONLY_RE.match(d_attr):
                lifecycle_dates.append(d_attr)
        elif cur.local in ("body", "mainBody", "judgmentBody", "debateBody"):
            body_nodes.append(cur)
        for ch in reversed(cur.children):
            walk_stack.append(ch)

    primary_units: List[_XmlNode] = []
    for bnode in body_nodes:
        bstack = list(reversed(bnode.children))
        while bstack:
            cn = bstack.pop()
            if cn.local in ("article", "section"):
                primary_units.append(cn)
            else:
                bstack.extend(reversed(cn.children))
    if not primary_units:
        primary_units = [
            ch for bnode in body_nodes for ch in bnode.children
            if ch.local in ("paragraph", "clause", "rule") and (ch.attr("eId") or ch.attr("wId"))
        ]

    sub_anchor_owners: Dict[str, List[str]] = {}
    unit_records: List[Tuple[str, _XmlNode]] = []
    for idx, unode in enumerate(primary_units):
        cid = (unode.attr("eId") or unode.attr("wId") or f"unnamed_{unode.local}_{idx + 1}").strip()
        unit_records.append((cid, unode))
        ustack = [unode]
        while ustack:
            sub = ustack.pop()
            for aid in dict.fromkeys((sub.attr(key) or "").strip() for key in ("eId", "wId")):
                if aid:
                    sub_anchor_owners.setdefault(aid, []).append(cid)
            ustack.extend(reversed(sub.children))

    external_refs: List[str] = []
    seen_ext: Set[str] = set()
    clause_entries: List[ClauseEntry] = []

    for cid, unode in unit_records:
        primary_anchors = {(unode.attr(key) or "").strip() for key in ("eId", "wId")}
        ord_refs: List[str] = []
        def_refs: List[str] = list(explicit_definition_refs.get(cid, ())) if explicit_definition_refs else []
        def_terms: List[str] = []
        t_stack: List[Tuple[_XmlNode, bool]] = [(unode, False)]
        while t_stack:
            sub, in_def = t_stack.pop()
            now_in_def = in_def or (sub.local in ("defBody", "definitionBody"))
            if sub.local == "def":
                term_txt = " ".join(sub.full_text().split())
                if term_txt:
                    def_terms.append(term_txt)
            elif sub.local == "ref":
                href = (sub.attr("href") or "").strip()
                if href.startswith("#") and len(href) > 1:
                    frag = href[1:].strip()
                    owners = sub_anchor_owners.get(frag, [])
                    if len(owners) <= 1:
                        target = owners[0] if owners else frag
                        if target != cid or (now_in_def and frag in primary_anchors):
                            (def_refs if now_in_def else ord_refs).append(target)
                elif href and href not in seen_ext:
                    seen_ext.add(href)
                    external_refs.append(href)
            for ch in reversed(sub.children):
                t_stack.append((ch, now_in_def))

        def _prose_without_href_refs(root_n: _XmlNode) -> str:
            parts: List[str] = []
            p_stack: List[Union[_XmlNode, str]] = [root_n]
            while p_stack:
                cur = p_stack.pop()
                if isinstance(cur, str):
                    parts.append(cur)
                elif cur.local == "ref" and (cur.attr("href") or "").strip():
                    parts.append("[ref]")
                elif cur.segments:
                    if cur.local in ("p", "num", "heading", "subheading", "block", "li", "td", "th"):
                        # Keep the prose reference scanner inside each block.
                        parts.append(" | ")
                        p_stack.append(" | ")
                    for seg in reversed(cur.segments):
                        p_stack.append(seg)
                else:
                    for ch in reversed(cur.children):
                        p_stack.append(ch)
                    if cur.text:
                        parts.append(cur.text)
            return " ".join("".join(parts).split())

        clause_entries.append(
            ClauseEntry(
                clause_id=cid,
                text=_prose_without_href_refs(unode),
                refs=tuple(dict.fromkeys(ord_refs)),
                defined_terms=tuple(dict.fromkeys(def_terms)),
                definition_refs=tuple(dict.fromkeys(def_refs)),
            )
        )

    report = lint_clause_document(clause_entries, required_terms=required_terms)
    duplicate_clauses = {d.location_id for d in report.diagnostics if d.code == "REGLINT_DUPLICATE_CLAUSE_ID"}
    duplicate_anchors = tuple(
        ReglintDiagnostic("AKN_DUPLICATE_ELEMENT_ID", aid, f"Anchor `{aid}` identifies {len(owners)} elements.", (aid, *owners))
        for aid, owners in sub_anchor_owners.items() if len(owners) > 1 and aid not in duplicate_clauses
    )
    if duplicate_anchors:
        report = replace(report, is_clean=False, diagnostics=report.diagnostics + duplicate_anchors)
    return AknLintReport(
        dialect=dialect,
        root_namespace=akn_ns,
        source_sha256=src_sha256,
        frbr_work_uri=frbr_map["FRBRWork"],
        frbr_expression_uri=frbr_map["FRBRExpression"],
        frbr_manifestation_uri=frbr_map["FRBRManifestation"],
        lifecycle_dates=tuple(dict.fromkeys(lifecycle_dates)),
        external_refs=tuple(external_refs),
        reglint_report=report,
    )


@dataclass(frozen=True)
class IccmaAfReport:
    format_version: str
    argument_count: int
    attack_count: int
    grounded_extension: Tuple[int, ...]


@dataclass(frozen=True)
class AifAssertedClaim:
    claim_node_id: str
    speaker_id: str
    locution_node_id: str
    claim_text: str


@dataclass(frozen=True)
class AifProjectionReport:
    dialect: str
    node_count: int
    edge_count: int
    projection_complete: bool
    projection_status: str
    claim_conflict_attacks: Tuple[Tuple[str, str], ...]
    grounded_claim_ids: Optional[Tuple[str, ...]]
    asserted_claims: Tuple[AifAssertedClaim, ...]
    unmapped_element_ids: Tuple[str, ...]
    diagnostics: Tuple[UpstreamDiagnostic, ...]


def solve_iccma_af(raw_text: str) -> IccmaAfReport:
    """Parses an ICCMA 2023/2025/2027 `p af <n>` abstract argumentation framework and computes grounded extension."""
    if not isinstance(raw_text, str) or "\x00" in raw_text:
        raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", "AF payload must be a NUL-free UTF-8 string")
    if len(raw_text.encode("utf-8")) > MAX_UPSTREAM_TEXT_BYTES:
        raise UpstreamStandardError("UPSTREAM_PAYLOAD_TOO_LARGE", "AF payload exceeds byte budget")

    num_args: Optional[int] = None
    attacks: List[Tuple[int, int]] = []
    for line_no, raw_ln in enumerate(raw_text.splitlines(), 1):
        stripped = raw_ln.strip()
        if not stripped or stripped.startswith("#"):
            continue
        tokens = stripped.split()
        if tokens[0] == "p":
            if num_args is not None:
                raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", f"Duplicate `p` header on line {line_no}")
            if len(tokens) == 3 and tokens[1] == "aba":
                raise UpstreamStandardError("ICCMA_ABA_NOT_DUNG_AF", "Flat ABA (`p aba <n>`) cannot be read as a direct Dung AF")
            if len(tokens) != 3 or tokens[1] != "af" or not tokens[2].isdigit():
                raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", f"Expected `p af <n>` header on line {line_no}")
            num_args = int(tokens[2])
            if num_args > MAX_AF_ARGUMENTS:
                raise UpstreamStandardError("ICCMA_AF_BUDGET_EXCEEDED", f"`p af {num_args}` exceeds limit ({MAX_AF_ARGUMENTS})")
            continue
        if num_args is None:
            raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", f"Missing `p af <n>` header before line {line_no}")
        if len(tokens) != 2 or not tokens[0].isdigit() or not tokens[1].isdigit():
            raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", f"Malformed attack edge on line {line_no}")
        u_i, v_i = int(tokens[0]), int(tokens[1])
        if not (1 <= u_i <= num_args and 1 <= v_i <= num_args):
            raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", f"Attack `{u_i} {v_i}` out of range `1..{num_args}`")
        attacks.append((u_i, v_i))
        if len(attacks) > MAX_AF_ATTACKS:
            raise UpstreamStandardError("ICCMA_AF_BUDGET_EXCEEDED", f"Attack count exceeds {MAX_AF_ATTACKS}")

    if num_args is None:
        raise UpstreamStandardError("ICCMA_AF_SYNTAX_ERROR", "Missing `p af <n>` header")

    grounded_strs = solve_dung_grounded_extension(
        [str(i) for i in range(1, num_args + 1)],
        [(str(u), str(v)) for u, v in attacks],
    )
    return IccmaAfReport(
        format_version="iccma-af-2025",
        argument_count=num_args,
        attack_count=len(attacks),
        grounded_extension=tuple(sorted(int(s) for s in grounded_strs)),
    )


def project_aif_json(raw_doc: Union[str, Mapping[str, Any]]) -> AifProjectionReport:
    """Imports an AIFdb flat or OVA3-wrapped JSON argument map with strict loss-aware projection guards."""
    doc = _load_json_or_mapping(raw_doc, "aif_json")
    dialect, aif_body = ("OVA3-wrapped", doc["AIF"]) if ("AIF" in doc and isinstance(doc["AIF"], Mapping)) else ("AIFdb-flat", doc)

    raw_nodes, raw_edges, raw_locs = aif_body.get("nodes"), aif_body.get("edges"), aif_body.get("locutions", [])
    if not isinstance(raw_nodes, list) or not isinstance(raw_edges, list) or not isinstance(raw_locs, list):
        raise UpstreamStandardError("AIF_MALFORMED_GRAPH", "AIF JSON requires array `nodes`, `edges`, and optional `locutions`")
    if len(raw_nodes) > MAX_AIF_NODES or len(raw_edges) > MAX_AIF_EDGES or len(raw_locs) > MAX_AIF_NODES:
        raise UpstreamStandardError("AIF_BUDGET_EXCEEDED", "AIF graph exceeds bounded node/edge limits")

    nodes_by_id: Dict[str, Tuple[str, str]] = {}
    for idx, n in enumerate(raw_nodes):
        if not isinstance(n, Mapping) or "nodeID" not in n or "type" not in n:
            raise UpstreamStandardError("AIF_MALFORMED_GRAPH", f"`nodes[{idx}]` missing `nodeID` or `type`")
        nid, ntype = str(n["nodeID"]).strip(), str(n["type"]).strip()
        if not nid or ntype not in AIF_ALLOWED_NODE_TYPES:
            raise UpstreamStandardError("AIF_UNSUPPORTED_NODE_TYPE", f"Invalid AIF node `{nid}` with type `{ntype}`")
        if nid in nodes_by_id:
            raise UpstreamStandardError("AIF_DUPLICATE_NODE_ID", f"Duplicate AIF `nodeID`: `{nid}`")
        nodes_by_id[nid] = (ntype, str(n.get("text", "")))

    in_edges: Dict[str, List[str]] = {nid: [] for nid in nodes_by_id}
    out_edges: Dict[str, List[str]] = {nid: [] for nid in nodes_by_id}
    diags: List[UpstreamDiagnostic] = []
    unmapped: List[str] = []
    for idx, e in enumerate(raw_edges):
        if not isinstance(e, Mapping) or "fromID" not in e or "toID" not in e:
            raise UpstreamStandardError("AIF_MALFORMED_GRAPH", f"`edges[{idx}]` missing `fromID` or `toID`")
        u_id, v_id = str(e["fromID"]).strip(), str(e["toID"]).strip()
        if u_id not in nodes_by_id or v_id not in nodes_by_id:
            raise UpstreamStandardError("AIF_DANGLING_EDGE", f"Edge `{u_id} -> {v_id}` references missing node")
        source, target = nodes_by_id[u_id][0], nodes_by_id[v_id][0]
        # Argument schemes are checked below with all their incident edges.
        if (source not in _AIF_ARGUMENT_SCHEMES and target not in _AIF_ARGUMENT_SCHEMES
                and (source, target) not in _AIF_DIALOGUE_EDGES):
            eid = str(e.get("edgeID", f"edges[{idx}]"))
            unmapped.append(eid)
            diags.append(UpstreamDiagnostic("AIF_UNMAPPED_EDGE", "WARNING", eid, f"Unsupported AIF edge {source} -> {target}.", (u_id, v_id)))
        out_edges[u_id].append(v_id)
        in_edges[v_id].append(u_id)

    loc_speakers: Dict[str, str] = {}
    for loc in raw_locs:
        if isinstance(loc, Mapping):
            lnid = str(loc.get("nodeID", "")).strip()
            pid_raw = loc.get("personID") if loc.get("personID") is not None else loc.get("participantID")
            pid = str(pid_raw).strip() if pid_raw is not None else ""
            if lnid and pid and loc_speakers.setdefault(lnid, pid) != pid:
                raise UpstreamStandardError("AIF_CONFLICTING_LOCUTION_SPEAKER", f"Locution `{lnid}` has conflicting speaker IDs")

    direct_attacks: List[Tuple[str, str]] = []
    lossless = not unmapped

    for nid, (ntype, _) in nodes_by_id.items():
        if ntype == "PA":
            lossless = False
            unmapped.append(nid)
            diags.append(UpstreamDiagnostic("AIF_UNMAPPED_PREFERENCE_NODE", "WARNING", nid, f"Preference node `{nid}` withheld from flat Dung projection.", (nid,)))
        elif ntype == "RA":
            lossless = False
            unmapped.append(nid)
            diags.append(UpstreamDiagnostic("AIF_UNMAPPED_INFERENCE_NODE", "WARNING", nid, f"Inference support node `{nid}` cannot be losslessly flattened into pure-conflict Dung AF.", (nid,)))
        elif ntype == "MA":
            lossless = False
            unmapped.append(nid)
            diags.append(UpstreamDiagnostic("AIF_UNMAPPED_REPHRASE_NODE", "WARNING", nid, f"Rephrase node `{nid}` withheld from flat Dung projection.", (nid,)))
        elif ntype == "CA":
            srcs, dsts = in_edges[nid], out_edges[nid]
            if not srcs or not dsts or any(nodes_by_id[x][0] != "I" for x in (*srcs, *dsts)):
                lossless = False
                unmapped.append(nid)
                diags.append(UpstreamDiagnostic("AIF_UNMAPPED_SCHEME_TARGET_CONFLICT", "WARNING", nid, f"Conflict `{nid}` targets non-I node(s); refusing unsound `CA -> RA` flattening.", (nid, *srcs, *dsts)))
            elif len(srcs) != 1 or len(dsts) != 1:
                lossless = False
                unmapped.append(nid)
                diags.append(UpstreamDiagnostic("AIF_UNMAPPED_HYPEREDGE_CONFLICT", "WARNING", nid, f"Conflict `{nid}` connects {len(srcs)}->{len(dsts)} nodes; refusing lossy hyperedge flattening.", (nid, *srcs, *dsts)))
            else:
                direct_attacks.append((srcs[0], dsts[0]))
        elif ntype == "L" and nid not in loc_speakers:
            diags.append(UpstreamDiagnostic("AIF_UNBOUND_LOCUTION_SPEAKER", "NOTICE", nid, f"Locution `{nid}` has no bound `personID`.", (nid,)))

    asserted = [
        AifAssertedClaim(i_id, loc_speakers[l_id], l_id, nodes_by_id[i_id][1])
        for nid, (ntype, ntext) in nodes_by_id.items()
        if ntype == "YA" and ntext.strip() in AIF_ASSERTING_ANCHORS
        for l_id in in_edges[nid] if nodes_by_id[l_id][0] == "L" and l_id in loc_speakers
        for i_id in out_edges[nid] if nodes_by_id[i_id][0] == "I"
    ]
    i_nodes = sorted(nid for nid, (nt, _) in nodes_by_id.items() if nt == "I")
    dedup_attacks = tuple(dict.fromkeys(direct_attacks))
    return AifProjectionReport(
        dialect=dialect,
        node_count=len(nodes_by_id),
        edge_count=len(raw_edges),
        projection_complete=lossless,
        projection_status="LOSSLESS_CLAIM_CONFLICT_PROJECTION" if lossless else "PARTIAL_LOSSY_PROJECTION",
        claim_conflict_attacks=dedup_attacks,
        grounded_claim_ids=solve_dung_grounded_extension(i_nodes, dedup_attacks) if lossless else None,
        asserted_claims=tuple(asserted),
        unmapped_element_ids=tuple(unmapped),
        diagnostics=tuple(diags),
    )
