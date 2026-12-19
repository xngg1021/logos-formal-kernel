"""Public-entry regressions for the v0.9.0 upstream adapters."""
from decimal import Context, Decimal, Inexact, Overflow, localcontext
from xml.sax.saxutils import escape

import pytest

from logos_engine.upstream_core import UpstreamStandardError, lint_akoma_ntoso_xml, project_aif_json
from logos_engine.upstream_dmn import analyze_dmn_decision_table
from logos_engine.upstream_xbrl import XBRL_JSON_DOCUMENT_TYPE, audit_xbrl_json_calculations


def _fact(concept, value, decimals=None, unit="c:USD"):
    dims = {"concept": f"f:{concept}", "entity": "f:Example", "period": "2025-12-31T00:00:00"}
    if unit is not None:
        dims["unit"] = unit
    fact = {"value": value, "dimensions": dims}
    if decimals is not None:
        fact["decimals"] = decimals
    return fact


def _audit(facts, weights=(("A", "1"),), mode="round_to_nearest"):
    info = {"documentType": XBRL_JSON_DOCUMENT_TYPE, "namespaces": {"f": "urn:f", "c": "http://www.xbrl.org/2003/iso4217"}}
    items = [{"concept": f"f:{name}", "weight": weight} for name, weight in weights]
    rule = {"rule_id": "r", "total_concept": "f:T", "require_all_items": True, "items": items}
    return audit_xbrl_json_calculations({"documentInfo": info, "facts": facts},
                                        {"manifest_id": "m", "version": "1", "rounding_mode": mode, "rules": [rule]})


@pytest.mark.parametrize("delta", [-1, 0, 1])
def test_large_exact_product_distinguishes_adjacent_totals(delta):
    n = 10**33 - 1
    product = n * n
    result = _audit({"a": _fact("A", str(n)), "t": _fact("T", str(product + delta))}, (("A", str(n)),))
    binding, = result.bindings
    assert result.is_consistent == (delta == 0)
    assert binding.computed_point_sum == str(product) and binding.point_discrepancy == str(delta)
    assert binding.sum_interval == f"[{product}, {product}]"


@pytest.mark.parametrize("exponent", [4096, -4096])
def test_large_weighted_terms_can_cancel_after_an_exact_unit(exponent):
    value = f"1e{exponent}"
    facts = {"a": _fact("A", value), "b": _fact("B", "1"), "c": _fact("C", value), "t": _fact("T", "1")}
    with localcontext(Context(prec=1, Emin=-2, Emax=2, traps=[Inexact, Overflow])):
        report = _audit(facts, (("A", value), ("B", "1"), ("C", "-" + value)))
    assert report.is_consistent and Decimal(report.bindings[0].computed_point_sum) == 1


@pytest.mark.parametrize(("rounded", "exact", "mode", "ok"), [
    ("1", "1.5", "round_to_nearest", True), ("2", "1.5", "round_to_nearest", True),
    ("1", "2", "truncate", False), ("-1", "-2", "truncate", False),
])
def test_duplicate_consistency_uses_interval_endpoints(rounded, exact, mode, ok):
    result = _audit({"a": _fact("A", rounded, 0), "d": _fact("A", exact), "t": _fact("T", exact)}, mode=mode)
    assert result.is_consistent == ok and result.checked_binding_count == int(ok)
    assert ("XBRL_INCONSISTENT_DUPLICATE_FACT" in {d.code for d in result.diagnostics}) == (not ok)


@pytest.mark.parametrize("mode", ["round_to_nearest", "truncate"])
def test_pure_numeric_facts_bind_separately_from_currency_and_cover_text(mode):
    facts = {"exact": _fact("A", "2", unit=None), "pure": _fact("A", "2", 0, None),
             "pt": _fact("T", "2", 0, None), "usd": _fact("A", "7"), "ut": _fact("T", "7"),
             "cover": _fact("Cover", "007", unit=None), "flag": _fact("Flag", True, unit=None)}
    for ordered in (facts, dict(reversed(facts.items()))):
        result = _audit(ordered, mode=mode)
        assert result.is_consistent and result.checked_binding_count == 2
        assert {frozenset(b.component_fact_ids) for b in result.bindings} == {frozenset(("exact", "pure")), frozenset(("usd",))}
    for name in ("Cover", "Flag"):
        assert "XBRL_MISSING_UNIT_DIMENSION" in {d.code for d in _audit(facts, ((name, "1"),)).diagnostics}
    facts["exact"] = _fact("A", None, unit=None)
    assert "XBRL_INCONSISTENT_DUPLICATE_FACT" in {d.code for d in _audit(facts).diagnostics}


def _table(kind, entries, domain="-", *, cdata=False, policy="UNIQUE", outputs=None):
    def text(value):
        return "<text>" + ("<![CDATA[" + value + "]]>" if cdata else escape(value)) + "</text>"

    rows = []
    for i, entry in enumerate(entries):
        output = outputs[i] if outputs is not None else '"ok"'
        rows.append(f'<rule id="r{i}"><inputEntry>{text(entry)}</inputEntry><outputEntry>{text(output)}</outputEntry></rule>')
    return analyze_dmn_decision_table(
        '<definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/"><decision id="d">'
        f'<decisionTable hitPolicy="{policy}"><input><inputExpression typeRef="{kind}"><text>x</text></inputExpression>'
        f'<inputValues>{text(domain)}</inputValues></input><output typeRef="string"/>'
        + "".join(rows) + "</decisionTable></decision></definitions>")


def test_xml_entities_cdata_and_literal_spaces_preserve_table_meaning():
    for cdata in (False, True):
        assert _table("integer", ("<=1", ">1"), cdata=cdata).is_valid
        assert _table("string", ('"A  B"', '"A B"'), '"A  B","A B"', cdata=cdata).is_valid


@pytest.mark.parametrize("kind", ["integer", "number"])
def test_complement_of_overlapping_left_rays(kind):
    for union in ("<0,<1", "<1,<0", "<1,<1"):
        assert _table(kind, (f"not({union})", "<1")).is_valid


@pytest.mark.parametrize("n", [10**28, -(10**110)])
def test_integer_partition_returns_the_exact_missing_value(n):
    with localcontext(Context(prec=2, Emin=-3, Emax=3, traps=[Inexact, Overflow])):
        result = _table("integer", (str(n), str(n + 2)), f"[{n}..{n + 2}]")
    assert not result.is_valid and result.atomic_cell_count == 3
    gap, = [d for d in result.diagnostics if d.code == "DMN_COVERAGE_GAP"]
    assert gap.witness_items == (f"x={n + 1}",)


def _lint(body, required_terms=()):
    return lint_akoma_ntoso_xml('<akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0">'
                                f"<act><body>{body}</body></act></akomaNtoso>", required_terms=required_terms).reglint_report


def test_inline_markup_preserves_reference_words_digits_and_paragraph_boundaries():
    result = _lint('<article eId="a"><p>Sec<i>tion</i> <b>2</b>879.</p><p>Section</p><p>3</p></article>')
    assert [d.witness_items for d in result.diagnostics] == [("a", "Section 2879")]
    assert _lint('<article eId="a"><p><def>advance\n <i>notice</i></def></p></article>', ("advance notice",)).is_clean


def test_duplicate_anchors_count_elements_and_preserve_aliases_on_one_element():
    child = '<paragraph eId="p" wId="p"/>'
    link = '<article eId="b"><p><ref href="#p">see</ref></p></article>'
    assert _lint(f'<article eId="a">{child}</article>{link}').is_clean
    for suffix in ("", link):
        result = _lint(f'<article eId="a">{child}{child}</article>{suffix}')
        assert not result.is_clean
        assert [(d.code, d.witness_items) for d in result.diagnostics] == [("AKN_DUPLICATE_ELEMENT_ID", ("p", "a", "a"))]


def test_definition_self_reference_preserved_without_treating_navigation_as_a_cycle():
    article = '<article eId="a" wId="alias"><paragraph eId="p"/>{}</article>'
    link = '<p><ref href="#alias">see</ref></p>'
    cycle, = _lint(article.format("<defBody>" + link + "</defBody>")).diagnostics
    assert cycle.code == "REGLINT_CIRCULAR_REF_CHAIN" and cycle.witness_items == ("a", "a")
    assert not _lint(article.format(link)).diagnostics
    assert not _lint(article.format('<defBody><p><ref href="#p">here</ref></p></defBody>')).diagnostics


def test_direct_claim_edge_withholds_grounded_verdict_and_identifies_unmapped_edge():
    nodes = [{"nodeID": "a", "type": "I"}, {"nodeID": "b", "type": "I"}, {"nodeID": "c", "type": "CA"}]
    edges = [{"fromID": "a", "toID": "c"}, {"fromID": "c", "toID": "b"}]
    assert project_aif_json({"nodes": nodes, "edges": edges}).grounded_claim_ids == ("a",)
    result = project_aif_json({"nodes": nodes, "edges": edges + [{"edgeID": "e", "fromID": "b", "toID": "a"}]})
    assert result.projection_status == "PARTIAL_LOSSY_PROJECTION" and result.grounded_claim_ids is None
    assert result.claim_conflict_attacks == (("a", "b"),) and result.unmapped_element_ids == ("e",)


@pytest.mark.parametrize(("plain", "escaped"), [('"A"', r'"\u0041"'), ('"😀"', r'"\uD83D\uDE00"')])
def test_unicode_escape_matches_same_input_and_output_as_a_literal(plain, escaped):
    result = _table("string", (plain, escaped), plain)
    overlap, = result.diagnostics
    assert overlap.code == "DMN_UNIQUE_OVERLAP" and overlap.witness_items[:2] == ("r0", "r1")
    assert _table("string", ("-", "-"), policy="ANY", outputs=(plain, escaped)).is_valid
    assert _table("string", ('"A"', r'"\\u0041"'), r'"A","\\u0041"').is_valid


@pytest.mark.parametrize("invalid", [r'"\z"', r'"\u12"', r'"\uD800"', r'"\uDC00"'])
def test_invalid_string_escape_is_rejected(invalid):
    with pytest.raises(UpstreamStandardError) as error:
        _table("string", (invalid,))
    assert error.value.code == "DMN_UNSUPPORTED_SFEEL_TEST"


def test_purification_distinguishes_homographs_and_preserves_public_triples():
    from logos_engine import Atom, Says, check_conservative_purification, evaluate_purification_conservativity
    from logos_engine.json_ast import formula_to_dict
    from logos_engine.mcp_server import dispatch_tool_call

    a, b = Says("E@t", Atom("p")), Says("E", Atom("p"), "t")
    assert a != b and str(a) == str(b)
    status, cm, message = evaluate_purification_conservativity([a, b], [a])
    assert status == "OVERCOMMITTED" and cm and f"#1 `{b}`" in message
    assert check_conservative_purification([a, b], [a]) == (False, cm, message)
    for mode, src, pur, expected in [
        ("disjunction_readings", [a, b, b], [a], (1, [1, 2])),
        ("disjunction_readings", [b, a], [a], (0, [0])),
        ("disjunction_readings", [a], [a], (None, [])),
        ("conjunction", [a], [b], (None, [])),
        ("conjunction", [a], [], (None, [])),
    ]:
        result = dispatch_tool_call("logos_check_purification", {
            "list_semantics": mode, "source_formulas": list(map(formula_to_dict, src)),
            "purified_formulas": list(map(formula_to_dict, pur)),
        })
        assert (result["source_reading_index"], result["satisfied_source_reading_indices"]) == expected


def test_purification_budget_omits_witness_but_retains_first_offending_index():
    from logos_engine import Atom, Const, ForAll, Not
    from logos_engine.json_ast import formula_to_dict
    from logos_engine.mcp_server import dispatch_tool_call

    p, q = Atom("p"), Atom("q", (Const("a", "E"), Const("b", "E")))
    deep = Not(p)
    for i in range(18):
        deep = ForAll(f"x{i}", "E", deep)
    result = dispatch_tool_call("logos_check_purification", {
        "list_semantics": "disjunction_readings", "source_formulas": list(map(formula_to_dict, (p, q, deep))),
        "purified_formulas": [formula_to_dict(p)],
    })
    assert not result["conservative"] and result["countermodel"] is None
    assert result["source_reading_index"] == 1 and result["satisfied_source_reading_indices"] == []


@pytest.mark.parametrize("pair,point", [
    ((("10", 0), ("10.4", 1)), "10.4"),
    ((("10", 0), ("10.4", "INF")), "10.4"),
    ((("10.4", "INF"), ("10.40", None)), "10.40"),
    ((("-0", 0), ("0", 0)), "0"),
])
def test_duplicate_points_ignore_insertion_order(pair, point):
    facts = {k + str(i): _fact(k, *v) for k in ("T", "A") for i, v in enumerate(pair)}
    for ordered in (facts, dict(reversed(facts.items()))):
        binding, = _audit(ordered).bindings
        assert binding.reported_total == binding.computed_point_sum == point
        assert Decimal(binding.point_discrepancy) == 0


def test_binding_status_separates_vacuity_verified_results_and_errors():
    report = _audit({"a": _fact("A", "2")})
    assert report.is_consistent and report.checked_binding_count == 0
    assert report.binding_status == "NO_APPLICABLE_BINDINGS"
    assert [(d.code, d.severity, d.location_id) for d in report.diagnostics] == [
        ("XBRL_NO_APPLICABLE_BINDINGS", "NOTICE", "m")]
    empty = audit_xbrl_json_calculations({"documentInfo": {"documentType": XBRL_JSON_DOCUMENT_TYPE}, "facts": {}},
                                         {"manifest_id": "m", "version": "1", "rules": []})
    assert empty.binding_status == "NO_APPLICABLE_BINDINGS" and not empty.diagnostics
    error = _audit({"t": _fact("T", "1")})
    assert error.binding_status == "INCONSISTENT" and [d.severity for d in error.diagnostics] == ["ERROR"]
    for total, status in (("1", "VERIFIED_BINDINGS"), ("2", "INCONSISTENT")):
        assert _audit({"t": _fact("T", total), "a": _fact("A", "1")}).binding_status == status


def test_expanded_dimension_names_determine_context_order():
    a, t = _fact("A", "1"), _fact("T", "2")
    a["dimensions"]["a:Axis"], t["dimensions"]["z:Axis"] = "a:M", "z:M"
    info = {"documentType": XBRL_JSON_DOCUMENT_TYPE, "namespaces": {"f": "urn:f", "c": "urn:c", "a": "urn:x", "z": "urn:x"}}
    rule = {"rule_id": "r", "total_concept": "f:T", "items": [{"concept": "f:A"}]}
    report = audit_xbrl_json_calculations({"documentInfo": info, "facts": {"a": a, "t": t}},
                                         {"manifest_id": "m", "version": "1", "rules": [rule]})
    assert report.checked_binding_count == 1 and not report.is_consistent


def test_dmn_string_gap_witness_is_outside_the_covered_set():
    import json

    result = _table("string", ('"__other__","__other___"',))
    gap, = result.diagnostics
    assert gap.code == "DMN_COVERAGE_GAP"
    assert json.loads(gap.witness_items[0].removeprefix("x=")) not in {"__other__", "__other___"}


def test_akn_cli_hashes_original_crlf_bytes(tmp_path, capsys):
    import hashlib
    import json
    from logos_engine.cli import main

    path = tmp_path / "act.xml"
    path.write_bytes(b'<akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0">\r\n'
                     b'<act><body><article eId="a"><p>Text.</p></article></body></act></akomaNtoso>')
    assert main(["--lint-akn", str(path)]) == 0
    assert json.loads(capsys.readouterr().out)["source_sha256"] == hashlib.sha256(path.read_bytes()).hexdigest()
