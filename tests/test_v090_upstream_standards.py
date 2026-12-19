# -*- coding: utf-8 -*-
"""TDD regression and conformance suite for Logos Formal Kernel v0.9.0 upstream standards & P3 repair."""
from __future__ import annotations

import logos_engine as lg
from logos_engine.l0_calculus import eval_in_model


def test_p3_purification_overcommitted_names_exact_satisfied_source_reading():
    """Verify that `evaluate_purification_conservativity` always names a source reading
    that actually evaluates to True in the returned full-vocabulary countermodel."""
    x = lg.Var("x", "S")
    c = lg.Const("c", "S")
    s0_all_u = lg.ForAll("x", "S", lg.Atom("U", (x,)))
    s1_not_uc = lg.Not(lg.Atom("U", (c,)))
    s0_contradict_with_c = lg.And(s0_all_u, lg.Not(lg.Atom("U", (c,))))
    target_q = lg.Atom("Q", ())

    # Case A: original v0.8.0 P3 shape [∀x:S U(x), ¬U(c:S)] vs [Q], plus an unsatisfiable-when-expanded s0
    for src_list in ([s0_all_u, s1_not_uc], [s0_contradict_with_c, s1_not_uc]):
        status, cm, msg = lg.evaluate_purification_conservativity(src_list, [target_q])
        assert status == "OVERCOMMITTED"
        assert cm is not None
        assert eval_in_model(cm, cm.root_world, target_q, strict_vocabulary=True) is False
        satisfied_sources = [
            sf for sf in src_list
            if eval_in_model(cm, cm.root_world, sf, strict_vocabulary=True) is True
        ]
        assert satisfied_sources, "Countermodel must satisfy at least one source reading"
        assert any(f"`{sf}`" in msg for sf in satisfied_sources), (
            f"Diagnostic message named a source reading that is FALSE in the returned countermodel: {msg!r}"
        )


def test_xbrl_json_calculations_1_1_intervals_duplicates_and_truncation():
    """Verify xBRL-JSON 1.0 + Calculations 1.1 exact interval reconciliation, duplicate-fact gates,
    negative-weight open/closed endpoint flipping, QName expansion, and nil/over-precision rejection."""
    from logos_engine.upstream_core import (
        UpstreamStandardError,
        lint_akoma_ntoso_xml,
        project_aif_json,
        solve_iccma_af,
    )
    from logos_engine.upstream_dmn import analyze_dmn_decision_table
    from logos_engine.upstream_xbrl import audit_xbrl_json_calculations

    # 1. ESEF-style rounded balance sheet (decimals = -6) with duplicate Equity fact & distinct QName prefix
    esef_doc = {
        "documentInfo": {
            "documentType": "https://xbrl.org/2021/xbrl-json",
            "namespaces": {
                "ifrs": "https://xbrl.ifrs.org/taxonomy/2025/ifrs-full",
                "lei": "http://standards.iso.org/iso/17442",
                "iso4217": "http://www.xbrl.org/2003/iso4217",
            },
        },
        "facts": {
            "f_eq_1": {
                "value": "82120000000",
                "decimals": -6,
                "dimensions": {
                    "concept": "ifrs:Equity",
                    "entity": "lei:549300LKT9PW7ZIBDF31",
                    "period": "2026-01-01T00:00:00",
                    "unit": "iso4217:EUR",
                },
            },
            "f_eq_dup": {
                "value": "82120000000",
                "decimals": -6,
                "dimensions": {
                    "concept": "ifrs:Equity",
                    "entity": "lei:549300LKT9PW7ZIBDF31",
                    "period": "2026-01-01T00:00:00",
                    "unit": "iso4217:EUR",
                },
            },
            "f_ncl": {
                "value": "46850000000",
                "decimals": -6,
                "dimensions": {
                    "concept": "ifrs:NoncurrentLiabilities",
                    "entity": "lei:549300LKT9PW7ZIBDF31",
                    "period": "2026-01-01T00:00:00",
                    "unit": "iso4217:EUR",
                },
            },
            "f_cl": {
                "value": "66182000000",
                "decimals": -6,
                "dimensions": {
                    "concept": "ifrs:CurrentLiabilities",
                    "entity": "lei:549300LKT9PW7ZIBDF31",
                    "period": "2026-01-01T00:00:00",
                    "unit": "iso4217:EUR",
                },
            },
            "f_tot": {
                # 82120 + 46850 + 66182 = 195152M, while total rounds to 195153M — still compatible under decimals=-6!
                "value": "195153000000",
                "decimals": -6,
                "dimensions": {
                    "concept": "ifrs:EquityAndLiabilities",
                    "entity": "lei:549300LKT9PW7ZIBDF31",
                    "period": "2026-01-01T00:00:00",
                    "unit": "iso4217:EUR",
                },
            },
        },
    }
    manifest = {
        "manifest_id": "esef-bs-v1",
        "version": "1.0",
        "rounding_mode": "round_to_nearest",
        "namespaces": {"ias": "https://xbrl.ifrs.org/taxonomy/2025/ifrs-full"},
        "rules": [
            {
                "rule_id": "eq_and_liab_rollup",
                "total_concept": "ias:EquityAndLiabilities",
                "require_all_items": True,
                "items": [
                    {"concept": "ias:Equity", "weight": "1"},
                    {"concept": "ias:NoncurrentLiabilities", "weight": "1"},
                    {"concept": "ias:CurrentLiabilities", "weight": "1"},
                ],
            }
        ],
    }
    rep_ok = audit_xbrl_json_calculations(esef_doc, manifest)
    assert rep_ok.is_consistent is True
    assert rep_ok.checked_binding_count == 1
    assert any(d.code == "XBRL_DUPLICATE_FACT_MERGED" for d in rep_ok.diagnostics)

    # 2. Perseus-style 12-item sum (sum=48.138, [48.1320, 48.1440]) vs annual 48.145 ([48.1445, 48.1455]) -> INCONSISTENT;
    #    touching single endpoint 48.1445 with decimals=4? Or annual=48.144 (decimals=3 -> [48.1435, 48.1445]) -> CONSISTENT
    ns_p = {"eg": "https://example.org/perseus", "lei": "http://standards.iso.org/iso/17442", "u": "https://example.org/u"}
    dims_base = {"entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-01-01T00:00:00/2026-01-01T00:00:00", "unit": "u:tCO2e"}
    month_vals = ["4.011"] * 6 + ["4.012"] * 6  # exact sum = 48.138; each d=3 has ±0.0005 -> sum interval [48.1320, 48.1440]
    p_facts = {
        f"m{i}": {"value": v, "decimals": 3, "dimensions": {"concept": f"eg:M{i}", **dims_base}}
        for i, v in enumerate(month_vals, 1)
    }
    p_facts["tot"] = {"value": "48.145", "decimals": 3, "dimensions": {"concept": "eg:AnnualTotal", **dims_base}}
    p_rules = {
        "manifest_id": "perseus-v1",
        "version": "1.0",
        "rounding_mode": "round_to_nearest",
        "namespaces": ns_p,
        "rules": [
            {
                "rule_id": "annual_sum",
                "total_concept": "eg:AnnualTotal",
                "require_all_items": True,
                "items": [{"concept": f"eg:M{i}", "weight": "1"} for i in range(1, 13)],
            }
        ],
    }
    rep_bad = audit_xbrl_json_calculations({"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": p_facts}, p_rules)
    assert rep_bad.is_consistent is False
    assert any(d.code == "XBRL_CALCULATION_INCONSISTENT" for d in rep_bad.diagnostics)

    # Single-endpoint touch: 11 items of d=3 (±0.0055) + 1 item of d=4 (±0.00005)? Simpler: 2 items d=0: 10 ([9.5,10.5]) + 20 ([19.5,20.5]) = [29.0, 31.0]; total=32 (d=0 -> [31.5,32.5]) fails, total=31.5 (d="INF" -> [31.0,31.0] if total="31") touches endpoint 31.0!
    touch_facts = {
        "a": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "b": {"value": "20", "decimals": 0, "dimensions": {"concept": "eg:B", **dims_base}},
        "t": {"value": "31", "dimensions": {"concept": "eg:T", **dims_base}},  # omitted decimals -> INF exact point [31, 31]
    }
    touch_rules = {
        "manifest_id": "touch-v1",
        "version": "1.0",
        "rounding_mode": "round_to_nearest",
        "namespaces": ns_p,
        "rules": [{"rule_id": "r_touch", "total_concept": "eg:T", "items": [{"concept": "eg:A", "weight": "1"}, {"concept": "eg:B", "weight": "1"}]}],
    }
    assert audit_xbrl_json_calculations({"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": touch_facts}, touch_rules).is_consistent is True

    # 3. Truncate mode + negative weight open-endpoint boundary:
    #    Assets=10 (d=0 -> [10, 11)), Liab=12 (d=0 -> [12, 13)), weight=-1 -> (-13, -12]; sum = (-3, -1).
    #    Net=0 (d=0 -> (-1, 1)). Open (-3, -1) and open (-1, 1) do NOT intersect at -1!
    trunc_facts = {
        "ass": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:Assets", **dims_base}},
        "lia": {"value": "12", "decimals": 0, "dimensions": {"concept": "eg:Liab", **dims_base}},
        "net": {"value": "0", "decimals": 0, "dimensions": {"concept": "eg:Net", **dims_base}},
    }
    trunc_rules = {
        "manifest_id": "trunc-v1",
        "version": "1.0",
        "rounding_mode": "truncate",
        "namespaces": ns_p,
        "rules": [
            {
                "rule_id": "net_assets",
                "total_concept": "eg:Net",
                "items": [{"concept": "eg:Assets", "weight": "1"}, {"concept": "eg:Liab", "weight": "-1"}],
            }
        ],
    }
    rep_trunc = audit_xbrl_json_calculations({"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": trunc_facts}, trunc_rules)
    assert rep_trunc.is_consistent is False
    assert any(d.code == "XBRL_CALCULATION_INCONSISTENT" for d in rep_trunc.diagnostics)

    # 4. Duplicate fact conflict (10 vs 11 at d=0), over-precise decimal ("12.34" at d=0), nil fact not treated as zero, wrong documentType
    dup_conflict_facts = {
        "f1": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "f2": {"value": "11", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "ft": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:T", **dims_base}},
    }
    rep_dup_bad = audit_xbrl_json_calculations(
        {"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": dup_conflict_facts},
        {"manifest_id": "m", "version": "1", "rounding_mode": "round_to_nearest", "namespaces": ns_p, "rules": [{"rule_id": "r", "total_concept": "eg:T", "items": [{"concept": "eg:A", "weight": "1"}]}]},
    )
    assert rep_dup_bad.is_consistent is False
    assert any(d.code == "XBRL_INCONSISTENT_DUPLICATE_FACT" for d in rep_dup_bad.diagnostics)

    over_prec_facts = {
        "f1": {"value": "12.34", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "ft": {"value": "12", "decimals": 0, "dimensions": {"concept": "eg:T", **dims_base}},
    }
    rep_over = audit_xbrl_json_calculations(
        {"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": over_prec_facts},
        {"manifest_id": "m", "version": "1", "rounding_mode": "round_to_nearest", "namespaces": ns_p, "rules": [{"rule_id": "r", "total_concept": "eg:T", "items": [{"concept": "eg:A", "weight": "1"}]}]},
    )
    assert rep_over.is_consistent is False
    assert any(d.code == "XBRL_FACT_EXCEEDS_DECLARED_DECIMALS" for d in rep_over.diagnostics)

    nil_facts = {
        "fa": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "fb": {"value": None, "dimensions": {"concept": "eg:B", **dims_base}},
        "ft": {"value": "10", "decimals": 0, "dimensions": {"concept": "eg:T", **dims_base}},
    }
    rep_nil = audit_xbrl_json_calculations(
        {"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": nil_facts},
        {
            "manifest_id": "m",
            "version": "1",
            "rounding_mode": "round_to_nearest",
            "namespaces": ns_p,
            "rules": [{"rule_id": "r", "total_concept": "eg:T", "require_all_items": True, "items": [{"concept": "eg:A", "weight": "1"}, {"concept": "eg:B", "weight": "1"}]}],
        },
    )
    assert rep_nil.is_consistent is False
    assert any(d.code == "XBRL_MISSING_REQUIRED_COMPONENT" for d in rep_nil.diagnostics)

    try:
        audit_xbrl_json_calculations({"documentInfo": {"documentType": "https://example.org/not-xbrl", "namespaces": ns_p}, "facts": {}}, touch_rules)
        assert False, "Expected UpstreamStandardError for wrong documentType"
    except UpstreamStandardError as exc:
        assert exc.code == "XBRL_INVALID_DOCUMENT_TYPE"

    # Mixed OIM 1.0 report containing non-numeric string facts (no `unit` dimension) alongside numeric facts
    mixed_oim_facts = {
        "f_entity_name": {
            "value": "Acme Widgets Ltd",
            "dimensions": {"concept": "eg:EntityCurrentLegalName", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00"},
        },
        "f_a": {"value": "40", "decimals": 0, "dimensions": {"concept": "eg:A", **dims_base}},
        "f_t": {"value": "40", "decimals": 0, "dimensions": {"concept": "eg:T", **dims_base}},
    }
    rep_mixed = audit_xbrl_json_calculations(
        {"documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p}, "facts": mixed_oim_facts},
        {"manifest_id": "m", "version": "1", "rounding_mode": "round_to_nearest", "namespaces": ns_p, "rules": [{"rule_id": "r", "total_concept": "eg:T", "items": [{"concept": "eg:A", "weight": "1"}]}]},
    )
    assert rep_mixed.is_consistent is True and rep_mixed.fact_count == 3 and rep_mixed.checked_binding_count == 1

    # Non-numeric fact illegally specifying `decimals` or referenced in a calculation rule must fail closed
    try:
        audit_xbrl_json_calculations(
            {
                "documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_p},
                "facts": {"f_bad_str": {"value": "Acme", "decimals": 0, "dimensions": {"concept": "eg:Name", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00"}}},
            },
            {"manifest_id": "m", "version": "1", "rounding_mode": "round_to_nearest", "namespaces": ns_p, "rules": []},
        )
        assert False, "Expected XBRL_NON_NUMERIC_WITH_DECIMALS"
    except UpstreamStandardError as exc:
        assert exc.code == "XBRL_NON_NUMERIC_WITH_DECIMALS"


def test_akoma_ntoso_3_1_and_senate_csd03_linting_and_xml_entity_blocking():
    """Verify AKN 3.0/3.1/CSD03 namespace handling, FRBR extraction, child-anchor resolution,
    ordinary-ref vs definition-cycle separation, external URI preservation, and DTD/entity blocking."""
    from logos_engine.upstream_core import UpstreamStandardError, lint_akoma_ntoso_xml

    # 1. DTD / Entity bomb strictly rejected before tree construction
    xxe_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<!DOCTYPE akomaNtoso [<!ENTITY lol "boom">]>'
        '<akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0"><act name="a"><body/></act></akomaNtoso>'
    )
    try:
        lint_akoma_ntoso_xml(xxe_xml)
        assert False, "Expected XML_DTD_OR_ENTITY_FORBIDDEN"
    except UpstreamStandardError as exc:
        assert exc.code == "XML_DTD_OR_ENTITY_FORBIDDEN"

    # 2. Clean AKN 3.1 (using OASIS v2.0 XSD targetNamespace .../akn/3.0 + version="3.1"),
    #    child anchor #art_1__p_1 resolution, external /akn/... URI ignored as non-dangling, and mutual ordinary ref
    clean_akn31 = """<?xml version="1.0" encoding="UTF-8"?>
    <akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0" version="3.1">
      <act name="act">
        <meta>
          <identification source="#pub">
            <FRBRWork><FRBRthis value="/akn/zz/act/2026/1/!main"/><FRBRuri value="/akn/zz/act/2026/1"/><FRBRdate date="2026-01-01" name="enactment"/></FRBRWork>
            <FRBRExpression><FRBRthis value="/akn/zz/act/2026/1/eng@2026-01-01/!main"/><FRBRuri value="/akn/zz/act/2026/1/eng@2026-01-01"/></FRBRExpression>
            <FRBRManifestation><FRBRthis value="/akn/zz/act/2026/1/eng@2026-01-01/!main.xml"/></FRBRManifestation>
          </identification>
        </meta>
        <body>
          <article eId="art_1">
            <num>1.</num>
            <paragraph eId="art_1__p_1">
              <content><p><def refersTo="#receipt">receipt</def> means an acknowledgment subject to <ref href="#art_2">Art. 2</ref>.</p></content>
            </paragraph>
          </article>
          <article eId="art_2">
            <num>2.</num>
            <content><p>See <ref href="#art_1__p_1">Art. 1(1)</ref> and <ref href="/akn/zz/act/2020/5#art_3">Prior Act</ref>.</p></content>
          </article>
        </body>
      </act>
    </akomaNtoso>"""
    rep_akn = lint_akoma_ntoso_xml(clean_akn31, required_terms=("receipt",))
    assert rep_akn.dialect == "AKN-3.1"
    assert rep_akn.frbr_work_uri == "/akn/zz/act/2026/1"
    assert rep_akn.frbr_expression_uri == "/akn/zz/act/2026/1/eng@2026-01-01"
    assert "/akn/zz/act/2020/5#art_3" in rep_akn.external_refs
    assert rep_akn.reglint_report.is_clean is True
    assert any(d.code == "REGLINT_MUTUAL_CROSS_REF_NOTICE" and d.severity == "WARNING" for d in rep_akn.reglint_report.diagnostics)

    # 3. Italian Senate CSD03 dialect with definitional cycle (<defBody> mutual dependency) and dangling local ref
    csd03_bad = """<?xml version="1.0" encoding="UTF-8"?>
    <akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0/CSD03">
      <bill name="ddl">
        <mainBody>
          <paragraph eId="par_1">
            <content><p><def>alpha</def>: <defBody>defined via <ref href="#par_2">par 2</ref></defBody></p></content>
          </paragraph>
          <paragraph eId="par_2">
            <content><p><def>beta</def>: <defBody>defined via <ref href="#par_1">par 1</ref></defBody> and <ref href="#par_99">missing</ref></p></content>
          </paragraph>
        </mainBody>
      </bill>
    </akomaNtoso>"""
    rep_csd = lint_akoma_ntoso_xml(csd03_bad)
    assert rep_csd.dialect == "AKN-3.0-CSD03"
    assert rep_csd.reglint_report.is_clean is False
    codes_csd = {d.code for d in rep_csd.reglint_report.diagnostics}
    assert "REGLINT_CIRCULAR_REF_CHAIN" in codes_csd
    assert "REGLINT_DANGLING_CROSS_REF" in codes_csd

    # Explicit `<ref href="#sec_227_a_1">section 227(a)(1)</ref>` display text must NOT trigger a bogus prose dangling ref to `section 227`
    usc_akn = """<?xml version="1.0" encoding="UTF-8"?>
    <akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0" version="3.1">
      <act name="tcpa">
        <body>
          <section eId="sec_227_a_1"><content><p><def refersTo="#atds">autodialer</def> means equipment.</p></content></section>
          <section eId="sec_227_b_1"><content><p>Calls using an autodialer under <ref href="#sec_227_a_1">section 227(a)(1)</ref> are restricted.</p></content></section>
        </body>
      </act>
    </akomaNtoso>"""
    rep_usc = lint_akoma_ntoso_xml(usc_akn, required_terms=["autodialer"])
    assert rep_usc.reglint_report.is_clean is True


def test_dmn_1_6_decision_table_atomic_partition_hit_policies_and_strict_sfeel():
    """Verify OMG DMN 1.6 decision table analyzer across boundary gaps, defaultOutputEntry separation,
    UNIQUE vs ANY semantics, FIRST union-shadowing, integer lattice `(0..1)` unreachability,
    PRIORITY shadowing, and fail-closed rejection of full-FEEL `=42` / vendor extensions."""
    from logos_engine.upstream_core import UpstreamStandardError
    from logos_engine.upstream_dmn import analyze_dmn_decision_table

    # 1. Boundary gap at score=100 on [0..100] vs [0..100), and defaultOutputEntry distinction
    gap_xml = """<?xml version="1.0" encoding="UTF-8"?>
    <definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d1" name="Underwriting" namespace="urn:example:uw">
      <decision id="elig" name="Eligibility">
        <decisionTable id="dt1" hitPolicy="UNIQUE">
          <input id="in1">
            <inputExpression typeRef="number"><text>score</text></inputExpression>
            <inputValues><text>[0..100]</text></inputValues>
          </input>
          <output id="out1" name="verdict" typeRef="string"/>
          <rule id="r1">
            <inputEntry><text>[0..100)</text></inputEntry>
            <outputEntry><text>"accept"</text></outputEntry>
          </rule>
        </decisionTable>
      </decision>
    </definitions>"""
    rep_gap = analyze_dmn_decision_table(gap_xml)
    assert rep_gap.dialect == "DMN-1.6"
    assert rep_gap.is_valid is False
    gap_diags = [d for d in rep_gap.diagnostics if d.code == "DMN_COVERAGE_GAP"]
    assert len(gap_diags) == 1 and "score=100" in gap_diags[0].witness_items

    with_default_xml = gap_xml.replace(
        '<output id="out1" name="verdict" typeRef="string"/>',
        '<output id="out1" name="verdict" typeRef="string"><defaultOutputEntry><text>"manual"</text></defaultOutputEntry></output>',
    )
    rep_def = analyze_dmn_decision_table(with_default_xml)
    assert rep_def.is_valid is True
    assert not any(d.code == "DMN_COVERAGE_GAP" for d in rep_def.diagnostics)
    assert any(d.code == "DMN_GAP_COVERED_BY_DEFAULT" for d in rep_def.diagnostics)

    # 2. UNIQUE vs ANY on overlapping rules with identical vs conflicting outputs
    def _overlap_xml(policy: str, second_out: str) -> str:
        return f"""<?xml version="1.0" encoding="UTF-8"?>
        <definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d2" name="Overlap" namespace="urn:example:ov">
          <decision id="dec" name="Dec">
            <decisionTable id="dt2" hitPolicy="{policy}">
              <input id="in1">
                <inputExpression typeRef="number"><text>score</text></inputExpression>
                <inputValues><text>[0..100]</text></inputValues>
              </input>
              <output id="out1" typeRef="string"/>
              <rule id="r1"><inputEntry><text>[0..60]</text></inputEntry><outputEntry><text>"reject"</text></outputEntry></rule>
              <rule id="r2"><inputEntry><text>[50..100]</text></inputEntry><outputEntry><text>{second_out}</text></outputEntry></rule>
            </decisionTable>
          </decision>
        </definitions>"""

    rep_u = analyze_dmn_decision_table(_overlap_xml("UNIQUE", '"reject"'))
    assert rep_u.is_valid is False and any(d.code == "DMN_UNIQUE_OVERLAP" for d in rep_u.diagnostics)

    rep_any_same = analyze_dmn_decision_table(_overlap_xml("ANY", '"reject"'))
    assert rep_any_same.is_valid is True

    rep_any_diff = analyze_dmn_decision_table(_overlap_xml("ANY", '"approve"'))
    assert rep_any_diff.is_valid is False and any(d.code == "DMN_ANY_CONFLICT" for d in rep_any_diff.diagnostics)

    # 3. FIRST union-shadowing (r1 U r2 shadows r3 though neither alone contains r3) + integer `(0..1)` empty lattice
    first_xml = """<?xml version="1.0" encoding="UTF-8"?>
    <definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d3" name="First" namespace="urn:example:first">
      <decision id="dec3" name="Dec3">
        <decisionTable id="dt3" hitPolicy="FIRST">
          <input id="in1">
            <inputExpression typeRef="integer"><text>tier</text></inputExpression>
            <inputValues><text>[0..100]</text></inputValues>
          </input>
          <input id="in2">
            <inputExpression typeRef="string"><text>channel</text></inputExpression>
          </input>
          <output id="out1" typeRef="string"/>
          <rule id="r1"><inputEntry><text>[0..50[</text></inputEntry><inputEntry><text>-</text></inputEntry><outputEntry><text>"low"</text></outputEntry></rule>
          <rule id="r2"><inputEntry><text>[50..100]</text></inputEntry><inputEntry><text>not("legacy")</text></inputEntry><outputEntry><text>"high"</text></outputEntry></rule>
          <rule id="r3"><inputEntry><text>[25..75]</text></inputEntry><inputEntry><text>"vip"</text></inputEntry><outputEntry><text>"mid"</text></outputEntry></rule>
          <rule id="r4"><inputEntry><text>]0..1[</text></inputEntry><inputEntry><text>-</text></inputEntry><outputEntry><text>"ghost"</text></outputEntry></rule>
        </decisionTable>
      </decision>
    </definitions>"""
    rep_first = analyze_dmn_decision_table(first_xml)
    codes_first = {(d.code, d.location_id) for d in rep_first.diagnostics}
    assert ("DMN_FIRST_SHADOWED_RULE", "r3") in codes_first
    assert ("DMN_UNREACHABLE_RULE", "r4") in codes_first

    # 4. PRIORITY shadowing via declared ordered outputValues
    prio_xml = """<?xml version="1.0" encoding="UTF-8"?>
    <definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d4" name="Prio" namespace="urn:example:prio">
      <decision id="dec4" name="Dec4">
        <decisionTable id="dt4" hitPolicy="PRIORITY">
          <input id="in1">
            <inputExpression typeRef="boolean"><text>flagged</text></inputExpression>
          </input>
          <output id="out1" typeRef="string">
            <outputValues><text>"decline", "approve"</text></outputValues>
          </output>
          <rule id="r_hi"><inputEntry><text>-</text></inputEntry><outputEntry><text>"decline"</text></outputEntry></rule>
          <rule id="r_lo"><inputEntry><text>true</text></inputEntry><outputEntry><text>"approve"</text></outputEntry></rule>
        </decisionTable>
      </decision>
    </definitions>"""
    rep_prio = analyze_dmn_decision_table(prio_xml)
    assert any(d.code == "DMN_PRIORITY_SHADOWED_RULE" and d.location_id == "r_lo" for d in rep_prio.diagnostics)

    # 5. Full FEEL `= 42` prefix and foreign vendor extension elements inside decisionTable strictly rejected
    for invalid_sfeel in ("= 42", "not([0..10)), [20..30)"):
        bad_feel_xml = gap_xml.replace("[0..100)", invalid_sfeel)
        try:
            analyze_dmn_decision_table(bad_feel_xml)
            assert False, f"Expected DMN_UNSUPPORTED_SFEEL_TEST for {invalid_sfeel!r}"
        except UpstreamStandardError as exc:
            assert exc.code == "DMN_UNSUPPORTED_SFEEL_TEST"

    vendor_ext_xml = gap_xml.replace(
        '<rule id="r1">',
        '<rule id="r1"><ext:script xmlns:ext="http://vendor.example/dmn">bypass()</ext:script>',
    )
    try:
        analyze_dmn_decision_table(vendor_ext_xml)
        assert False, "Expected DMN_UNSUPPORTED_EXTENSION for foreign vendor element"
    except UpstreamStandardError as exc:
        assert exc.code == "DMN_UNSUPPORTED_EXTENSION"


def test_iccma_af_dung_solver_and_aif_loss_aware_projection():
    """Verify ICCMA 2025/2027 `p af <n>` grounded solver (isolated vertices, self-attacks, ABA rejection)
    and AIFdb / OVA3 loss-aware projection (refusing `CA -> RA` flattening and non-asserting `YA`)."""
    from logos_engine.upstream_core import UpstreamStandardError, project_aif_json, solve_iccma_af

    # 1. ICCMA 2025/2027 `.af`: 1 -> 2 -> 3, 4 -> 4 (self-attack), 5 isolated => grounded = (1, 3, 5)
    af_text = """# ICCMA 2025 benchmark sample
p af 5
# directed attacks
1 2
2 3
4 4
"""
    af_rep = solve_iccma_af(af_text)
    assert af_rep.argument_count == 5
    assert af_rep.attack_count == 3
    assert af_rep.grounded_extension == (1, 3, 5)

    # Reject `p aba` flat ABA format and out-of-range vertex IDs
    try:
        solve_iccma_af("p aba 3\na 1\nc 1 2\nr 2 1\n")
        assert False, "Expected ICCMA_ABA_NOT_DUNG_AF"
    except UpstreamStandardError as exc:
        assert exc.code == "ICCMA_ABA_NOT_DUNG_AF"

    try:
        solve_iccma_af("p af 3\n1 4\n")
        assert False, "Expected ICCMA_AF_SYNTAX_ERROR for out-of-bounds vertex"
    except UpstreamStandardError as exc:
        assert exc.code == "ICCMA_AF_SYNTAX_ERROR"

    # 2. Lossless direct `I -> CA -> I` claim-conflict AIFdb map with `Asserting` vs `Pure Questioning`
    clean_aif = {
        "nodes": [
            {"nodeID": "i1", "text": "Sensor A is calibrated", "type": "I"},
            {"nodeID": "i2", "text": "Sensor A reading is invalid", "type": "I"},
            {"nodeID": "i3", "text": "Is backup ready?", "type": "I"},
            {"nodeID": "ca1", "text": "Default Conflict", "type": "CA"},
            {"nodeID": "l1", "text": "Alice: Sensor A is calibrated", "type": "L"},
            {"nodeID": "ya1", "text": "Asserting", "type": "YA"},
            {"nodeID": "l3", "text": "Bob: Is backup ready?", "type": "L"},
            {"nodeID": "ya3", "text": "Pure Questioning", "type": "YA"},
        ],
        "edges": [
            {"edgeID": "e1", "fromID": "i1", "toID": "ca1"},
            {"edgeID": "e2", "fromID": "ca1", "toID": "i2"},
            {"edgeID": "e3", "fromID": "l1", "toID": "ya1"},
            {"edgeID": "e4", "fromID": "ya1", "toID": "i1"},
            {"edgeID": "e5", "fromID": "l3", "toID": "ya3"},
            {"edgeID": "e6", "fromID": "ya3", "toID": "i3"},
        ],
        "locutions": [
            {"nodeID": "l1", "personID": "alice"},
            {"nodeID": "l3", "personID": "bob"},
        ],
    }
    aif_ok = project_aif_json(clean_aif)
    assert aif_ok.dialect == "AIFdb-flat"
    assert aif_ok.projection_complete is True
    assert aif_ok.grounded_claim_ids == ("i1", "i3")
    # Only `Asserting` (i1) becomes an asserted speaker commitment; `Pure Questioning` (i3) is NOT projected as `Says`!
    assert len(aif_ok.asserted_claims) == 1
    assert aif_ok.asserted_claims[0].claim_node_id == "i1" and aif_ok.asserted_claims[0].speaker_id == "alice"

    # 3. OVA3-wrapped map with `D -> CA -> RA -> C` + independent `E -> RA2 -> C` and empty locutions:
    #    MUST refuse flattening `CA -> RA` into `D -> C` and withhold grounded verdict!
    lossy_ova = {
        "AIF": {
            "nodes": [
                {"nodeID": "d", "text": "Channel noisy", "type": "I"},
                {"nodeID": "a", "text": "Packet received", "type": "I"},
                {"nodeID": "e", "text": "Local hash verified", "type": "I"},
                {"nodeID": "c", "text": "Payload intact", "type": "I"},
                {"nodeID": "ra1", "text": "Default Inference", "type": "RA"},
                {"nodeID": "ra2", "text": "Default Inference", "type": "RA"},
                {"nodeID": "ca_undercut", "text": "Default Conflict", "type": "CA"},
                {"nodeID": "l_unb", "text": "Unbound utterance", "type": "L"},
            ],
            "edges": [
                {"edgeID": "1", "fromID": "a", "toID": "ra1"},
                {"edgeID": "2", "fromID": "ra1", "toID": "c"},
                {"edgeID": "3", "fromID": "e", "toID": "ra2"},
                {"edgeID": "4", "fromID": "ra2", "toID": "c"},
                {"edgeID": "5", "fromID": "d", "toID": "ca_undercut"},
                {"edgeID": "6", "fromID": "ca_undercut", "toID": "ra1"},
            ],
            "locutions": [],
        },
        "OVA": {"firstname": "test"},
    }
    aif_lossy = project_aif_json(lossy_ova)
    assert aif_lossy.dialect == "OVA3-wrapped"
    assert aif_lossy.projection_complete is False
    assert aif_lossy.projection_status == "PARTIAL_LOSSY_PROJECTION"
    assert aif_lossy.grounded_claim_ids is None
    lossy_codes = {d.code for d in aif_lossy.diagnostics}
    assert "AIF_UNMAPPED_SCHEME_TARGET_CONFLICT" in lossy_codes
    assert "AIF_UNBOUND_LOCUTION_SPEAKER" in lossy_codes


def test_v090_lazy_exports_mcp_tools_cli_subcommands_and_partition_budget(tmp_path):
    """Verify v0.9.0 lazy top-level exports, academic-l0 isolation, 4 new in-memory MCP tools,
    4 new CLI flags, and DMN Cartesian partition budget fail-safe (`UNDETERMINED`)."""
    import json
    import subprocess
    import sys

    import logos_engine as lg
    from logos_engine.mcp_server import MCPSessionState, TOOLS_CATALOG, handle_jsonrpc_message

    assert lg.__version__ == "1.0.0"
    assert len(TOOLS_CATALOG) == 14

    # 1. Fresh interpreter `import logos_engine` must NOT eagerly import `upstream_*` or `sqlite3`
    lazy_probe = (
        "import sys, logos_engine as lg; "
        "assert 'logos_engine.upstream_core' not in sys.modules; "
        "assert 'logos_engine.upstream_xbrl' not in sys.modules; "
        "assert 'logos_engine.upstream_dmn' not in sys.modules; "
        "assert 'sqlite3' not in sys.modules; "
        "assert callable(lg.audit_xbrl_json_calculations); "
        "assert callable(lg.analyze_dmn_decision_table); "
        "assert callable(lg.lint_akoma_ntoso_xml); "
        "assert callable(lg.solve_iccma_af); "
        "assert callable(lg.project_aif_json)"
    )
    subprocess.run([sys.executable, "-c", lazy_probe], check=True, timeout=30)

    # 2. DMN Cartesian partition budget fail-safe (`MAX_DMN_PARTITION_CELLS = 65536`): 4 cols x 21 atoms = 194,481 > 65,536
    cols_xml = []
    rule_cells = []
    for c_i in range(4):
        pts_list = ", ".join(str(k * 2) for k in range(10))
        cols_xml.append(
            f'<input id="in{c_i}"><inputExpression typeRef="number"><text>x{c_i}</text></inputExpression></input>'
        )
        rule_cells.append(f"<inputEntry><text>{pts_list}</text></inputEntry>")
    big_dmn = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="dbig" name="Big" namespace="urn:example:big">'
        '<decision id="dec_big" name="Big"><decisionTable id="dt_big" hitPolicy="UNIQUE">'
        + "".join(cols_xml)
        + '<output id="o1" typeRef="string"/>'
        + "<rule id=\"r1\">" + "".join(rule_cells) + '<outputEntry><text>"ok"</text></outputEntry></rule>'
        + "</decisionTable></decision></definitions>"
    )
    rep_budget = lg.analyze_dmn_decision_table(big_dmn)
    assert rep_budget.status == "UNDETERMINED"
    assert rep_budget.is_valid is False
    assert any(d.code == "DMN_PARTITION_BUDGET_EXCEEDED" for d in rep_budget.diagnostics)

    # 3. Exercise all 4 new MCP tools through `handle_jsonrpc_message` (both positive and `isError=True` envelopes)
    sess = MCPSessionState()
    handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "t", "version": "0.9.0"}},
        },
        session=sess,
    )
    handle_jsonrpc_message({"jsonrpc": "2.0", "method": "notifications/initialized"}, session=sess)

    ns = {"eg": "https://example.org/t", "lei": "http://standards.iso.org/iso/17442", "u": "http://www.xbrl.org/2003/iso4217"}
    dims = {"entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2026-01-01T00:00:00", "unit": "u:EUR"}
    xbrl_doc = {
        "documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns},
        "facts": {
            "f1": {"value": "40", "decimals": 0, "dimensions": {"concept": "eg:A", **dims}},
            "f2": {"value": "60", "decimals": 0, "dimensions": {"concept": "eg:B", **dims}},
            "ft": {"value": "100", "decimals": 0, "dimensions": {"concept": "eg:T", **dims}},
        },
    }
    xbrl_man = {
        "manifest_id": "m1",
        "version": "1.0",
        "rounding_mode": "round_to_nearest",
        "namespaces": ns,
        "rules": [{"rule_id": "r1", "total_concept": "eg:T", "require_all_items": True, "items": [{"concept": "eg:A", "weight": "1"}, {"concept": "eg:B", "weight": "1"}]}],
    }
    small_dmn = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="ds" name="S" namespace="urn:example:s">'
        '<decision id="d" name="D"><decisionTable id="dt" hitPolicy="UNIQUE">'
        '<input id="i1"><inputExpression typeRef="boolean"><text>ok</text></inputExpression></input>'
        '<output id="o1" typeRef="string"/>'
        '<rule id="r1"><inputEntry><text>true</text></inputEntry><outputEntry><text>"yes"</text></outputEntry></rule>'
        '<rule id="r2"><inputEntry><text>false</text></inputEntry><outputEntry><text>"no"</text></outputEntry></rule>'
        "</decisionTable></decision></definitions>"
    )
    small_akn = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0" version="3.1">'
        '<act name="a"><body><article eId="art_1"><content><p>Text.</p></content></article></body></act></akomaNtoso>'
    )
    small_af = "p af 3\n1 2\n2 3\n"

    for req_id, t_name, t_args in (
        (10, "logos_audit_xbrl_json", {"report_doc": xbrl_doc, "rule_manifest": xbrl_man}),
        (11, "logos_analyze_dmn_table", {"dmn_xml": small_dmn}),
        (12, "logos_lint_akoma_ntoso", {"akn_xml": small_akn}),
        (13, "logos_audit_argumentation", {"format": "iccma_af", "payload": small_af}),
        (
            14,
            "logos_audit_argumentation",
            {
                "format": "aif_json",
                "payload": {
                    "nodes": [{"nodeID": "i1", "type": "I", "text": "claim"}],
                    "edges": [],
                    "locutions": [],
                },
            },
        ),
    ):
        resp = handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": req_id, "method": "tools/call", "params": {"name": t_name, "arguments": t_args}},
            session=sess,
        )
        assert resp is not None and resp["result"]["isError"] is False, f"{t_name} failed: {resp}"

    err_resp = handle_jsonrpc_message(
        {"jsonrpc": "2.0", "id": 99, "method": "tools/call", "params": {"name": "logos_lint_akoma_ntoso", "arguments": {"akn_xml": "<!DOCTYPE a><a/>"}}},
        session=sess,
    )
    assert err_resp is not None and err_resp["result"]["isError"] is True
    assert err_resp["result"]["structuredContent"]["error"] == "UpstreamStandardError"

    # 4. Exercise CLI subcommands on disk fixtures
    xbrl_p = tmp_path / "rep.json"
    man_p = tmp_path / "man.json"
    dmn_p = tmp_path / "tab.dmn.xml"
    akn_p = tmp_path / "act.akn.xml"
    af_p = tmp_path / "bench.af"
    xbrl_p.write_text(json.dumps(xbrl_doc), encoding="utf-8")
    man_p.write_text(json.dumps(xbrl_man), encoding="utf-8")
    dmn_p.write_text(small_dmn, encoding="utf-8")
    akn_p.write_text(small_akn, encoding="utf-8")
    af_p.write_text(small_af, encoding="utf-8")

    r_x = subprocess.run([sys.executable, "-m", "logos_engine.cli", "--audit-xbrl-json", str(xbrl_p), str(man_p)], capture_output=True, text=True, check=True)
    assert json.loads(r_x.stdout)["is_consistent"] is True

    r_d = subprocess.run([sys.executable, "-m", "logos_engine.cli", "--analyze-dmn", str(dmn_p)], capture_output=True, text=True, check=True)
    assert json.loads(r_d.stdout)["is_valid"] is True

    r_a = subprocess.run([sys.executable, "-m", "logos_engine.cli", "--lint-akn", str(akn_p)], capture_output=True, text=True, check=True)
    assert json.loads(r_a.stdout)["reglint_report"]["is_clean"] is True

    r_f = subprocess.run([sys.executable, "-m", "logos_engine.cli", "--solve-af", str(af_p)], capture_output=True, text=True, check=True)
    assert json.loads(r_f.stdout)["grounded_extension"] == [1, 3]


def test_v090_adversarial_edge_regressions_xml_order_xbrl_non_numeric_aif_ra_and_dmn_multi_hit():
    """Regression suite for 4 subtle boundary invariants before v0.9.0 RC freeze:
    1. OIM xBRL-JSON 1.0 boolean/digit-string cover facts (no `unit`, no `decimals`) must not crash or pollute numeric pools,
       while a rule referencing a unit-less fact emits `XBRL_MISSING_UNIT_DIMENSION`.
    2. Mixed-content XML (`<p><b>Section</b> 99 applies</p>`) must preserve interleaved document order so `reglint` catches dangling `Section 99`.
    3. AIF graphs with `RA` inference support (`i1 -> ca -> i2 -> ra -> i3`) or hyperedge `CA` (`i1, i2 -> ca -> i3`) must mark
       `PARTIAL_LOSSY_PROJECTION` (`grounded_claim_ids=None`) rather than falsely declaring undermined `i3` grounded.
    4. DMN `UNIQUE` and `ANY` tables hitting 3+ rules in one cell after an earlier pair was already recorded must not miss the 3rd rule's overlap/conflict.
    """
    from logos_engine.upstream_core import lint_akoma_ntoso_xml, project_aif_json
    from logos_engine.upstream_dmn import analyze_dmn_decision_table
    from logos_engine.upstream_xbrl import audit_xbrl_json_calculations

    # 1. OIM xBRL-JSON boolean & digit-string cover facts alongside valid numeric calculation
    ns_m = {"eg": "https://example.com/eg", "iso4217": "http://www.xbrl.org/2003/iso4217", "lei": "http://standards.iso.org/iso/17442"}
    xbrl_cover_doc = {
        "documentInfo": {"documentType": "https://xbrl.org/2021/xbrl-json", "namespaces": ns_m},
        "facts": {
            "f_bool": {"value": False, "dimensions": {"concept": "eg:AmendmentFlag", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00"}},
            "f_fy": {"value": "2025", "dimensions": {"concept": "eg:FiscalYearFocus", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00"}},
            "f_tot": {"value": "100", "decimals": 0, "dimensions": {"concept": "eg:Total", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00", "unit": "iso4217:USD"}},
            "f_a": {"value": "100", "decimals": 0, "dimensions": {"concept": "eg:PartA", "entity": "lei:00EHHQ2ZHDCFXJCPCL49", "period": "2025-12-31T00:00:00", "unit": "iso4217:USD"}},
        },
    }
    xbrl_ok_man = {
        "manifest_id": "m_cov",
        "version": "1",
        "rounding_mode": "round_to_nearest",
        "namespaces": ns_m,
        "rules": [{"rule_id": "r1", "total_concept": "eg:Total", "items": [{"concept": "eg:PartA", "weight": "1"}]}],
    }
    rep_cov = audit_xbrl_json_calculations(xbrl_cover_doc, xbrl_ok_man)
    assert rep_cov.is_consistent is True and rep_cov.checked_binding_count == 1

    # Referencing a unit-less concept in a calculation rule must flag XBRL_MISSING_UNIT_DIMENSION
    bad_unit_man = {
        "manifest_id": "m_bad_u",
        "version": "1",
        "rounding_mode": "round_to_nearest",
        "namespaces": ns_m,
        "rules": [{"rule_id": "r_fy", "total_concept": "eg:FiscalYearFocus", "items": [{"concept": "eg:PartA", "weight": "1"}]}],
    }
    rep_bad_u = audit_xbrl_json_calculations(xbrl_cover_doc, bad_unit_man)
    assert rep_bad_u.is_consistent is False
    assert any(d.code == "XBRL_MISSING_UNIT_DIMENSION" for d in rep_bad_u.diagnostics)

    # 2. Mixed-content XML interleaved order: `<span>section</span> 99` must read `"section 99"`, catching dangling ref
    mixed_akn = """<?xml version="1.0" encoding="UTF-8"?>
    <akomaNtoso xmlns="http://docs.oasis-open.org/legaldocml/ns/akn/3.0" version="3.1">
      <act name="mixed">
        <body>
          <section eId="sec_1"><content><p><span>section</span> 99 applies here.</p></content></section>
        </body>
      </act>
    </akomaNtoso>"""
    rep_mix_akn = lint_akoma_ntoso_xml(mixed_akn)
    assert rep_mix_akn.reglint_report.is_clean is False
    assert any(d.code == "REGLINT_DANGLING_CROSS_REF" for d in rep_mix_akn.reglint_report.diagnostics)

    # 3. AIF undermining (`i1 -> ca1 -> i2 -> ra1 -> i3`) and hyperedge `CA` (`i1, i2 -> ca_h -> i3`) must NOT claim lossless groundedness
    aif_ra_undermine = {
        "nodes": [
            {"nodeID": "i1", "type": "I", "text": "Counter-evidence"},
            {"nodeID": "i2", "type": "I", "text": "Premise"},
            {"nodeID": "i3", "type": "I", "text": "Derived conclusion"},
            {"nodeID": "ca1", "type": "CA", "text": "Default Conflict"},
            {"nodeID": "ra1", "type": "RA", "text": "Default Inference"},
        ],
        "edges": [
            {"fromID": "i1", "toID": "ca1"},
            {"fromID": "ca1", "toID": "i2"},
            {"fromID": "i2", "toID": "ra1"},
            {"fromID": "ra1", "toID": "i3"},
        ],
    }
    rep_aif_ra = project_aif_json(aif_ra_undermine)
    assert rep_aif_ra.projection_complete is False
    assert rep_aif_ra.projection_status == "PARTIAL_LOSSY_PROJECTION"
    assert rep_aif_ra.grounded_claim_ids is None
    assert any(d.code == "AIF_UNMAPPED_INFERENCE_NODE" for d in rep_aif_ra.diagnostics)

    aif_hyper_ca = {
        "nodes": [
            {"nodeID": "i1", "type": "I", "text": "P1"},
            {"nodeID": "i2", "type": "I", "text": "P2"},
            {"nodeID": "i3", "type": "I", "text": "Target"},
            {"nodeID": "ca_h", "type": "CA", "text": "Joint Conflict"},
        ],
        "edges": [
            {"fromID": "i1", "toID": "ca_h"},
            {"fromID": "i2", "toID": "ca_h"},
            {"fromID": "ca_h", "toID": "i3"},
        ],
    }
    rep_hyper = project_aif_json(aif_hyper_ca)
    assert rep_hyper.projection_complete is False
    assert rep_hyper.grounded_claim_ids is None
    assert any(d.code == "AIF_UNMAPPED_HYPEREDGE_CONFLICT" for d in rep_hyper.diagnostics)

    # 4. DMN ANY / UNIQUE 3-rule collision where (r1, r2) already collided at x=1 and r3 joins with conflicting output at x=2
    dmn_3hit_any = """<?xml version="1.0" encoding="UTF-8"?>
    <definitions xmlns="https://www.omg.org/spec/DMN/20240513/MODEL/" id="d3" name="ThreeHit" namespace="urn:example:d3">
      <decision id="dec3" name="Dec3">
        <decisionTable id="dt3" hitPolicy="ANY">
          <input id="in1"><inputExpression typeRef="integer"><text>x</text></inputExpression><inputValues><text>[1..2]</text></inputValues></input>
          <output id="out1" name="res" typeRef="string"/>
          <rule id="r1"><inputEntry><text>[1..2]</text></inputEntry><outputEntry><text>"A"</text></outputEntry></rule>
          <rule id="r2"><inputEntry><text>[1..2]</text></inputEntry><outputEntry><text>"B"</text></outputEntry></rule>
          <rule id="r3"><inputEntry><text>2</text></inputEntry><outputEntry><text>"C"</text></outputEntry></rule>
        </decisionTable>
      </decision>
    </definitions>"""
    rep_3any = analyze_dmn_decision_table(dmn_3hit_any)
    assert rep_3any.is_valid is False
    any_witnesses = {w for d in rep_3any.diagnostics if d.code == "DMN_ANY_CONFLICT" for w in d.witness_items}
    assert "r3" in any_witnesses
