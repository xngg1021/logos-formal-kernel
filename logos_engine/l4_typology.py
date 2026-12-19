# -*- coding: utf-8 -*-
"""L4 Blade: Pluggable Construction-Level Linguistic Typology Packs.

Replaces v0.1's unsound whole-language negation parity dictionary and forced
bare-noun binary split with honest, construction-scoped typology plugins:
1. Unregistered languages or elliptical fragments without required context return
   `ParseStatus.UNSUPPORTED` / `ParseStatus.NEEDS_CONTEXT` (fixes F02, F03).
2. Negative Concord vs Double Negation operates on structured syntactic clause frames
   rather than blind token parity, accurately handling Turkish `hiçbir ... -me` (fixes F01),
   Japanese indeterminate `daremo ... -nai`, Spanish preverbal/postverbal n-words, and
   Russian negative concord vs fragment answers.
3. East Asian bare nouns (`老年人`, `鸟`, `医生`) expand to an explicit multi-reading
   `AmbiguousClaim` (Definite / Existential / Exception-Tolerant Generic placeholder)
   instead of falsely forcing `ForAll` vs `Exists`.
4. Subjunctive / counterfactual conditionals compile to `Implies(A, B)` with an optional
   defeasible pragmatic note — NEVER injecting `¬A` into hard facts (fixes Anderson arsenic bug).
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional, Sequence, Tuple

from .l0_calculus import (
    AmbiguousClaim,
    Atom,
    Const,
    Exists,
    ForAll,
    Formula,
    Implies,
    ModalKind,
    ModalOp,
    Not,
    ParseStatus,
    Var,
)

SUPPORTED_PACK_LANGS = frozenset({"zh", "en", "es", "ru", "ja", "tr", "de"})


class ClauseNegationPattern(str, Enum):
    PLAIN_AFFIRMATIVE = "PLAIN_AFFIRMATIVE"
    SINGLE_CLAUSE_NEG = "SINGLE_CLAUSE_NEG"
    # Negative concord: n-word licensed by clause-mate predicate negation -> single semantic NEG!
    LICENSED_NEG_CONCORD = "LICENSED_NEG_CONCORD"          # e.g. tr `Hiçbir ... gelmedi`, es `No vi a nadie`, ja `誰も来なかった`, ru `Никто не пришёл`
    PREVERBAL_STANDALONE_NWORD = "PREVERBAL_STANDALONE_NWORD"  # e.g. es `Nadie vino`
    ELLIPTICAL_FRAGMENT_NWORD = "ELLIPTICAL_FRAGMENT_NWORD"    # e.g. ru `Кто пришёл? — Никто.`
    BICLAUSAL_OR_PRAGMATIC_DOUBLE_NEG = "BICLAUSAL_OR_PRAGMATIC_DOUBLE_NEG"  # e.g. en `did not fail to`, ja `〜ないわけではない`, tr `görmemiş değil`
    IDIOMATIC_EXPLETIVE_NEG = "IDIOMATIC_EXPLETIVE_NEG"    # e.g. zh `差点没摔倒` (ambiguous / expletive!)


@dataclass(frozen=True)
class TypologyCompileResult:
    parse_status: ParseStatus
    readings: Tuple[Formula, ...] = ()
    note: str = ""


def compile_negated_construction(
    lang: str,
    pattern: ClauseNegationPattern,
    positive_core: Formula,
    question_predicate_context: Optional[Tuple[str, str]] = None,  # (var_sort, predicate_name) for fragment resolution
) -> TypologyCompileResult:
    """Construction-aware polarity & scope compiler (replaces `resolve_polarity_lcm`)."""
    if lang not in SUPPORTED_PACK_LANGS:
        return TypologyCompileResult(
            ParseStatus.UNSUPPORTED,
            (),
            f"语种 `{lang}` 尚未挂载经核实的构式语法包，拒绝默认套用双重否定规则。",
        )

    if pattern == ClauseNegationPattern.PLAIN_AFFIRMATIVE:
        return TypologyCompileResult(ParseStatus.RESOLVED, (positive_core,))

    if pattern in (
        ClauseNegationPattern.SINGLE_CLAUSE_NEG,
        ClauseNegationPattern.LICENSED_NEG_CONCORD,
        ClauseNegationPattern.PREVERBAL_STANDALONE_NWORD,
    ):
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (Not(positive_core),),
            f"[{lang}] 构式 `{pattern.value}` 映射为单次外层否定。",
        )

    if pattern == ClauseNegationPattern.ELLIPTICAL_FRAGMENT_NWORD:
        if question_predicate_context is None:
            return TypologyCompileResult(
                ParseStatus.NEEDS_CONTEXT,
                (),
                f"[{lang}] 省略谓语的负极短答（如 Никто / Nadie）需绑定前序问句谓词上下文。",
            )
        v_sort, pred_name = question_predicate_context
        resolved = Not(Exists("x", v_sort, Atom(pred_name, (Var("x", v_sort),))))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (resolved,),
            f"[{lang}] 结合问句上下文还原省略负极答句为 ¬∃x.{pred_name}(x)。",
        )

    if pattern == ClauseNegationPattern.BICLAUSAL_OR_PRAGMATIC_DOUBLE_NEG:
        # Preserve exact Not(Not(core)) rather than blindly erasing modal/embedded structure!
        # Note: if `positive_core` is `ModalOp(□, Not(P))`, caller builds `Not(ModalOp(□, Not(P)))` directly!
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (Not(Not(positive_core)),),
            f"[{lang}] 双层独立否定构式保留嵌套结构 ¬(¬φ)。",
        )

    if pattern == ClauseNegationPattern.IDIOMATIC_EXPLETIVE_NEG:
        # e.g. Mandarin `差点没...`: preserve both literal negative reading and expletive reading!
        return TypologyCompileResult(
            ParseStatus.AMBIGUOUS,
            (Not(positive_core), positive_core),
            f"[{lang}] 习语构式（如汉语‘差点没’）存在字面否定与赘余否定双读法，已完整保留。",
        )

    return TypologyCompileResult(ParseStatus.UNSUPPORTED, (), "未知否定构式。")


def compile_east_asian_bare_noun_subject(
    claim_id: str,
    lang: str,
    noun_sort: str,
    predicate: str,
    extra_args: Tuple[Const, ...] = (),
    source_span: str = "",
) -> AmbiguousClaim:
    """Preserves multiple legitimate readings of bare nouns (`zh`/`ja`/`ko`) without forced binary choice.

    Readings preserved:
      1. Existential (`∃x:Sort. P(x, ...)`): at least some members satisfy P;
      2. Definite contextual (`P(the_context_referent, ...)`): specific salient referent;
      3. Strict universal (`∀x:Sort. P(x, ...)`): candidate universal reading (flagged if overcommitted).
    (Note: true generic `Gen x` with exception tolerance can also be modeled via a guarded normality predicate.)
    """
    if lang not in ("zh", "ja", "ko"):
        raise ValueError(f"Bare-noun multi-reading pack applies to zh/ja/ko, got {lang}")

    vx = Var("x", sort=noun_sort)
    def_ref = Const(f"ctx_{noun_sort.lower()}", sort=noun_sort)
    r_exists = Exists("x", noun_sort, Atom(predicate, (vx, *extra_args)))
    r_definite = Atom(predicate, (def_ref, *extra_args))
    r_normal_gen = ForAll(
        "x",
        noun_sort,
        Implies(Atom("typical_member", (vx,)), Atom(predicate, (vx, *extra_args))),
    )
    return AmbiguousClaim(
        claim_id=claim_id,
        readings=(r_exists, r_definite, r_normal_gen),
        source_span=source_span,
        ambiguity_note=f"[{lang}] 光杆名词 `{noun_sort}` 保留存在、语境定指与容许例外的常态泛指三种合法读法。",
    )


def compile_subjunctive_conditional(
    antecedent: Formula,
    consequent: Formula,
) -> TypologyCompileResult:
    """Compiles subjunctive / hypothetical conditionals without auto-fabricating `¬antecedent` as hard fact.

    Fixes von Fintel (1998) Anderson arsenic counterexample:
    'If he had taken arsenic, he would show the exact symptoms he now shows' remains compatible with `antecedent`!
    """
    return TypologyCompileResult(
        ParseStatus.RESOLVED,
        (Implies(antecedent, consequent),),
        "虚拟条件句仅编译为条件蕴含结构，不自动把 ¬前件 写入全局事实库。",
    )


class JapaneseShazaiPattern(str, Enum):
    """Japanese corporate apology (`謝罪会見・自主回収リリース`) morphosyntactic constructions."""
    APOLOGY_FOR_DISTURBANCE_ONLY = "APOLOGY_FOR_DISTURBANCE_ONLY"      # ご心配・ご迷惑・お騒がせ…お詫び
    EPISTEMIC_LITOTES_POSSIBLE = "EPISTEMIC_LITOTES_POSSIBLE"          # 否定できない / 可能性が判明 / 確定には至っておりません
    INTRANSITIVE_IMPERSONAL_EVENT = "INTRANSITIVE_IMPERSONAL_EVENT"    # 不適切な事案が判明 / 問題が発生 (omits human agent)
    UNIVERSAL_ALL_CLEAR_CLAIM = "UNIVERSAL_ALL_CLEAR_CLAIM"            # 全ての…調査を完了し…新たな事案は確認されませんでした


def compile_japanese_shazai_construction(
    pattern: JapaneseShazaiPattern,
    predicate_or_sort: str,
    corp_const: Optional[Const] = None,
) -> TypologyCompileResult:
    """Compiles Japanese corporate apology syntax into exact non-overcommitting L0 formulas."""
    corp = corp_const or Const("Corp", "Entity")
    if pattern == JapaneseShazaiPattern.APOLOGY_FOR_DISTURBANCE_ONLY:
        # Admits ONLY social disturbance (`ご心配・ご迷惑`), NOT causal defect (`欠陥責任`)!
        fm = Atom("apologizes_for_worry_or_inconvenience", (corp,))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            "[ja] 谢罪宾语限定于‘ご心配・ご迷惑（添麻烦/担忧）’，不蕴含承认产品缺陷或违法因果责任。",
        )
    if pattern == JapaneseShazaiPattern.EPISTEMIC_LITOTES_POSSIBLE:
        # `否定できない` = ¬□¬φ = ◇φ (`EPISTEMIC_POSSIBLE`), NOT actual φ!
        fm = ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Atom(predicate_or_sort))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            "[ja] 日语双重否定/未确定缓冲（否定できない・可能性が判明）编译为认识论可能 ◇φ，严禁升级为既定事实 φ。",
        )
    if pattern == JapaneseShazaiPattern.INTRANSITIVE_IMPERSONAL_EVENT:
        # Intransitive `判明した / 発生した` existentializes the event without binding any responsible Agent!
        ev = Var("e", "Incident")
        fm = Exists("e", "Incident", Atom(predicate_or_sort, (ev,)))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            "[ja] 自动词/无生物主语构式（事案が判明・問題が発生）隐去人为施事者，仅生成无施事存在命题。",
        )
    if pattern == JapaneseShazaiPattern.UNIVERSAL_ALL_CLEAR_CLAIM:
        vx = Var("x", predicate_or_sort)
        fm = ForAll("x", predicate_or_sort, Not(Atom("unreported_misconduct", (vx,))))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            "[ja] 全称清白宣告（全ての…新たな事案は確認されませんでした）编译为严格全称否定 ∀x ¬Misconduct(x)。",
        )
    return TypologyCompileResult(ParseStatus.UNSUPPORTED, (), "未知日语谢罪构式。")


class GermanScarcityPattern(str, Enum):
    """German automotive 'Final Edition / Last V8-V12' scarcity vs continuation constructions."""
    TRIM_OR_SERIES_SCOPED_FAREWELL = "TRIM_OR_SERIES_SCOPED_FAREWELL"  # Abschiedsgeschenk vom V8 im X / verabschiedet Baureihe Y
    SUBBRAND_OR_SIBLING_ENGINE_CONTINUES = "SUBBRAND_OR_SIBLING_ENGINE_CONTINUES"  # arbeitet der bekannte V12 / noch lange nicht zu Ende
    NEXT_GEN_ENGINE_RETURN_OR_EXTENSION = "NEXT_GEN_ENGINE_RETURN_OR_EXTENSION"  # ersetzt V6 durch V8 / weiterentwickelt / über 2030 hinaus
    GENUINE_LINEUP_ENGINE_TERMINATION = "GENUINE_LINEUP_ENGINE_TERMINATION"  # ∀m:LineupModel ¬OffersEngine(m, E)


def compile_german_scarcity_construction(
    pattern: GermanScarcityPattern,
    engine_code: str,
    scope_name: str = "NarrowTrim",
) -> TypologyCompileResult:
    """Compiles German automotive scarcity claims into exact domain-scoped L0 formulas."""
    eng = Const(engine_code, "Engine")
    scope_c = Const(scope_name, "LineupModel")
    vm = Var("m", "LineupModel")

    if pattern == GermanScarcityPattern.TRIM_OR_SERIES_SCOPED_FAREWELL:
        fm = Not(Atom("offers_engine_post_edition", (scope_c, eng)))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            f"[de] 德语配置/代际限定告别构式仅编译为 ¬OffersEngine({scope_name}, {engine_code})，不蕴含全品牌停产 ∀m ¬OffersEngine(m, {engine_code})。",
        )
    if pattern == GermanScarcityPattern.SUBBRAND_OR_SIBLING_ENGINE_CONTINUES:
        fm = Atom("offers_engine_post_edition", (scope_c, eng))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            f"[de] 子品牌换标或同系高配续卖编译为 OffersEngine({scope_name}, {engine_code})，与窄域告别字面相容但直接证伪全系绝版桥接。",
        )
    if pattern == GermanScarcityPattern.NEXT_GEN_ENGINE_RETURN_OR_EXTENSION:
        fm = Exists("m", "LineupModel", Atom("offers_engine_post_edition", (vm, eng)))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            f"[de] 换代重装/延期续命构式编译为 ∃m OffersEngine(m, {engine_code})，推翻此前停售/减缸预期。",
        )
    if pattern == GermanScarcityPattern.GENUINE_LINEUP_ENGINE_TERMINATION:
        fm = ForAll("m", "LineupModel", Not(Atom("offers_engine_post_edition", (vm, eng))))
        return TypologyCompileResult(
            ParseStatus.RESOLVED,
            (fm,),
            f"[de] 全系实质停产编译为全称终止 ∀m ¬OffersEngine(m, {engine_code})。",
        )
    return TypologyCompileResult(ParseStatus.UNSUPPORTED, (), "未知德语稀缺性营销构式。")
