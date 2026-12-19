# -*- coding: utf-8 -*-
"""L1 Blade: Jargon Moisture Evaporator & Valency-Aware Accountability Tracker.

Connects deterministic bureaucratic jargon evaporation and PR whitewash
accountability check while fixing blind-review defect G04 (`It rains` must NEVER
fabricate a missing human agent!).
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from enum import Enum
from typing import Dict, List, Optional, Sequence, Tuple

from .l0_calculus import Atom, Const, Exists, Formula, ParseStatus, Var


class RoleStatus(str, Enum):
    EXPLICIT = "EXPLICIT"                  # Actor explicitly named in surface clause
    IMPLICIT_BOUND = "IMPLICIT_BOUND"      # Unambiguously bound via morphology / unique topic antecedent
    UNKNOWN_OMITTED = "UNKNOWN_OMITTED"    # Agentive action with actor omitted (passive / subjectless PR)
    NOT_APPLICABLE = "NOT_APPLICABLE"      # Weather / unaccusative state change requiring no agent


class PredicateValency(str, Enum):
    ZERO_VALENT_WEATHER = "ZERO_VALENT_WEATHER"    # rain, snow (no Agent)
    UNACCUSATIVE_STATE = "UNACCUSATIVE_STATE"      # shatter, melt, expire (Patient/Theme only)
    AGENTIVE_ACTION = "AGENTIVE_ACTION"            # approve, delete, isolate, transfer, mistake (requires Agent)
    DITRANSITIVE_TRANSFER = "DITRANSITIVE_TRANSFER"  # give, send, pay (Agent, Theme, Recipient)


@dataclass(frozen=True)
class EventFrame:
    frame_id: str
    predicate: str
    valency: PredicateValency
    agent_status: RoleStatus
    agent: Optional[Const] = None
    patient: Optional[Const] = None
    recipient: Optional[Const] = None
    event_id: Optional[str] = None
    source_span: str = ""


@dataclass(frozen=True)
class AccountabilityInquiry:
    frame_id: str
    code: str
    question_zh: str
    missing_role_formula: Formula
    source_span: str


def compile_event_frame(frame: EventFrame) -> Tuple[ParseStatus, Optional[Formula], Optional[AccountabilityInquiry]]:
    """Compiles an EventFrame to an L0 Formula while respecting verb valency.

    - Weather (`rain`) or unaccusative (`shatter`) with `NOT_APPLICABLE` agent compiles cleanly
      with ZERO bogus `∃a Agent(...)` warning (fixes G04).
    - Agentive action (`delete_logs`, `make_mistake`, `handle_incident`) with `UNKNOWN_OMITTED`
      compiles to an explicit existential `∃_actor:Agent. pred(_actor, ...)` AND emits an
      AccountabilityInquiry for the omitted actor.
    """
    if frame.valency == PredicateValency.ZERO_VALENT_WEATHER:
        if frame.agent_status not in (RoleStatus.NOT_APPLICABLE,):
            return ParseStatus.INVALID_INPUT, None, None
        return ParseStatus.RESOLVED, Atom(frame.predicate, (), frame.event_id), None

    if frame.valency == PredicateValency.UNACCUSATIVE_STATE:
        if frame.patient is None:
            return ParseStatus.INVALID_INPUT, None, None
        return ParseStatus.RESOLVED, Atom(frame.predicate, (frame.patient,), frame.event_id), None

    # Agentive or ditransitive action requires an agent slot
    tail_args: List[Const] = []
    if frame.patient is not None:
        tail_args.append(frame.patient)
    if frame.valency == PredicateValency.DITRANSITIVE_TRANSFER and frame.recipient is not None:
        tail_args.append(frame.recipient)

    if frame.agent_status in (RoleStatus.EXPLICIT, RoleStatus.IMPLICIT_BOUND):
        if frame.agent is None:
            return ParseStatus.INVALID_INPUT, None, None
        atom = Atom(frame.predicate, (frame.agent, *tail_args), frame.event_id)
        return ParseStatus.RESOLVED, atom, None

    if frame.agent_status == RoleStatus.UNKNOWN_OMITTED:
        v_actor = Var("omitted_actor", sort="Agent")
        ex_formula = Exists(
            "omitted_actor",
            "Agent",
            Atom(frame.predicate, (v_actor, *tail_args), frame.event_id),
        )
        inq = AccountabilityInquiry(
            frame_id=frame.frame_id,
            code="L1_OMITTED_AGENT_INQUIRY",
            question_zh=f"动作 `{frame.predicate}` 属人为施事行为，原句隐去了具体责任主体，请指明执行人身份。",
            missing_role_formula=ex_formula,
            source_span=frame.source_span,
        )
        return ParseStatus.RESOLVED, ex_formula, inq

    return ParseStatus.INVALID_INPUT, None, None


# ---- Deterministic Boilerplate Moisture Evaporator ----

# Only strip complete, known clauses; a variable-length context can contain evidence.
_BOILERPLATE = re.compile(
    r"(?<![^，,。！？!?；;：:\n])(?:在当前行业快速发展的背景下|随着数字经济的持续发展|"
    r"综上所述|总而言之|总的来说|值得注意的是|需要指出的是|未来可期|注入新动能|谱写新篇章|迈上新台阶)"
    r"(?:[，,。！？!?；;：:]\s*|$)"
)

_LIGHT_VERB_REDUCTIONS: Tuple[Tuple[str, str], ...] = (
    ("进行深入研究", "深入研究"),
    ("进行全面排查", "全面排查"),
    ("进行快速处理", "快速处理"),
    ("作出及时响应", "及时响应"),
    ("作出严肃处理", "严肃处理"),
    ("开展专项整治", "专项整治"),
)


@dataclass(frozen=True)
class EvaporationReport:
    original_chars: int
    dehydrated_chars: int
    removed_chars: int
    dehydrated_text: str
    stripped_segments: Tuple[str, ...]


def evaporate_boilerplate(text: str) -> EvaporationReport:
    """Deterministic bureaucratic wrapper stripper (0 Token, preserves numbers & negations)."""
    stripped = [match.strip() for match in _BOILERPLATE.findall(text)]
    cur = _BOILERPLATE.sub("", text)
    for src, dst in _LIGHT_VERB_REDUCTIONS:
        if src in cur:
            stripped.append(f"{src}->{dst}")
            cur = cur.replace(src, dst)
    cur = cur.strip()
    orig_n = len(text)
    deh_n = len(cur)
    return EvaporationReport(
        original_chars=orig_n,
        dehydrated_chars=deh_n,
        removed_chars=max(0, orig_n - deh_n),
        dehydrated_text=cur,
        stripped_segments=tuple(stripped),
    )
