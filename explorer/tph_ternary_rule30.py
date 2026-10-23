#!/usr/bin/env python3
"""
TPH O(N) 3-Arm Ternary Sideways Preimage & ANF Obstruction Explorer for Rule 30
===============================================================================
Connects the 729-state (3^6) TPH ternary world-model geometry to Stephen Wolfram's
Rule 30 Prize Problem 1 (Center Column Non-Periodicity):

  Forward Rule 30:   a_{t+1, i} = a_{t, i-1} ^ (a_{t, i} | a_{t, i+1})
  Sideways Inverse:  a_{t, i-1} = a_{t+1, i} ^ (a_{t, i} | a_{t, i+1})

Three Reasoning Arms:
  1. Arm TPH-1 (Ternary Kleene Shielding Propagator):
     Uses balanced ternary {-1 (False), 0 (Unconstrained *), +1 (True)}.
     Exploits Theorem 5 (`trit_sideways_masking_when_q_true`): whenever a_{t, i} = +1,
     (a_{t, i} | *) = +1, completely shielding a_{t, i-1} from unknown right-column bits!
  2. Arm TPH0 (729-State 2x3 Causal Block Census):
     Classifies all 3^6 = 729 ternary 2x3 spacetime neighborhoods into valid vs.
     sideways-forbidden (conflict) states.
  3. Arm TPH+1 (Symbolic GF(2) ANF & Periodicity Obstruction Finder):
     Computes exact refutation certificates for candidate periods P and transients T,
     and tracks the exact polynomial degree / variable dependency of sideways preimages.
"""

from __future__ import annotations

import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

# Balanced ternary constants matching Lean 4 `Trit`
TRIT_FALSE = -1  # 0 in Boolean
TRIT_FREE = 0    # * (unconstrained)
TRIT_TRUE = 1    # 1 in Boolean


def bool_to_trit(b: int) -> int:
    return TRIT_TRUE if b else TRIT_FALSE


def trit_to_str(t: int) -> str:
    if t == TRIT_FALSE:
        return "0"
    if t == TRIT_TRUE:
        return "1"
    return "*"


def trit_or(a: int, b: int) -> int:
    """Kleene 3-valued OR: +1 dominates even when the other operand is 0 (*)."""
    if a == TRIT_TRUE or b == TRIT_TRUE:
        return TRIT_TRUE
    if a == TRIT_FALSE and b == TRIT_FALSE:
        return TRIT_FALSE
    return TRIT_FREE


def trit_xor(a: int, b: int) -> int:
    """Kleene 3-valued XOR: determined iff both operands are determined."""
    if a == TRIT_FREE or b == TRIT_FREE:
        return TRIT_FREE
    return TRIT_TRUE if a != b else TRIT_FALSE


def trit_rule30_sideways(next_q: int, q: int, r: int) -> int:
    """
    Sideways (leftward) ternary Rule 30 step:
      a_{t, i-1} = a_{t+1, i} ^ (a_{t, i} | a_{t, i+1})
    When q == +1 (True), `trit_or(+1, r)` is +1 even if r == 0 (*).
    """
    return trit_xor(next_q, trit_or(q, r))


def simulate_rule30_cone(max_t: int) -> Dict[Tuple[int, int], int]:
    """Simulate exact Rule 30 spacetime cone from single black cell a_{0, 0} = 1."""
    cone: Dict[Tuple[int, int], int] = {(0, 0): 1}
    for t in range(max_t):
        for i in range(-t - 1, t + 2):
            p = cone.get((t, i - 1), 0)
            q = cone.get((t, i), 0)
            r = cone.get((t, i + 1), 0)
            cone[(t + 1, i)] = p ^ (q | r)
    return cone


@dataclass
class TernaryShieldAnalysis:
    steps_analyzed: int
    center_ones_count: int
    center_ones_ratio: float
    determined_counts_by_left_column: Dict[int, int]
    determined_ratios_by_left_column: Dict[int, float]
    max_shield_depth_reached: int


def analyze_ternary_shielding(center_col: List[int], max_left_cols: int = 8) -> TernaryShieldAnalysis:
    """
    Arm TPH-1: Given ONLY the center column a_{t, 0} in {-1, +1} and assuming the right
    column a_{t, 1} is completely unconstrained (0 / *), propagate leftward to see how
    many cells in columns i = -1, -2, ..., -max_left_cols are uniquely determined purely
    by the `q = +1` OR-masking law (`trit_sideways_masking_when_q_true`).
    """
    n_steps = len(center_col)
    # columns[i][t] stores trit at column i, time t
    columns: Dict[int, List[int]] = {
        1: [TRIT_FREE] * n_steps,
        0: [bool_to_trit(b) for b in center_col],
    }

    determined_counts: Dict[int, int] = {}
    determined_ratios: Dict[int, float] = {}
    max_depth = 0

    for col_idx in range(0, -max_left_cols, -1):
        curr_len = len(columns[col_idx]) - 1
        if curr_len <= 0:
            break
        left_col: List[int] = []
        for t in range(curr_len):
            next_q = columns[col_idx][t + 1]
            q = columns[col_idx][t]
            r = columns[col_idx + 1][t]
            p = trit_rule30_sideways(next_q, q, r)
            left_col.append(p)
        target_col = col_idx - 1
        columns[target_col] = left_col
        det_count = sum(1 for x in left_col if x != TRIT_FREE)
        determined_counts[target_col] = det_count
        determined_ratios[target_col] = round(det_count / len(left_col), 6)
        if det_count > 0:
            max_depth = abs(target_col)

    ones = sum(center_col)
    return TernaryShieldAnalysis(
        steps_analyzed=n_steps,
        center_ones_count=ones,
        center_ones_ratio=round(ones / max(1, n_steps), 6),
        determined_counts_by_left_column=determined_counts,
        determined_ratios_by_left_column=determined_ratios,
        max_shield_depth_reached=max_depth,
    )


@dataclass
class Census729Result:
    total_ternary_blocks: int
    consistent_blocks: int
    contradictory_blocks: int
    deterministic_preimage_blocks: int
    shielded_by_center_true_blocks: int


def run_729_ternary_block_census() -> Census729Result:
    """
    Arm TPH0: Exhaustively enumerate all 3^6 = 729 states of a 2x3 ternary spacetime block:
      Row t:   (p,      q,      r)
      Row t+1: (next_p, next_q, next_r)
    Check consistency with the sideways Rule 30 constraint at cell (t+1, i):
      p == trit_rule30_sideways(next_q, q, r)
    """
    trits = (TRIT_FALSE, TRIT_FREE, TRIT_TRUE)
    total = 0
    consistent = 0
    contradictory = 0
    deterministic_preimage = 0
    shielded_by_q = 0

    for p in trits:
        for q in trits:
            for r in trits:
                for next_p in trits:
                    for next_q in trits:
                        for next_r in trits:
                            total += 1
                            inferred_p = trit_rule30_sideways(next_q, q, r)
                            if inferred_p != TRIT_FREE:
                                deterministic_preimage += 1
                                if q == TRIT_TRUE and r == TRIT_FREE:
                                    shielded_by_q += 1
                            # Conflict occurs iff both p and inferred_p are determined and unequal
                            if p != TRIT_FREE and inferred_p != TRIT_FREE and p != inferred_p:
                                contradictory += 1
                            else:
                                consistent += 1

    assert total == 729, f"Expected 729 states, got {total}"
    return Census729Result(
        total_ternary_blocks=total,
        consistent_blocks=consistent,
        contradictory_blocks=contradictory,
        deterministic_preimage_blocks=deterministic_preimage,
        shielded_by_center_true_blocks=shielded_by_q,
    )


# ---------------------------------------------------------------------------
# Arm TPH+1: Symbolic GF(2) Algebraic Normal Form (ANF) Sideways Engine
# ---------------------------------------------------------------------------
# An ANF polynomial over GF(2) is represented as a set of monomials, where each
# monomial is a frozenset of variable indices (empty frozenset() == constant 1).

ANFPoly = Set[FrozenSet[int]]


def anf_zero() -> ANFPoly:
    return set()


def anf_one() -> ANFPoly:
    return {frozenset()}


def anf_var(var_id: int) -> ANFPoly:
    return {frozenset([var_id])}


def anf_const(val: int) -> ANFPoly:
    return anf_one() if (val & 1) else anf_zero()


def anf_xor(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    """Addition in GF(2)[x_0, ...]/(x_i^2 - x_i) is symmetric difference of monomials."""
    return a.symmetric_difference(b)


def anf_and(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    """Multiplication in GF(2)[x_0, ...]/(x_i^2 - x_i) merges monomial variable sets."""
    res: ANFPoly = set()
    for ma in a:
        for mb in b:
            prod = ma | mb
            if prod in res:
                res.remove(prod)
            else:
                res.add(prod)
    return res


def anf_or(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    """a | b = a + b + a*b (mod 2)."""
    return anf_xor(anf_xor(a, b), anf_and(a, b))


def anf_rule30_sideways(next_q: ANFPoly, q: ANFPoly, r: ANFPoly) -> ANFPoly:
    """Exact symbolic sideways Rule 30 step over GF(2)."""
    return anf_xor(next_q, anf_or(q, r))


def anf_is_constant(p: ANFPoly) -> Optional[int]:
    if not p:
        return 0
    if p == {frozenset()}:
        return 1
    return None


@dataclass
class SymbolicSidewaysReport:
    window_steps: int
    left_columns_computed: int
    constant_cells_by_column: Dict[int, int]
    avg_monomial_count_by_column: Dict[int, float]
    boundary_constraint_equations_extracted: int


def run_symbolic_anf_sideways(center_col: List[int], max_left_cols: int = 5) -> SymbolicSidewaysReport:
    """
    Propagate symbolic right-column variables r_t = x_t leftward through the known
    center column over GF(2), measuring how many cells collapse to constants vs.
    produce boundary polynomial equations at the left light-cone edge (i < -t).
    """
    n_steps = len(center_col)
    cols: Dict[int, List[ANFPoly]] = {
        1: [anf_var(t) for t in range(n_steps)],
        0: [anf_const(b) for b in center_col],
    }

    const_counts: Dict[int, int] = {}
    avg_monomials: Dict[int, float] = {}
    boundary_eqs = 0

    for col_idx in range(0, -max_left_cols, -1):
        curr_len = len(cols[col_idx]) - 1
        if curr_len <= 0:
            break
        target_col = col_idx - 1
        left_polys: List[ANFPoly] = []
        for t in range(curr_len):
            p_poly = anf_rule30_sideways(cols[col_idx][t + 1], cols[col_idx][t], cols[col_idx + 1][t])
            left_polys.append(p_poly)
            # Outside the left light cone (t < abs(target_col)), spacetime must be 0!
            if t < abs(target_col):
                 boundary_eqs += 1
        cols[target_col] = left_polys
        const_counts[target_col] = sum(1 for poly in left_polys if anf_is_constant(poly) is not None)
        avg_monomials[target_col] = round(
            sum(len(poly) for poly in left_polys) / max(1, len(left_polys)), 2
        )

    return SymbolicSidewaysReport(
        window_steps=n_steps,
        left_columns_computed=max_left_cols,
        constant_cells_by_column=const_counts,
        avg_monomial_count_by_column=avg_monomials,
        boundary_constraint_equations_extracted=boundary_eqs,
    )


@dataclass
class PeriodRefutationCertificate:
    period_p: int
    transient_t: int
    earliest_conflict_step: int
    center_value_at_t: int
    center_value_at_t_plus_p: int


def verify_non_periodicity_window(
    center_col: List[int], max_period: int = 64, max_transient: int = 64
) -> List[PeriodRefutationCertificate]:
    """
    Generate constructive finite refutation certificates proving that for every
    (T, P) in [0..max_transient] x [1..max_period], the center column violates
    C(t + P) == C(t) at an explicit earliest step `t_conflict`.
    """
    certs: List[PeriodRefutationCertificate] = []
    n = len(center_col)
    for p in range(1, max_period + 1):
        for t0 in range(0, min(max_transient, n - p)):
            conflict_t = None
            for t in range(t0, n - p):
                if center_col[t] != center_col[t + p]:
                    conflict_t = t
                    break
            if conflict_t is not None:
                certs.append(
                    PeriodRefutationCertificate(
                        period_p=p,
                        transient_t=t0,
                        earliest_conflict_step=conflict_t,
                        center_value_at_t=center_col[conflict_t],
                        center_value_at_t_plus_p=center_col[conflict_t + p],
                    )
                )
    return certs


def run_full_exploration(max_t: int = 256) -> Dict[str, object]:
    t0 = time.perf_counter()
    cone = simulate_rule30_cone(max_t)

    # Verify global leftward bijectivity across the entire simulated light cone
    sideways_checks = 0
    sideways_mismatches = 0
    for t in range(max_t):
        for i in range(-t, t + 1):
            p_actual = cone.get((t, i - 1), 0)
            next_q = cone.get((t + 1, i), 0)
            q = cone.get((t, i), 0)
            r = cone.get((t, i + 1), 0)
            p_reconstructed = next_q ^ (q | r)
            sideways_checks += 1
            if p_actual != p_reconstructed:
                sideways_mismatches += 1

    center_col = [cone[(t, 0)] for t in range(max_t + 1)]
    shield_report = analyze_ternary_shielding(center_col, max_left_cols=8)
    census_729 = run_729_ternary_block_census()
    anf_report = run_symbolic_anf_sideways(center_col[:28], max_left_cols=5)
    refutations = verify_non_periodicity_window(center_col, max_period=32, max_transient=32)

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 2)
    return {
        "engine": "TPH-3Arm-Ternary-Rule30-Explorer",
        "max_t": max_t,
        "elapsed_ms": elapsed_ms,
        "leftward_bijectivity_verification": {
            "spacetime_cells_checked": sideways_checks,
            "mismatches": sideways_mismatches,
            "verified": sideways_mismatches == 0,
        },
        "arm_tph_minus_1_ternary_shielding": asdict(shield_report),
        "arm_tph_0_census_729": asdict(census_729),
        "arm_tph_plus_1_symbolic_anf": asdict(anf_report),
        "period_refutations_summary": {
            "pairs_tested": len(refutations),
            "all_periods_refuted": len(refutations) == 32 * 32,
            "max_conflict_lag_observed": max(
                (c.earliest_conflict_step - c.transient_t for c in refutations), default=0
            ),
            "sample_certificates": [asdict(c) for c in refutations[:5]],
        },
    }


if __name__ == "__main__":
    results = run_full_exploration(max_t=256)
    out_path = Path(__file__).resolve().parent.parent / "artifacts" / "tph_rule30_exploration.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(json.dumps(results, indent=2))
    print(f"\nSaved exploration report to: {out_path}")
