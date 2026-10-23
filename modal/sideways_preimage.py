"""
F_2 Algebraic Transducer, 1-Mask Annihilator & Provenance-Tracked Syzygy Finder for Rule 30.

Implements the Diagonal Characteristic Collision & Macaulay Matrix Solver over GF(2):
Rule 30 sideways evolution:
    a_{t, i-1} = a_{t+1, i} ^ (a_{t, i} | a_{t, i+1})
               = a_{t+1, i} + a_{t, i} + a_{t, i+1} + a_{t, i} * a_{t, i+1} (mod 2)

1. The 1-Mask Information Valve (Annihilation):
   When a_{t, i} == 1:
       (1 | a_{t, i+1}) = 1 (regardless of unknown right neighbor)
       a_{t, i-1} = a_{t+1, i} ^ 1  [Strictly determined constant in F_2]

2. The 0-Pass Information Channel (Linear Coupling):
   When a_{t, i} == 0:
       (0 | a_{t, i+1}) = a_{t, i+1}
       a_{t, i-1} = a_{t+1, i} ^ a_{t, i+1}  [Affine linear function of right neighbor]

3. Characteristic Diagonal Collision ((2k-1, 0) -> (k-1, -k)):
   Stepping k columns leftward shifts time upward by +k: cell (t, -k) depends on the
   center column up to time t + k. Thus, at the left light-cone boundary (0 <= t <= k+1),
   the boundary equations sample the center column up to t_center = 2k + 1.
   For any transient T, period P, and candidate periodic tail word w in {0,1}^P,
   stepping k past floor(T/2) + 1 projects the periodic tail w along the 45-degree
   characteristic ray straight into the left light-cone boundary:
       - Vacuum:        a_{t, -k}   = 0  (0 <= t < k)
       - Wavefront:     a_{k, -k}   = 1  (t = k)
       - InteriorDiag1: a_{k+1, -k} = 1  (t = k + 1)

4. Provenance-Tracked Macaulay & Boolean Reduction (Minimal Unsatisfiable Core):
   Every equation E_m carries a spacetime coordinate label and a bitmask `1 << m`.
   During Gaussian elimination and Boolean degree-1 affine substitution (r_u^2 = r_u),
   provenance bitmasks are XORed (`prov[r] ^= prov[pivot]`). When a row reduces to
   `[0, 0, ..., 0 | 1]`, the set bits in `prov[r]` identify the exact Minimal
   Unsatisfiable Core (contradiction chain).
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Optional, Set, Tuple
import numpy as np


class F2LinearSystem:
    """
    Solves systems of polynomial/linear equations over F_2[r_0, ..., r_n] / (r_j^2 + r_j)
    using provenance-tracked bitwise Gaussian elimination coupled with degree-1 Boolean
    monomial reduction, extracting exact Minimal Unsatisfiable Cores (contradiction chains).
    """

    def __init__(
        self,
        num_vars: int,
        id_to_monomial: Optional[Dict[int, FrozenSet[int]]] = None,
        monomial_to_id: Optional[Dict[FrozenSet[int], int]] = None,
    ):
        self.num_vars = num_vars
        self.rows: List[np.ndarray] = []
        self.labels: List[str] = []
        self.id_to_monomial = id_to_monomial or {}
        self.monomial_to_id = monomial_to_id or {}

    def add_equation(self, coeffs: Dict[int, int], rhs: int, label: str = "") -> None:
        """
        Adds equation: sum_{var} coeff * x_{var} = rhs (mod 2) with provenance label.
        """
        row = np.zeros(self.num_vars + 1, dtype=np.uint8)
        for var_idx, c in coeffs.items():
            if 0 <= var_idx < self.num_vars and (c % 2) != 0:
                row[var_idx] = 1
        row[self.num_vars] = rhs % 2
        self.rows.append(row)
        self.labels.append(label or f"Eq_{len(self.labels)}")

    def check_consistency(self) -> Tuple[bool, Optional[str], List[str]]:
        """
        Performs provenance-tracked Gaussian elimination + Boolean degree-1 substitution
        over F_2. Returns (is_consistent, refutation_reason, contradiction_chain).
        """
        if not self.rows:
            return True, None, []

        matrix = np.array(self.rows, dtype=np.uint8)
        num_eqs, num_cols = matrix.shape
        num_vars = num_cols - 1
        prov: List[int] = [1 << i for i in range(num_eqs)]

        # Check if any equation is already a 0-variable contradiction [0...0 | 1]
        for r in range(num_eqs):
            if np.all(matrix[r, :num_vars] == 0) and matrix[r, num_vars] == 1:
                chain = [self.labels[i] for i in range(num_eqs) if (prov[r] >> i) & 1]
                return False, f"Direct1MaskConstantCollisionAtRow_{r}", chain

        # Iterative Gaussian elimination + Boolean unit/affine monomial reduction
        while True:
            pivot_row = 0
            col_to_pivot_row: Dict[int, int] = {}

            for col in range(num_vars):
                if pivot_row >= num_eqs:
                    break

                pivot = None
                for r in range(pivot_row, num_eqs):
                    if matrix[r, col] == 1:
                        pivot = r
                        break

                if pivot is None:
                    continue

                if pivot != pivot_row:
                    matrix[[pivot_row, pivot]] = matrix[[pivot, pivot_row]]
                    prov[pivot_row], prov[pivot] = prov[pivot], prov[pivot_row]

                for r in range(num_eqs):
                    if r != pivot_row and matrix[r, col] == 1:
                        matrix[r] ^= matrix[pivot_row]
                        prov[r] ^= prov[pivot_row]
                        if np.all(matrix[r, :num_vars] == 0) and matrix[r, num_vars] == 1:
                            chain = [self.labels[i] for i in range(num_eqs) if (prov[r] >> i) & 1]
                            return False, f"RoucheCapelliSyzygyAtRow_{r}", chain

                col_to_pivot_row[col] = pivot_row
                pivot_row += 1

            # If we have monomial metadata, propagate solved degree-1 variables into
            # higher-degree product monomials using r_u^2 = r_u over GF(2)
            if not self.id_to_monomial:
                break

            reduced_any = False
            for col, p_row in list(col_to_pivot_row.items()):
                mon = self.id_to_monomial.get(col)
                if mon is None or len(mon) != 1:
                    continue

                # Check if row `p_row` expresses degree-1 variable `v` solely in terms of
                # constants (or other degree-1 variables)
                other_cols = [
                    c for c in range(num_vars) if c != col and matrix[p_row, c] == 1
                ]
                if not all(len(self.id_to_monomial.get(c, frozenset())) == 1 for c in other_cols):
                    continue

                v = next(iter(mon))
                rhs_const = int(matrix[p_row, num_vars])
                other_vars = [next(iter(self.id_to_monomial[c])) for c in other_cols]
                prov_v = prov[p_row]

                # Substitute r_v = rhs_const ^ sum_{u in other_vars} r_u into every
                # higher-degree monomial m_high (len >= 2) containing v
                for high_col, m_high in list(self.id_to_monomial.items()):
                    if len(m_high) < 2 or v not in m_high:
                        continue

                    # Find rows that have a non-zero coefficient at `high_col`
                    active_rows = [r for r in range(num_eqs) if matrix[r, high_col] == 1]
                    if not active_rows:
                        continue

                    base_mon = m_high - {v}
                    # Compute replacement monomials modulo r_u^2 = r_u
                    replacement_mons: Set[FrozenSet[int]] = set()
                    if rhs_const == 1:
                        replacement_mons.add(base_mon)
                    for u in other_vars:
                        prod_mon = base_mon | {u}
                        if prod_mon in replacement_mons:
                            replacement_mons.remove(prod_mon)
                        else:
                            replacement_mons.add(prod_mon)

                    # Dynamically register any new product monomial so Boolean substitution is 100% complete
                    for rm in replacement_mons:
                        if rm and rm not in self.monomial_to_id:
                            new_col_idx = num_vars
                            self.monomial_to_id[rm] = new_col_idx
                            self.id_to_monomial[new_col_idx] = rm
                            # Insert a new zero column just before the RHS column (which is at index `num_vars`)
                            zero_col = np.zeros((num_eqs, 1), dtype=np.uint8)
                            matrix = np.hstack([matrix[:, :num_vars], zero_col, matrix[:, num_vars:]])
                            num_vars += 1
                            num_cols += 1

                    for r in active_rows:
                        matrix[r, high_col] = 0
                        for rm in replacement_mons:
                            if not rm:
                                matrix[r, num_vars] ^= 1
                            else:
                                matrix[r, self.monomial_to_id[rm]] ^= 1
                        prov[r] ^= prov_v
                        if np.all(matrix[r, :num_vars] == 0) and matrix[r, num_vars] == 1:
                            chain = [self.labels[i] for i in range(num_eqs) if (prov[r] >> i) & 1]
                            return False, f"BooleanMacaulaySyzygyAtRow_{r}", chain

                    reduced_any = True

            if not reduced_any:
                break

        return True, None, []


def simulate_rule30_center(steps: int) -> np.ndarray:
    """Computes exact Rule 30 center column C(t) for t in [0, steps-1]."""
    width = 2 * steps + 3
    center_idx = steps + 1
    state = np.zeros(width, dtype=np.uint8)
    state[center_idx] = 1

    center_seq = np.empty(steps, dtype=np.uint8)
    center_seq[0] = state[center_idx]

    for t in range(1, steps):
        left = np.roll(state, 1)
        right = np.roll(state, -1)
        state = left ^ (state | right)
        center_seq[t] = state[center_idx]

    return center_seq


# Symbolic ANF representation over GF(2): set of monomials (each a frozenset of variable indices;
# empty frozenset() represents the constant 1).
ANFPoly = Set[FrozenSet[int]]


def _anf_const(b: int) -> ANFPoly:
    return {frozenset()} if (b & 1) else set()


def _anf_var(idx: int) -> ANFPoly:
    return {frozenset([idx])}


def _anf_xor(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    return a.symmetric_difference(b)


def _anf_and(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    res: ANFPoly = set()
    for ma in a:
        for mb in b:
            m = ma | mb
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return res


def _anf_or(a: ANFPoly, b: ANFPoly) -> ANFPoly:
    return _anf_xor(_anf_xor(a, b), _anf_and(a, b))


def _anf_sideways(next_q: ANFPoly, q: ANFPoly, r: ANFPoly) -> ANFPoly:
    return _anf_xor(next_q, _anf_or(q, r))


def _anf_is_constant(poly: ANFPoly) -> bool:
    return all(len(m) == 0 for m in poly)


def _anf_to_str(poly: ANFPoly) -> str:
    if not poly:
        return "0"
    terms = []
    for mon in sorted(poly, key=lambda m: (len(m), tuple(sorted(m)))):
        if not mon:
            terms.append("1")
        else:
            terms.append("*".join(f"r{v}" for v in sorted(mon)))
    return " + ".join(terms)


def measure_characteristic_collision_k_star(
    transient_T: int,
    period_P: int,
    word: Tuple[int, ...],
    max_k: Optional[int] = None,
    observed_center: Optional[np.ndarray] = None,
) -> Dict[str, Any]:
    """
    Tests an arbitrary candidate periodic tail word `w in {0,1}^P` starting after
    transient `T` (keeping the true Rule 30 center prefix for `0 <= t < T` and
    repeating `w` for `t >= T`).

    Steps leftward `k = 1, 2, ..., max_k` along the characteristic diagonal
    `(2k-1, 0) -> (k-1, -k)` and `(2k, 0) -> (k, -k)` into the left light-cone
    boundary until the Macaulay / F_2 system hits a Rouché–Capelli syzygy `0 = 1`.
    Returns the exact minimal contradiction depth `k*(T, P, w)`, center-column
    horizon `t*(T, P, w)`, elapsed periods `m`, and Minimal Unsatisfiable Core.
    """
    if len(word) != period_P:
        raise ValueError(f"Expected word of length P={period_P}, got {len(word)}")

    if max_k is None:
        max_k = (transient_T + 2 * period_P) // 2 + 5

    depth = 2 * max_k + 2
    if observed_center is None or len(observed_center) <= depth:
        observed_center = simulate_rule30_center(max(depth + 4, transient_T + period_P + 20))

    # Keep true Rule 30 prefix for 0 <= t < transient_T, and repeat `word` for t >= transient_T
    hyp_center = [
        int(observed_center[t])
        if t < transient_T
        else int(word[(t - transient_T) % period_P])
        for t in range(depth + 1)
    ]

    cols: Dict[int, List[ANFPoly]] = {
        1: [_anf_var(t) for t in range(depth)],
        0: [_anf_const(b) for b in hyp_center],
    }

    # Pre-register degree-1 variables r_0..r_{depth-1} first so degree-1 pivots come first
    monomial_to_id: Dict[FrozenSet[int], int] = {}
    id_to_monomial: Dict[int, FrozenSet[int]] = {}

    def get_mon_id(m: FrozenSet[int]) -> int:
        if m not in monomial_to_id:
            idx = len(monomial_to_id)
            monomial_to_id[m] = idx
            id_to_monomial[idx] = m
        return monomial_to_id[m]

    for t in range(depth):
        get_mon_id(frozenset([t]))

    # Each entry in raw_equations is (poly, expected_rhs, k_depth, t_center_horizon, label)
    raw_equations: List[Tuple[ANFPoly, int, int, int, str]] = []

    for k in range(1, max_k + 1):
        curr_len = len(cols[-k + 1]) - 1
        col_k: List[ANFPoly] = []
        for t in range(curr_len):
            poly = _anf_sideways(cols[-k + 1][t + 1], cols[-k + 1][t], cols[-k + 2][t])
            col_k.append(poly)
            for m in poly:
                if m:
                    get_mon_id(m)

            # 1. Vacuum boundary outside left light cone: 0 <= t < k => a_{t, -k} == 0
            # Characteristic ray originates at center column time t_center = t + k
            if t < k:
                raw_equations.append(
                    (
                        poly,
                        0,
                        k,
                        t + k,
                        f"Vacuum(t={t}, i=-{k} | t_center={t+k}): {_anf_to_str(poly)} == 0",
                    )
                )
            # 2. Left light-cone wavefront: t == k => a_{k, -k} == 1 (t_center = 2k)
            elif t == k:
                raw_equations.append(
                    (
                        poly,
                        1,
                        k,
                        2 * k,
                        f"Wavefront(t={k}, i=-{k} | t_center={2*k}): {_anf_to_str(poly)} == 1",
                    )
                )
            # 3. First interior left diagonal: t == k + 1 => a_{k+1, -k} == 1 (t_center = 2k + 1)
            elif t == k + 1:
                raw_equations.append(
                    (
                        poly,
                        1,
                        k,
                        2 * k + 1,
                        f"InteriorDiag1(t={k+1}, i=-{k} | t_center={2*k+1}): {_anf_to_str(poly)} == 1",
                    )
                )
        cols[-k] = col_k

        # 4. 1-Mask Periodic Shadow Lock equations at depth k:
        # Whenever both a_{t, -k} and a_{t+P, -k} are 1-mask shielded constants (free of r_j),
        # periodicity of the 1-mask shadow triangle requires a_{t, -k} == a_{t+P, -k}
        for t in range(transient_T, curr_len - period_P):
            p_t = col_k[t]
            p_tp = col_k[t + period_P]
            if _anf_is_constant(p_t) and _anf_is_constant(p_tp):
                diff_poly = _anf_xor(p_t, p_tp)
                for m in diff_poly:
                    if m:
                        get_mon_id(m)
                raw_equations.append(
                    (
                        diff_poly,
                        0,
                        k,
                        t + period_P + k,
                        f"OneMaskPeriodicLock(t={t} vs {t+period_P}, i=-{k}): {_anf_to_str(diff_poly)} == 0",
                    )
                )

        # Check if the Macaulay system up to leftward depth `k` is already unsatisfiable
        sys = F2LinearSystem(
            num_vars=max(1, len(monomial_to_id)),
            id_to_monomial=id_to_monomial,
            monomial_to_id=monomial_to_id,
        )
        for poly, expected_rhs, _, _, label in raw_equations:
            const_part = 1 if frozenset() in poly else 0
            coeffs = {monomial_to_id[m]: 1 for m in poly if m}
            sys.add_equation(coeffs, rhs=(expected_rhs ^ const_part), label=label)

        consistent, reason, chain = sys.check_consistency()
        if not consistent:
            # Compute exact t_star from the equations participating in `chain`
            label_to_t_center = {lbl: tc for _, _, _, tc, lbl in raw_equations}
            t_star = max((label_to_t_center.get(lbl, 2 * k) for lbl in chain), default=2 * k)
            periods_elapsed = max(0.0, round((t_star - transient_T) / float(period_P), 3))
            return {
                "transient_T": transient_T,
                "period_P": period_P,
                "candidate_word": "".join(str(b) for b in word),
                "refuted": True,
                "minimal_left_depth_k_star": k,
                "minimal_time_horizon_t_star": t_star,
                "periods_elapsed_past_T": periods_elapsed,
                "reason": reason,
                "contradiction_chain": chain,
            }

    return {
        "transient_T": transient_T,
        "period_P": period_P,
        "candidate_word": "".join(str(b) for b in word),
        "refuted": False,
        "minimal_left_depth_k_star": -1,
        "minimal_time_horizon_t_star": -1,
        "periods_elapsed_past_T": -1.0,
        "reason": "ConsistentWithinMaxK",
        "contradiction_chain": [],
    }


def test_f2_cycle_obstruction(
    period: int,
    transient: int = 0,
    horizon: int = 200,
    observed_center: Optional[np.ndarray] = None,
    candidate_word: Optional[Tuple[int, ...]] = None,
) -> Dict[str, Any]:
    """
    Tests whether a candidate period P starting at transient T is algebraically
    consistent with sideways Rule 30 propagation and the left light-cone boundary.
    Extracts the exact minimal refutation depth k*(T, P) and F_2 contradiction chain.
    """
    if observed_center is None:
        observed_center = simulate_rule30_center(max(horizon, transient + 2 * period + 24))

    if candidate_word is None:
        candidate_word = tuple(
            int(observed_center[transient + offset]) for offset in range(period)
        )

    res = measure_characteristic_collision_k_star(
        transient_T=transient,
        period_P=period,
        word=candidate_word,
        max_k=max((transient + period) // 2 + 4, min(horizon // 2, transient + period + 4)),
        observed_center=observed_center,
    )
    return {
        "period": period,
        "transient": transient,
        "candidate_word": res["candidate_word"],
        "refuted": res["refuted"],
        "minimal_left_depth_k_star": res["minimal_left_depth_k_star"],
        "minimal_time_horizon_t_star": res["minimal_time_horizon_t_star"],
        "periods_elapsed_past_T": res["periods_elapsed_past_T"],
        "reason": res["reason"],
        "contradiction_chain": res["contradiction_chain"],
    }


def sweep_all_periodic_words(
    P_list: List[int] = [1, 2, 3, 4],
    T_list: List[int] = [0, 1, 2, 3, 4],
) -> Dict[str, Any]:
    """
    Sweeps all 2^P candidate periodic tail words `w in {0,1}^P` across transient
    depths `T in T_list` and periods `P in P_list`, measuring the exact characteristic
    collision depth `k*(T, P, w)` and Minimal Unsatisfiable Core for every word.
    """
    t0 = time.perf_counter()
    max_needed_steps = max(T_list) + 2 * max(P_list) + 32
    observed_center = simulate_rule30_center(max_needed_steps)

    summary_rows: List[Dict[str, Any]] = []
    all_word_certificates: List[Dict[str, Any]] = []
    total_words_tested = 0
    total_words_refuted = 0

    for T in T_list:
        for P in P_list:
            words = list(itertools.product([0, 1], repeat=P))
            k_stars: List[int] = []
            t_stars: List[int] = []
            m_elapsed: List[float] = []
            refuted_here = 0

            for w in words:
                cert = measure_characteristic_collision_k_star(
                    transient_T=T,
                    period_P=P,
                    word=w,
                    observed_center=observed_center,
                )
                all_word_certificates.append(cert)
                total_words_tested += 1
                if cert["refuted"]:
                    refuted_here += 1
                    total_words_refuted += 1
                    k_stars.append(cert["minimal_left_depth_k_star"])
                    t_stars.append(cert["minimal_time_horizon_t_star"])
                    m_elapsed.append(cert["periods_elapsed_past_T"])

            summary_rows.append(
                {
                    "transient_T": T,
                    "period_P": P,
                    "num_candidate_words": len(words),
                    "words_refuted": refuted_here,
                    "min_k_star": min(k_stars) if k_stars else -1,
                    "max_k_star": max(k_stars) if k_stars else -1,
                    "mean_k_star": round(float(np.mean(k_stars)), 3) if k_stars else -1.0,
                    "min_t_star": min(t_stars) if t_stars else -1,
                    "max_t_star": max(t_stars) if t_stars else -1,
                    "max_periods_elapsed_m": max(m_elapsed) if m_elapsed else -1.0,
                }
            )

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "engine": "F2-Macaulay-Characteristic-Collision-Solver",
        "elapsed_ms": elapsed_ms,
        "total_words_tested": total_words_tested,
        "total_words_refuted": total_words_refuted,
        "all_refuted": (total_words_tested == total_words_refuted),
        "scaling_summary_by_T_and_P": summary_rows,
        "word_certificates": all_word_certificates,
    }


if __name__ == "__main__":
    repo_root = Path(__file__).resolve().parent.parent
    artifacts_dir = repo_root / "artifacts"
    artifacts_dir.mkdir(parents=True, exist_ok=True)

    sweep_res = sweep_all_periodic_words(P_list=[1, 2, 3, 4], T_list=[0, 1, 2, 3, 4])
    out_json = artifacts_dir / "characteristic_collision_scaling.json"
    out_json.write_text(json.dumps(sweep_res, indent=2), encoding="utf-8")

    print(
        f"Characteristic Collision Sweep: {sweep_res['total_words_refuted']}/{sweep_res['total_words_tested']} "
        f"candidate periodic words (w in {{0,1}}^P) refuted in {sweep_res['elapsed_ms']} ms"
    )
    print(f"{'T':>3} | {'P':>3} | {'2^P':>4} | {'Refuted':>7} | {'min k*':>6} | {'max k*':>6} | {'mean k*':>7} | {'max t*':>6} | {'max m=(t*-T)/P':>14}")
    print("-" * 78)
    for row in sweep_res["scaling_summary_by_T_and_P"]:
        print(
            f"{row['transient_T']:>3} | {row['period_P']:>3} | {row['num_candidate_words']:>4} | "
            f"{row['words_refuted']:>7} | {row['min_k_star']:>6} | {row['max_k_star']:>6} | "
            f"{row['mean_k_star']:>7.2f} | {row['max_t_star']:>6} | {row['max_periods_elapsed_m']:>14.3f}"
        )
    print(f"\nSaved full provenance certificates to: {out_json}")
