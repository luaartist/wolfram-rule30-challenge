"""
Wolfram Rule 30 Challenge Unified Orchestrator CLI.

Coordinates the Modal GPU serverless compute engine, local Wolfram Engine oracle,
and Lean 4 Automata formal proof verification bridge.
"""

import argparse
import sys
from src.wolfram.wolfram_oracle import get_rule30_center_column, check_algebraic_recurrence
from src.automata.bridge import format_lean_cycle_obstruction_lemma, AutomataMCPClient
from modal.sideways_preimage import analyze_cycle_obstructions_batch


def main():
    parser = argparse.ArgumentParser(description="Wolfram Rule 30 Challenge Orchestrator")
    parser.add_argument("--test-wolfram", action="store_true", help="Test local activated Wolfram Engine kernel")
    parser.add_argument("--test-sideways", action="store_true", help="Test sideways preimage constraint solver")
    parser.add_argument("--steps", type=int, default=30, help="Number of time steps to compute")
    parser.add_argument("--period-range", nargs=2, type=int, default=[1, 100], help="Start and end period to test")
    parser.add_argument("--generate-lean", type=int, help="Generate Lean 4 cycle obstruction lemma for period P")

    args = parser.parse_args()

    if args.test_wolfram:
        print(f"[*] Calling local Wolfram Engine kernel for {args.steps} steps...")
        center_bits = get_rule30_center_column(args.steps)
        print(f"[+] Center Column C(0..{args.steps - 1}): {center_bits}")
        rec = check_algebraic_recurrence(center_bits)
        print(f"[+] Algebraic Recurrence Check: {rec}")

    elif args.test_sideways:
        p_start, p_end = args.period_range
        print(f"[*] Testing sideways cycle obstructions for periods {p_start}..{p_end} (horizon={args.steps})...")
        results = analyze_cycle_obstructions_batch(p_start, p_end, max_steps=args.steps)
        refuted = [r for r in results if r["refuted"]]
        print(f"[+] Refuted {len(refuted)} / {len(results)} candidate periods.")
        if refuted:
            sample = refuted[0]
            print(f"[+] Sample Refutation: Period {sample['period']} refuted at step {sample.get('mismatch_step', 'N/A')}")

    elif args.generate_lean:
        p = args.generate_lean
        print(f"[*] Synthesizing Lean 4 cycle obstruction lemma for period P={p}...")
        lean_code = format_lean_cycle_obstruction_lemma(p, violation_step=p + 1, violation_col=-p - 2)
        print(lean_code)

    else:
        parser.print_help()


if __name__ == "__main__":
    main()
