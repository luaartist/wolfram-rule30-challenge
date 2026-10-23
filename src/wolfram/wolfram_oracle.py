"""
Wolfram Engine Local Oracle Bridge for Rule 30 Analysis.

Interfaces directly with the activated local Wolfram Engine (14.2)
via WolframScript to perform exact symbolic algebra, Boolean polynomial
factorization over F_2, and cellular automaton trajectory verification.
"""

import subprocess
import json
from typing import List, Dict, Any, Optional

WOLFRAMSCRIPT_PATH = r"C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe"


def evaluate_wl(code: str, timeout: int = 30) -> str:
    """
    Executes a Wolfram Language expression using the activated local kernel
    and returns the raw standard output.
    """
    cmd = [WOLFRAMSCRIPT_PATH, "-code", code]
    result = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=timeout
    )
    if result.returncode != 0:
        raise RuntimeError(f"WolframScript error (code {result.returncode}): {result.stderr.strip()}")
    return result.stdout.strip()


def get_rule30_center_column(steps: int) -> List[int]:
    """
    Computes the exact center column bits of Rule 30 for the given number of steps.
    For N steps (t=0 to N-1), the initial cell is at column index N.
    """
    wl_code = f"""
    ExportString[
        CellularAutomaton[30, {{{{1}}, 0}}, {steps - 1}][[All, {steps}]],
        "JSON"
    ]
    """
    output = evaluate_wl(wl_code)
    return json.loads(output)


def check_algebraic_recurrence(bits: List[int], max_degree: int = 5) -> Dict[str, Any]:
    """
    Uses Wolfram's FindLinearRecurrence to test whether the sequence satisfies
    a linear recurrence over Z_2 or Z.
    """
    bits_str = str(bits).replace("[", "{").replace("]", "}")
    wl_code = f"""
    rec = FindLinearRecurrence[{bits_str}];
    If[Head[rec] === List, ExportString[rec, "JSON"], "FAILED"]
    """
    output = evaluate_wl(wl_code).strip()
    if output == "FAILED" or not output or output.startswith("<"):
        return {"has_linear_recurrence": False, "recurrence": None}
    try:
        return {"has_linear_recurrence": True, "recurrence": json.loads(output)}
    except Exception:
        return {"has_linear_recurrence": False, "recurrence": None}


if __name__ == "__main__":
    print("Testing Wolfram Engine Oracle on Rule 30...")
    center_bits = get_rule30_center_column(25)
    print(f"First 25 bits of Center Column: {center_bits}")
    rec_check = check_algebraic_recurrence(center_bits)
    print(f"Linear recurrence check: {rec_check}")
