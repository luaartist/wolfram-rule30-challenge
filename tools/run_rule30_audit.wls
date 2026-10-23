#!/usr/bin/env wolframscript
(* Pure Symbolic Wolfram Engine Audit Script for Rule 30 — No LLMSynthesize *)

scriptDir = DirectoryName[$InputFileName];
repoRoot = ParentDirectory[scriptDir];
wlPath = FileNameJoin[{repoRoot, "wolfram", "Rule30Companion.wl"}];

Get[wlPath];

(* Sweep periods P = 1..16 dynamically to measure minimal refutation depth k*(P) and t*(P) *)
scalingSweep = WolframRule30`SweepMinimalDepthScalingLaw[16, 0];

res = <|
  "engine_used" -> "wolframscript_local_kernel",
  "wolfram_version" -> $Version,
  "anf_equivalence_ok" -> WolframRule30`VerifyANFEquivalence[],
  "leftward_bijectivity_ok" -> WolframRule30`VerifyLeftwardBijectivity[],
  "ternary_shielding_q1_ok" -> WolframRule30`VerifyTernaryShielding[],
  "left_diagonal_periods_ok" -> WolframRule30`VerifyLeftDiagonalPeriods[128],
  "symbolic_sideways_groebner" -> WolframRule30`SymbolicSidewaysPreimageEquations[7],
  "period_obstruction_certificates" -> scalingSweep,
  "rule30_cone_10" -> CellularAutomaton[30, {{1}, 0}, 10],
  "center_col_first_32" -> Table[
    CellularAutomaton[30, {{1}, 0}, 31][[t, 32]],
    {t, 1, 32}
  ]
|>;

outJsonPath = FileNameJoin[{repoRoot, "artifacts", "wolfram_kernel_raw.json"}];
If[!DirectoryQ[DirectoryName[outJsonPath]], CreateDirectory[DirectoryName[outJsonPath]]];
Export[outJsonPath, res, "RawJSON"];
Print["WOLFRAM_RAW_JSON_WRITTEN:" <> outJsonPath];
