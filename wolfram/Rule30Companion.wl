(* ::Package:: *)
(* Wolfram Companion Map for WolframRule30.Rule30Challenge & Rule30.lean *)

BeginPackage["WolframRule30`"];

Rule30ANF::usage = "Rule30ANF[p, q, r] computes p + q + r + q*r mod 2.";
Rule30SidewaysInverse::usage = "Rule30SidewaysInverse[nextQ, q, r] recovers left neighbor p over GF(2).";
VerifyANFEquivalence::usage = "Verifies Boolean Rule 30 equals p + q + r + q*r mod 2 on all 8 states.";
VerifyLeftwardBijectivity::usage = "Verifies symbolic and truth-table leftward inversion.";
VerifyTernaryShielding::usage = "Verifies the L-Run Left-Cone Parity Alternation Hierarchy (k=1, 2, 3, 4) symbolically over GF(2).";
VerifyLeftDiagonalPeriods::usage = "Verifies period-doubling on left-flanking diagonals of Rule 30.";
SymbolicSidewaysPreimageEquations::usage = "Symbolically expands sideways Rule 30 polynomials over GF(2) and verifies GroebnerBasis reduction.";
ComputeMinimalRefutationDepth::usage = "Computes the exact minimal leftward depth k*(P) and time horizon t*(P) required to algebraically refute period P, plus the Minimal Unsatisfiable Core.";
SweepMinimalDepthScalingLaw::usage = "Sweeps periods P = 1..maxP to establish the empirical scaling law k*(P) and t*(P).";
MeasureWordCharacteristicCollision::usage = "Measures exact minimal leftward depth k*(T, P, w) for an arbitrary candidate periodic word w in {0,1}^P after transient T.";
SweepAllPeriodicWords::usage = "Sweeps all 2^P candidate periodic tail words w in {0,1}^P at transient T to measure k*(T, P, w).";

Begin["`Private`"];

Rule30ANF[p_, q_, r_] := PolynomialMod[Expand[p + q + r + q * r], 2];

Rule30SidewaysInverse[nextQ_, q_, r_] := PolynomialMod[Expand[nextQ + q + r + q * r], 2];

ReduceGF2[poly_, vars_List] := Module[{idrels},
  If[NumberQ[poly], Return[Mod[poly, 2]]];
  idrels = Table[v^2 - v, {v, vars}];
  PolynomialMod[Last[PolynomialReduce[Expand[poly], idrels, vars, Modulus -> 2]], 2]
];

VerifyANFEquivalence[] := Module[{anfTable, boolTable},
  boolTable = Table[
    Boole[Xor[p == 1, Or[q == 1, r == 1]]],
    {p, 0, 1}, {q, 0, 1}, {r, 0, 1}
  ];
  anfTable = Table[
    Rule30ANF[p, q, r],
    {p, 0, 1}, {q, 0, 1}, {r, 0, 1}
  ];
  boolTable === anfTable
];

VerifyLeftwardBijectivity[] := Module[{p, q, r, symbolicCheck, tableCheck},
  symbolicCheck = (ReduceGF2[Rule30SidewaysInverse[Rule30ANF[p, q, r], q, r], {p, q, r}] === p);
  tableCheck = AllTrue[
    Tuples[{0, 1}, 3],
    Function[{tup},
      Rule30SidewaysInverse[Rule30ANF[tup[[1]], tup[[2]], tup[[3]]], tup[[2]], tup[[3]]] == tup[[1]]
    ]
  ];
  symbolicCheck && tableCheck
];

(* Verifies all four Core Lean 4 L-Run Parity Alternation Theorems symbolically over GF(2):
   1. Depth-1 (`configAt_mask_one_left`): q0 = 1 => a_{t, i-1} = 1 + nextQ (mod 2), free of r0
   2. Depth-2 (`two_consecutive_ones_clone_to_depth2`): (q0=1, q1=1, q2=c2) => a_{t, i-2} == c2, free of {r0, r1}
   3. Depth-3 (`three_consecutive_ones_negate_to_depth3`): (q0=1, q1=1, q2=1, q3=c3) => a_{t, i-3} == 1 + c3 (mod 2), free of {r0, r1, r2}
   4. Depth-4 (`four_consecutive_ones_clone_to_depth4`): (q0=1, q1=1, q2=1, q3=1, q4=c4) => a_{t, i-4} == c4, free of {r0, r1, r2, r3} *)
VerifyTernaryShielding[] := Module[
  {c2, c3, c4, r0, r1, r2, r3, vars,
   d1t0, d1t1, d1t2, d1t3,
   d2t0, d2t1, d2t2,
   d3t0, d3t1,
   d4t0,
   check1, check2, check3, check4},
  vars = {c2, c3, c4, r0, r1, r2, r3};

  (* 1 & 2: Assume q0 = 1, q1 = 1, q2 = c2 *)
  d1t0 = ReduceGF2[Rule30SidewaysInverse[1, 1, r0], vars];
  d1t1 = ReduceGF2[Rule30SidewaysInverse[c2, 1, r1], vars];
  d2t0 = ReduceGF2[Rule30SidewaysInverse[d1t1, d1t0, 1], vars];
  check1 = (d1t0 === 0) && (d1t1 === PolynomialMod[1 + c2, 2]) && FreeQ[d1t1, r1];
  check2 = (d2t0 === c2) && FreeQ[d2t0, r0] && FreeQ[d2t0, r1];

  (* 3: Assume q0 = 1, q1 = 1, q2 = 1, q3 = c3 *)
  d1t1 = ReduceGF2[Rule30SidewaysInverse[1, 1, r1], vars];
  d1t2 = ReduceGF2[Rule30SidewaysInverse[c3, 1, r2], vars];
  d2t0 = ReduceGF2[Rule30SidewaysInverse[d1t1, d1t0, 1], vars];
  d2t1 = ReduceGF2[Rule30SidewaysInverse[d1t2, d1t1, 1], vars];
  d3t0 = ReduceGF2[Rule30SidewaysInverse[d2t1, d2t0, d1t0], vars];
  check3 = (d3t0 === PolynomialMod[1 + c3, 2]) && FreeQ[d3t0, r0] && FreeQ[d3t0, r1] && FreeQ[d3t0, r2];

  (* 4: Assume q0 = 1, q1 = 1, q2 = 1, q3 = 1, q4 = c4 *)
  d1t2 = ReduceGF2[Rule30SidewaysInverse[1, 1, r2], vars];
  d1t3 = ReduceGF2[Rule30SidewaysInverse[c4, 1, r3], vars];
  d2t1 = ReduceGF2[Rule30SidewaysInverse[d1t2, d1t1, 1], vars];
  d2t2 = ReduceGF2[Rule30SidewaysInverse[d1t3, d1t2, 1], vars];
  d3t0 = ReduceGF2[Rule30SidewaysInverse[d2t1, d2t0, d1t0], vars];
  d3t1 = ReduceGF2[Rule30SidewaysInverse[d2t2, d2t1, d1t1], vars];
  d4t0 = ReduceGF2[Rule30SidewaysInverse[d3t1, d3t0, d2t0], vars];
  check4 = (d3t0 === 0) && (d4t0 === c4) && FreeQ[d4t0, r0] && FreeQ[d4t0, r1] && FreeQ[d4t0, r2] && FreeQ[d4t0, r3];

  check1 && check2 && check3 && check4
];

VerifyLeftDiagonalPeriods[steps_Integer : 128] := Module[{evol, diag0, diag1, diag2},
  evol = CellularAutomaton[30, {{1}, 0}, steps];
  diag0 = Table[evol[[t + 1, (steps + 1) - t]], {t, 0, steps}];
  diag1 = Table[evol[[t + 1, (steps + 1) - t + 1]], {t, 1, steps}];
  diag2 = Table[evol[[t + 1, (steps + 1) - t + 2]], {t, 2, steps}];
  AllTrue[diag0, # == 1 &] &&
  AllTrue[diag1, # == 1 &] &&
  ( Take[diag2, -16] === Take[RotateLeft[diag2, 2], -16] )
];

SymbolicSidewaysPreimageEquations[depth_Integer : 7] := Module[
  {maxK, evol, centerIdx, centerCol, rightColActual, vars, boolIdrels, cols, eqs, gb, linearSolved},
  maxK = Floor[depth / 2];
  evol = CellularAutomaton[30, {{1}, 0}, depth];
  centerIdx = depth + 1;
  centerCol = Table[evol[[t + 1, centerIdx]], {t, 0, depth}];
  rightColActual = Table[evol[[t + 1, centerIdx + 1]], {t, 0, depth - 1}];
  vars = Table[Symbol["r" <> ToString[t]], {t, 0, depth - 1}];
  boolIdrels = Table[v^2 + v, {v, vars}];

  cols = <||>;
  cols[1] = vars;
  cols[0] = centerCol;

  Do[
    cols[-k] = Table[
      ReduceGF2[
        Rule30SidewaysInverse[cols[-k + 1][[t + 2]], cols[-k + 1][[t + 1]], cols[-k + 2][[t + 1]]],
        vars
      ],
      {t, 0, depth - k}
    ],
    {k, 1, maxK}
  ];

  eqs = Flatten[
    Table[
      Join[
        Table[cols[-k][[t + 1]] - 0, {t, 0, k - 1}],
        {cols[-k][[k + 1]] - 1},
        If[k + 1 <= depth - k, {cols[-k][[k + 2]] - 1}, {}]
      ],
      {k, 1, maxK}
    ]
  ];

  gb = GroebnerBasis[Join[eqs, boolIdrels], vars, Modulus -> 2];
  linearSolved = Select[gb, FreeQ[#, Power] &];
  <|
    "depth" -> depth,
    "max_left_col_k" -> maxK,
    "actual_right_col" -> rightColActual,
    "col_minus1_polys" -> (ToString[#, InputForm] & /@ cols[-1]),
    "col_minus2_polys" -> (ToString[#, InputForm] & /@ cols[-2]),
    "col_minus3_polys" -> (ToString[#, InputForm] & /@ cols[-3]),
    "groebner_basis_consistent" -> (gb =!= {1}),
    "groebner_solved_polynomials" -> (ToString[#, InputForm] & /@ linearSolved)
  |>
];

(* Core helper: Given any hypothetical center sequence `periodicCenter` of length `depthWindow + 1`,
   propagates leftward k = 1, 2, ..., maxK along the characteristic diagonal into the left
   light-cone boundary and finds the exact minimal refutation depth k* and Minimal Unsatisfiable Core *)
 RefuteCenterSequenceByLeftCone[periodicCenter_List, periodP_Integer, transientT_Integer, maxK_Integer] := Module[
  {depthWindow, vars, boolIdrels, cols, labeledEqs, kStar, tStar, mucChain,
   k, t, poly, cutoffIdx, candidateSet, withoutItem},
  depthWindow = Length[periodicCenter] - 1;
  vars = Table[Symbol["r" <> ToString[t]], {t, 0, depthWindow - 1}];
  boolIdrels = Table[v^2 + v, {v, vars}];

  cols = <||>;
  cols[1] = vars;
  cols[0] = periodicCenter;

  labeledEqs = {};
  kStar = -1;
  tStar = -1;
  mucChain = {};

  For[k = 1, k <= Min[maxK, Floor[depthWindow / 2]], k++,
    cols[-k] = Table[
      ReduceGF2[
        Rule30SidewaysInverse[cols[-k + 1][[t + 2]], cols[-k + 1][[t + 1]], cols[-k + 2][[t + 1]]],
        vars
      ],
      {t, 0, depthWindow - k}
    ];

    (* 1. Vacuum boundary equations (0 <= t < k => a_{t, -k} == 0) *)
    For[t = 0, t <= k - 1, t++,
      poly = cols[-k][[t + 1]];
      AppendTo[labeledEqs, <|
        "k_depth" -> k,
        "t_step" -> t + k, (* center-column characteristic origin t_center = t + k *)
        "coord" -> ("(t=" <> ToString[t] <> ", i=-" <> ToString[k] <> ")"),
        "type" -> "VacuumZeroBoundary",
        "poly_lhs" -> ToString[poly, InputForm],
        "expected_rhs" -> 0,
        "residual_expr" -> ReduceGF2[poly, vars]
      |>]
    ];

    (* 2. Left Wavefront equation (t == k => a_{k, -k} == 1) *)
    poly = cols[-k][[k + 1]];
    AppendTo[labeledEqs, <|
      "k_depth" -> k,
      "t_step" -> 2 * k, (* center-column characteristic origin t_center = 2k *)
      "coord" -> ("(t=" <> ToString[k] <> ", i=-" <> ToString[k] <> ")"),
      "type" -> "LeftWavefrontOne",
      "poly_lhs" -> ToString[poly, InputForm],
      "expected_rhs" -> 1,
      "residual_expr" -> ReduceGF2[poly + 1, vars]
    |>];

    (* 3. First Interior Diagonal equation (t == k + 1 => a_{k+1, -k} == 1) *)
    If[k + 1 <= depthWindow - k,
      poly = cols[-k][[k + 2]];
      AppendTo[labeledEqs, <|
        "k_depth" -> k,
        "t_step" -> 2 * k + 1, (* center-column characteristic origin t_center = 2k + 1 *)
        "coord" -> ("(t=" <> ToString[k + 1] <> ", i=-" <> ToString[k] <> ")"),
        "type" -> "InteriorDiag1One",
        "poly_lhs" -> ToString[poly, InputForm],
        "expected_rhs" -> 1,
        "residual_expr" -> ReduceGF2[poly + 1, vars]
      |>]
    ];

    (* 4. 1-Mask Periodic Lock equations at depth k:
       Whenever both cols[-k][[t+1]] and cols[-k][[t+P+1]] are shielded constants (free of r_j),
       periodicity of the 1-mask shadow cone requires cols[-k][[t+1]] == cols[-k][[t+P+1]] *)
    For[t = transientT, t <= depthWindow - k - periodP, t++,
      If[NumberQ[cols[-k][[t + 1]]] && NumberQ[cols[-k][[t + periodP + 1]]],
        AppendTo[labeledEqs, <|
          "k_depth" -> k,
          "t_step" -> t + periodP + k,
          "coord" -> ("(t=" <> ToString[t] <> " vs " <> ToString[t + periodP] <> ", i=-" <> ToString[k] <> ")"),
          "type" -> "OneMaskPeriodicLock",
          "poly_lhs" -> ToString[Mod[cols[-k][[t + 1]] + cols[-k][[t + periodP + 1]], 2], InputForm],
          "expected_rhs" -> 0,
          "residual_expr" -> Mod[cols[-k][[t + 1]] + cols[-k][[t + periodP + 1]], 2]
        |>]
      ]
    ];

    (* Test if GroebnerBasis at current left-depth k has reached {1} *)
    If[GroebnerBasis[Join[(#["residual_expr"] & /@ labeledEqs), boolIdrels], vars, Modulus -> 2] === {1},
      kStar = k;
      cutoffIdx = 1;
      While[cutoffIdx <= Length[labeledEqs],
        If[GroebnerBasis[Join[(#["residual_expr"] & /@ Take[labeledEqs, cutoffIdx]), boolIdrels], vars, Modulus -> 2] === {1},
          Break[]
        ];
        cutoffIdx++
      ];
      candidateSet = Take[labeledEqs, cutoffIdx];
      tStar = Max[#["t_step"] & /@ candidateSet];
      mucChain = candidateSet;
      Do[
        If[Length[mucChain] > 1,
          withoutItem = DeleteCases[mucChain, item, {1}, 1];
          If[GroebnerBasis[Join[(#["residual_expr"] & /@ withoutItem), boolIdrels], vars, Modulus -> 2] === {1},
            mucChain = withoutItem
          ]
        ],
        {item, Reverse[candidateSet]}
      ];
      Break[]
    ]
  ];

  <|
    "transient_T" -> transientT,
    "period_P" -> periodP,
    "minimal_left_depth_k_star" -> kStar,
    "minimal_time_horizon_t_star" -> tStar,
    "unsat_contradiction_proved" -> (kStar > 0),
    "contradiction_mechanism" -> If[kStar <= 0,
      "UnrefutedWithinWindow",
      If[Length[mucChain] == 1,
        "Direct1MaskCollision (k*=" <> ToString[kStar] <> ")",
        "MultiEquationSyzygy (k*=" <> ToString[kStar] <> ", " <> ToString[Length[mucChain]] <> " eqs)"
      ]
    ],
    "minimal_unsat_core" -> Map[
      <|
        "coord" -> #["coord"],
        "boundary_type" -> #["type"],
        "equation" -> (#["poly_lhs"] <> " == " <> ToString[#["expected_rhs"]] <> " (mod 2)")
      |> &,
      mucChain
    ]
  |>
];

(* Incrementally steps k = 1, 2, ..., dynamicMaxK to find the exact minimal left-depth k*(P)
   and minimal time horizon t*(P) required to refute period P starting at transient T *)
ComputeMinimalRefutationDepth[periodP_Integer, transientT_Integer : 0, maxKOverride_Integer : 0] := Module[
  {dynamicMaxK, depthWindow, evol, centerIdx, truePrefix, periodicCenter},
  dynamicMaxK = If[maxKOverride > 0, maxKOverride, Ceiling[(transientT + periodP) / 2] + 3];
  depthWindow = 2 * dynamicMaxK + 2;
  evol = CellularAutomaton[30, {{1}, 0}, depthWindow];
  centerIdx = depthWindow + 1;
  truePrefix = Table[evol[[t + 1, centerIdx]], {t, 0, depthWindow}];

  periodicCenter = Table[
    If[t < transientT + periodP,
      truePrefix[[t + 1]],
      truePrefix[[transientT + Mod[t - transientT, periodP] + 1]]
    ],
    {t, 0, depthWindow}
  ];

  RefuteCenterSequenceByLeftCone[periodicCenter, periodP, transientT, dynamicMaxK]
];

SweepMinimalDepthScalingLaw[maxP_Integer : 16, transientT_Integer : 0] := Table[
  ComputeMinimalRefutationDepth[p, transientT, 0],
  {p, 1, maxP}
];

(* Measures k*(T, P, w) for an arbitrary periodic word w in {0,1}^P starting after transient T *)
MeasureWordCharacteristicCollision[transientT_Integer, periodP_Integer, word_List] := Module[
  {dynamicMaxK, depthWindow, evol, centerIdx, truePrefix, periodicCenter, res},
  dynamicMaxK = Ceiling[(transientT + periodP) / 2] + 3;
  depthWindow = 2 * dynamicMaxK + 2;
  evol = CellularAutomaton[30, {{1}, 0}, depthWindow];
  centerIdx = depthWindow + 1;
  truePrefix = Table[evol[[t + 1, centerIdx]], {t, 0, depthWindow}];

  periodicCenter = Table[
    If[t < transientT,
      truePrefix[[t + 1]],
      word[[Mod[t - transientT, periodP] + 1]]
    ],
    {t, 0, depthWindow}
  ];

  res = RefuteCenterSequenceByLeftCone[periodicCenter, periodP, transientT, dynamicMaxK];
  Append[res, "candidate_word" -> StringJoin[ToString /@ word]]
];

SweepAllPeriodicWords[periodP_Integer, transientT_Integer] := Map[
  MeasureWordCharacteristicCollision[transientT, periodP, #] &,
  Tuples[{0, 1}, periodP]
];

End[];
EndPackage[];
