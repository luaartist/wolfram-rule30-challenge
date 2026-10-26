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
VerifyOnesRunToZerosRunGF2::usage = "Symbolically proves over GF(2)[r_0..r_b]/<r_i^2-r_i> that 1^b 0 at column x maps to 0^(b-1) 1 at column x-1 with zero dependence on right-neighbor variables.";
VerifyAlternatingCenterCascadeGF2::usage = "Symbolically proves over GF(2)[r_0..r_5]/<r_i^2-r_i> the 4-column alternating center cascade (x = 0 -> -4), Excluded-Middle Shielding, and Universal (0,0) Dichotomy between x=-2 and x=-3.";
VerifyB2SeamCascadeGF2::usage = "Symbolically proves over GF(2)[r_0..r_5]/<r_i^2-r_i> that a b=2 (110110) center sequence produces col_{-2} = {0, r2, 1+r2, 0} and unconditionally forces a (0,0) white block on x=-2.";
VerifySection9QuadraticCancellationAndGoldenMeanGF2::usage = "Symbolically proves Section 9 (Theorems 35-38): Col -5/-6 Quadratic Syzygy Cancellation over GF(2), Right-Half Golden-Mean Shield a_k*a_{k+1}=0, Unconditional Odd-Step Zero Wall C(2k+1,-4)=0, and Degree-1 Linearization of all columns x = -1 .. -6.";
VerifyGeneralBSeamDichotomyGF2::usage = "Symbolically proves Section 9 (Theorem 39): General-b (b >= 2) Seam Pinned Zero C(s,-2)=0 and Adjacent-Column (0,0) XOR Dichotomy between x=-1 and x=-2.";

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

(* Theorem 28 Symbolic GF(2) Proof: 1^b 0 at column x -> 0^(b-1) 1 at column x-1, 100% FreeQ of {r_0..r_{b-1}} *)
VerifyOnesRunToZerosRunGF2[maxB_Integer : 12] := Module[
  {allPassed = True, b, rVars, col0, colM1, expected},
  For[b = 1, b <= maxB, b++,
    rVars = Table[Symbol["r" <> ToString[i]], {i, 0, b - 1}];
    col0 = Append[ConstantArray[1, b], 0];
    colM1 = Table[
      ReduceGF2[Rule30SidewaysInverse[col0[[i + 2]], col0[[i + 1]], rVars[[i + 1]]], rVars],
      {i, 0, b - 1}
    ];
    expected = Append[ConstantArray[0, b - 1], 1];
    If[!(colM1 === expected && AllTrue[rVars, FreeQ[colM1, #] &]),
      allPassed = False
    ]
  ];
  <|
    "theorem" -> "Theorem 28: 1^b 0 -> 0^(b-1) 1 Leftward Duality over GF(2)[r_0..r_{b-1}]/<r_i^2-r_i>",
    "max_b_symbolic" -> maxB,
    "free_of_all_right_vars" -> allPassed,
    "status" -> If[allPassed, "VERIFIED_GF2_SYMBOLIC", "FAILED"]
  |>
];

(* Theorems 29-32 Symbolic GF(2) Proof: Alternating Period-2 Center Cascade (x = 0 -> -4) & Excluded-Middle Shielding *)
VerifyAlternatingCenterCascadeGF2[] := Module[
  {r0, r1, r2, r3, r4, r5, vars, col0, colP1, colM1, colM2, colM3, colM4,
   expectedM1, expectedM2, expectedM3, expectedM4, xorDichotomyM2M3, gbUnsatBothNonZero},
  vars = {r0, r1, r2, r3, r4, r5};
  col0 = {1, 0, 1, 0, 1, 0, 1};
  colP1 = {r0, r1, r2, r3, r4, r5};

  colM1 = Table[
    ReduceGF2[Rule30SidewaysInverse[col0[[t + 2]], col0[[t + 1]], colP1[[t + 1]]], vars],
    {t, 0, 5}
  ];
  colM2 = Table[
    ReduceGF2[Rule30SidewaysInverse[colM1[[t + 2]], colM1[[t + 1]], col0[[t + 1]]], vars],
    {t, 0, 4}
  ];
  colM3 = Table[
    ReduceGF2[Rule30SidewaysInverse[colM2[[t + 2]], colM2[[t + 1]], colM1[[t + 1]]], vars],
    {t, 0, 3}
  ];
  colM4 = Table[
    ReduceGF2[Rule30SidewaysInverse[colM3[[t + 2]], colM3[[t + 1]], colM2[[t + 1]]], vars],
    {t, 0, 2}
  ];

  expectedM1 = {1, PolynomialMod[1 + r1, 2], 1, PolynomialMod[1 + r3, 2], 1, PolynomialMod[1 + r5, 2]};
  expectedM2 = {r1, r1, r3, r3, r5};
  expectedM3 = {PolynomialMod[1 + r1, 2], PolynomialMod[1 + r3, 2], PolynomialMod[1 + r3, 2], PolynomialMod[1 + r5, 2]};
  expectedM4 = {r3, PolynomialMod[r1 * r3, 2], r5};

  (* Theorem 32: Symbolic XOR indicator over GF(2) that EITHER (colM2[[3]], colM2[[4]]) == (0,0) OR (colM3[[2]], colM3[[3]]) == (0,0) *)
  xorDichotomyM2M3 = ReduceGF2[
    (1 + colM2[[3]]) * (1 + colM2[[4]]) + (1 + colM3[[2]]) * (1 + colM3[[3]]),
    vars
  ];

  (* GroebnerBasis proof that both cannot avoid (0,0) simultaneously: ideal generated by {colM2[[3]]=1, colM3[[2]]=1} is {1} *)
  gbUnsatBothNonZero = GroebnerBasis[
    Join[{colM2[[3]] + 1, colM3[[2]] + 1}, Table[v^2 + v, {v, vars}]],
    vars,
    Modulus -> 2
  ];

  <|
    "col_minus1_GF2" -> (ToString[#, InputForm] & /@ colM1),
    "col_minus2_GF2" -> (ToString[#, InputForm] & /@ colM2),
    "col_minus3_GF2" -> (ToString[#, InputForm] & /@ colM3),
    "col_minus4_GF2" -> (ToString[#, InputForm] & /@ colM4),
    "even_right_vars_erased" -> (FreeQ[{colM1, colM2, colM3, colM4}, r0] && FreeQ[{colM1, colM2, colM3, colM4}, r2] && FreeQ[{colM1, colM2, colM3, colM4}, r4]),
    "theorem29_col_m2_stutter_verified" -> (colM2 === expectedM2),
    "theorem30_col_m3_excluded_middle_verified" -> (colM3 === expectedM3),
    "theorem31_col_m4_shift_and_and_verified" -> (colM4 === expectedM4),
    "theorem32_xor_00_dichotomy_reduces_to_1" -> (xorDichotomyM2M3 === 1),
    "groebner_basis_unsat_core_m2_m3" -> (gbUnsatBothNonZero === {1}),
    "status" -> If[
      (colM1 === expectedM1) && (colM2 === expectedM2) && (colM3 === expectedM3) &&
      (colM4 === expectedM4) && (xorDichotomyM2M3 === 1) && (gbUnsatBothNonZero === {1}),
      "VERIFIED_GF2_SYMBOLIC",
      "FAILED"
    ]
  |>
];

(* Theorems 33 & 34 Symbolic GF(2) Proof: Case II b=2 (110110) Seam & Column x = -2 Unconditional (0,0) Law *)
VerifyB2SeamCascadeGF2[] := Module[
  {r0, r1, r2, r3, r4, vars, col0, colP1, colM1, colM2, expectedM1, expectedM2, xorDoubleZeroM2},
  vars = {r0, r1, r2, r3, r4};
  col0 = {1, 1, 0, 1, 1, 0};
  colP1 = {r0, r1, r2, r3, r4};

  colM1 = Table[
    ReduceGF2[Rule30SidewaysInverse[col0[[t + 2]], col0[[t + 1]], colP1[[t + 1]]], vars],
    {t, 0, 4}
  ];
  colM2 = Table[
    ReduceGF2[Rule30SidewaysInverse[colM1[[t + 2]], colM1[[t + 1]], col0[[t + 1]]], vars],
    {t, 0, 3}
  ];

  expectedM1 = {0, 1, PolynomialMod[1 + r2, 2], 0, 1};
  expectedM2 = {0, r2, PolynomialMod[1 + r2, 2], 0};

  (* Theorem 34: Symbolic XOR indicator that EITHER (colM2[[1]], colM2[[2]]) == (0,0) OR (colM2[[3]], colM2[[4]]) == (0,0) *)
  xorDoubleZeroM2 = ReduceGF2[
    (1 + colM2[[1]]) * (1 + colM2[[2]]) + (1 + colM2[[3]]) * (1 + colM2[[4]]),
    vars
  ];

  <|
    "col_minus1_GF2" -> (ToString[#, InputForm] & /@ colM1),
    "col_minus2_GF2" -> (ToString[#, InputForm] & /@ colM2),
    "free_of_r0_r1_r3_r4" -> (FreeQ[{colM1, colM2}, r0] && FreeQ[{colM1, colM2}, r1] && FreeQ[{colM1, colM2}, r3] && FreeQ[{colM1, colM2}, r4]),
    "theorem33_col_m1_seam_verified" -> (colM1 === expectedM1),
    "theorem34_col_m2_pattern_verified" -> (colM2 === expectedM2),
    "theorem34_xor_00_on_col_m2_reduces_to_1" -> (xorDoubleZeroM2 === 1),
    "status" -> If[
      (colM1 === expectedM1) && (colM2 === expectedM2) && (xorDoubleZeroM2 === 1),
      "VERIFIED_GF2_SYMBOLIC",
      "FAILED"
    ]
  |>
];

(* Section 9 (Theorems 35-38) Symbolic GF(2) Proof:
   1. Col -5 & -6 Quadratic Syzygy Cancellation (pure left-half x <= 0)
   2. Right-Half Golden-Mean Shield a_k * a_{k+1} == 0 from 2 steps on x = +1
   3. Unconditional Odd-Step Zero Wall C(2k+1, -4) == 0 and Degree-1 Linearization across x = -1 .. -6 *)
VerifySection9QuadraticCancellationAndGoldenMeanGF2[] := Module[
  {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, p2t0, p2t1, p2t2, p2t3, vars,
   col0, colP1, cols, k, expectedUnconstrainedM5, expectedUnconstrainedM6,
   rightStep0, rightStep1, rightStep2, rightStep3, gbGoldenRight,
   goldenRels, gbGoldenIdeal, reduceGolden, colsGolden, maxDegCols1to6},
  vars = {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, p2t0, p2t1, p2t2, p2t3};
  col0 = {1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1};
  colP1 = {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9};

  cols = <||>;
  cols[0] = col0;
  cols[1] = colP1;
  For[k = 1, k <= 6, k++,
    cols[-k] = Table[
      ReduceGF2[Rule30SidewaysInverse[cols[-k + 1][[t + 2]], cols[-k + 1][[t + 1]], cols[-k + 2][[t + 1]]], vars],
      {t, 0, 10 - k}
    ]
  ];

  (* Theorem 36: Unconstrained GF(2) polynomials on x = -5 and x = -6 (before Golden-Mean reduction) *)
  expectedUnconstrainedM5 = {
    PolynomialMod[1 + r3, 2],
    PolynomialMod[1 + r3 + r1 * r3 + r5, 2],
    PolynomialMod[1 + r5, 2],
    PolynomialMod[1 + r5 + r3 * r5 + r7, 2],
    PolynomialMod[1 + r7, 2],
    PolynomialMod[1 + r7 + r5 * r7 + r9, 2]
  };
  expectedUnconstrainedM6 = {
    PolynomialMod[r1 + r3 + r5, 2],
    PolynomialMod[r1 * r3 + r5, 2],
    PolynomialMod[r3 + r5 + r7, 2],
    PolynomialMod[r3 * r5 + r7, 2],
    PolynomialMod[r5 + r7 + r9, 2]
  };

  (* Theorem 37: 2 forward Rule 30 steps on x = +1 force r1 * r3 == 0 via GroebnerBasis *)
  rightStep0 = ReduceGF2[r1 + Rule30ANF[1, r0, p2t0], vars];
  rightStep1 = ReduceGF2[r2 + Rule30ANF[0, r1, p2t1], vars];
  rightStep2 = ReduceGF2[r3 + Rule30ANF[1, r2, p2t2], vars];
  rightStep3 = ReduceGF2[r4 + Rule30ANF[0, r3, p2t3], vars];
  gbGoldenRight = GroebnerBasis[
    Join[{rightStep0, rightStep1, rightStep2, rightStep3, r1 + 1, r3 + 1}, Table[v^2 + v, {v, vars}]],
    vars,
    Modulus -> 2
  ];

  (* Theorem 38: Coupled Golden-Mean reduction across x = -1 .. -6 *)
  goldenRels = Join[
    Table[v^2 + v, {v, vars}],
    {r1 * r3, r3 * r5, r5 * r7, r7 * r9}
  ];
  gbGoldenIdeal = GroebnerBasis[goldenRels, vars, Modulus -> 2];
  reduceGolden[poly_] := If[NumberQ[poly], Mod[poly, 2],
    PolynomialMod[Last[PolynomialReduce[Expand[poly], gbGoldenIdeal, vars, Modulus -> 2]], 2]
  ];
  colsGolden = AssociationMap[Map[reduceGolden, cols[#]] &, Range[-6, -1]];
  maxDegCols1to6 = Max[Table[
    Max[Table[If[NumberQ[p], 0, Exponent[p, vars] /. List -> Max], {p, colsGolden[-k]}]],
    {k, 1, 6}
  ]];

  <|
    "theorem36_col_m5_unconstrained_verified" -> (cols[-5] === expectedUnconstrainedM5),
    "theorem36_col_m6_unconstrained_verified" -> (cols[-6] === expectedUnconstrainedM6),
    "theorem37_right_half_golden_mean_unsat_r1_r3" -> (gbGoldenRight === {1}),
    "theorem38_col_m4_golden_odd_zero_wall" -> (colsGolden[-4] === {r3, 0, r5, 0, r7, 0, r9}),
    "theorem38_col_m5_golden_linear" -> (colsGolden[-5] === {
      PolynomialMod[1 + r3, 2], PolynomialMod[1 + r3 + r5, 2],
      PolynomialMod[1 + r5, 2], PolynomialMod[1 + r5 + r7, 2],
      PolynomialMod[1 + r7, 2], PolynomialMod[1 + r7 + r9, 2]
    }),
    "theorem38_col_m6_golden_linear" -> (colsGolden[-6] === {
      PolynomialMod[r1 + r3 + r5, 2], r5,
      PolynomialMod[r3 + r5 + r7, 2], r7,
      PolynomialMod[r5 + r7 + r9, 2]
    }),
    "max_degree_cols_minus1_to_minus6_under_golden_mean" -> maxDegCols1to6,
    "status" -> If[
      (cols[-5] === expectedUnconstrainedM5) &&
      (cols[-6] === expectedUnconstrainedM6) &&
      (gbGoldenRight === {1}) &&
      (colsGolden[-4] === {r3, 0, r5, 0, r7, 0, r9}) &&
      (maxDegCols1to6 <= 1),
      "VERIFIED_GF2_SYMBOLIC",
      "FAILED"
    ]
  |>
];

(* Section 9 (Theorem 39) Symbolic GF(2) Proof:
   General-b (b >= 2) Seam Pinned Zero C(s,-2) == 0 and Adjacent-Column (0,0) XOR Dichotomy *)
VerifyGeneralBSeamDichotomyGF2[] := Module[
  {r0, r1, r2, r3, r4, vars, col0, colP1, colM1, colM2, expectedM1, expectedM2, xorAdjacent00},
  vars = {r0, r1, r2, r3, r4};
  (* Local seam window: C(s..s+4, 0) = {1, 1, 0, 1, 1} for any b >= 2 *)
  col0 = {1, 1, 0, 1, 1};
  colP1 = {r0, r1, r2, r3};

  colM1 = Table[
    ReduceGF2[Rule30SidewaysInverse[col0[[t + 2]], col0[[t + 1]], colP1[[t + 1]]], vars],
    {t, 0, 3}
  ];
  colM2 = Table[
    ReduceGF2[Rule30SidewaysInverse[colM1[[t + 2]], colM1[[t + 1]], col0[[t + 1]]], vars],
    {t, 0, 2}
  ];

  expectedM1 = {0, 1, PolynomialMod[1 + r2, 2], 0};
  expectedM2 = {0, r2, PolynomialMod[1 + r2, 2]};

  (* Theorem 39: Symbolic XOR indicator that EITHER (colM1[[3]], colM1[[4]]) == (0,0) OR (colM2[[1]], colM2[[2]]) == (0,0) *)
  xorAdjacent00 = ReduceGF2[
    (1 + colM1[[3]]) * (1 + colM1[[4]]) + (1 + colM2[[1]]) * (1 + colM2[[2]]),
    vars
  ];

  <|
    "col_minus1_seam_GF2" -> (ToString[#, InputForm] & /@ colM1),
    "col_minus2_seam_GF2" -> (ToString[#, InputForm] & /@ colM2),
    "theorem39_pinned_zero_col_m2_verified" -> (colM2[[1]] === 0),
    "theorem39_adjacent_00_xor_dichotomy_reduces_to_1" -> (xorAdjacent00 === 1),
    "status" -> If[
      (colM1 === expectedM1) && (colM2 === expectedM2) && (xorAdjacent00 === 1),
      "VERIFIED_GF2_SYMBOLIC",
      "FAILED"
    ]
  |>
];

End[];
EndPackage[];
