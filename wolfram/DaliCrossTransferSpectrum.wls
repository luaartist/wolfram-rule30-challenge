(* ::Package:: *)
(* ========================================================================== *)
(* Dalí Cross (8-Cell Hypercube Net) & 3-Vertex Triangle Closure Analyzer     *)
(* Computes:                                                                  *)
(*   (A) Open-boundary 256x256 relational transfer matrices T_W and T_B,      *)
(*       their eigenvalue spectra, F_2 ranks, state-space contraction         *)
(*       (256 -> ... -> attractor), and universal semigroup stabilization.    *)
(*   (B) Chiral Left-Handle coupling: how locking bit 0 at white phases of    *)
(*       the Right Handle deterministically locks the Left Handle column      *)
(*       a_{t,-1} = a_{t+1,0} xor (a_{t,0} or a_{t,1}) and forces a collision *)
(*       with the 3-vertex causal triangle boundary (a_{t,i} = 0 for |i| > t).*)
(* ========================================================================== *)

K = 8;
NStates = 2^K; (* 256 states of the 8-cell Dalí Cross register *)

(* 1. Exact Rule 30 Right-Handle Strip Step (matching Rule30StripCertificates.lean) *)
stripStepRight[a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  NStates
];

(* Build the 256 x 256 relational transfer matrices TW (a=0) and TB (a=1) *)
(* Entry (r+1, r'+1) is 1 iff r' is reachable from r via outer bit b_8 = z in {0,1} *)
TW = ConstantArray[0, {NStates, NStates}];
TB = ConstantArray[0, {NStates, NStates}];

Do[
  rW0 = stripStepRight[0, 0, r];
  rW1 = stripStepRight[0, 1, r];
  TW[[r + 1, rW0 + 1]] = 1;
  TW[[r + 1, rW1 + 1]] = 1;

  rB0 = stripStepRight[1, 0, r];
  rB1 = stripStepRight[1, 1, r];
  TB[[r + 1, rB0 + 1]] = 1;
  TB[[r + 1, rB1 + 1]] = 1;
  ,
  {r, 0, NStates - 1}
];

Print["=================================================================="];
Print["PART (A): 8-CELL DALI CROSS OPEN-BOUNDARY TRANSFER MATRIX & SPECTRUM"];
Print["=================================================================="];

(* Out-degree & In-degree distributions *)
outDegW = Total[TW, {2}];
inDegW  = Total[TW, {1}];
outDegB = Total[TB, {2}];
inDegB  = Total[TB, {1}];

Print["1. Matrix Dimensions: ", Dimensions[TW], " (2^8 = 256 states)"];
Print["   Row sums (out-degree over free bit b_8 in {0,1}): min=", Min[outDegW], ", max=", Max[outDegW]];
Print["   Column sums (in-degree) for T_W: ", Tally[inDegW] // Sort];
Print["   Column sums (in-degree) for T_B: ", Tally[inDegB] // Sort];

(* Real/Complex Eigenvalue Spectrum & F_2 Rank *)
eigsW = Eigenvalues[N[TW]];
eigsB = Eigenvalues[N[TB]];
nonZeroEigsW = Select[eigsW, Abs[#] > 10^-9 &];
nonZeroEigsB = Select[eigsB, Abs[#] > 10^-9 &];

rankRealW = MatrixRank[TW];
rankRealB = MatrixRank[TB];
rankF2W   = MatrixRank[TW, Modulus -> 2];
rankF2B   = MatrixRank[TB, Modulus -> 2];

Print["\n2. Spectral & Algebraic Properties of T_W and T_B:"];
Print["   Rank over R:   rank(T_W) = ", rankRealW, " / 256,  rank(T_B) = ", rankRealB, " / 256"];
Print["   Rank over F_2: rank_F2(T_W) = ", rankF2W, " / 256,  rank_F2(T_B) = ", rankF2B, " / 256"];
Print["   Nonzero Eigenvalues of T_W (count = ", Length[nonZeroEigsW], "): ",
      Round[SortBy[nonZeroEigsW, -Abs[#] &], 0.0001]];
Print["   Leading Eigenvalue (Spectral Radius) of T_W: ", Max[Abs[eigsW]], " (Markov normalized: ", Max[Abs[eigsW]]/2, ")"];
Print["   Nonzero Eigenvalues of T_B (count = ", Length[nonZeroEigsB], "): ",
      Round[SortBy[nonZeroEigsB, -Abs[#] &], 0.0001]];
Print["   Leading Eigenvalue (Spectral Radius) of T_B: ", Max[Abs[eigsB]], " (Markov normalized: ", Max[Abs[eigsB]]/2, ")"];

(* 3. State-Space Contraction Sequence (Boolean / Relational Semigroup) *)
boolStep[vec_List, mat_List] := UnitStep[vec . mat - 1];
boolMatMul[A_List, B_List] := UnitStep[A . B - 1];

allVec = ConstantArray[1, NStates];
wContraction = NestList[boolStep[#, TW] &, allVec, 28];
bThenWContraction = NestList[boolStep[#, TW] &, boolStep[allVec, TB], 28];

Print["\n3. Semigroup State-Space Contraction (Reachable States out of 256):"];
Print["   Pure White Orbit |W^q(All_256)| for q = 0..26:"];
Print["   ", Total /@ wContraction[[1 ;; 27]]];
Print["   Black-then-White Orbit |W^q(B(All_256))| for q = 0..26:"];
Print["   ", Total /@ bThenWContraction[[1 ;; 27]]];

(* Check Boolean matrix powers TW^q for universal semigroup identity TW^26 == TW^22 *)
TWPowers = NestList[boolMatMul[#, TW] &, IdentityMatrix[NStates], 28];
universalStab = SelectFirst[
  Flatten[Table[{a, p}, {a, 1, 25}, {p, 1, 28 - a}], 1],
  TWPowers[[#[[1]] + #[[2]] + 1]] == TWPowers[[#[[1]] + 1]] &
];
Print["   Universal Boolean Matrix Stabilization on 256x256: T_W^",
      universalStab[[1]] + universalStab[[2]], " == T_W^", universalStab[[1]],
      " (tail a = ", universalStab[[1]], ", period p = ", universalStab[[2]], ")"];

(* Also check Left-Shift / Backward-Compatible formulation (where bit 7 is free next-step bit) *)
(* In the backward-compatible strip formulation used in the Perplexity note:
   n is compatible with (b, s) iff for j=0..6, bit j of n == rule30(if j=0 then b else s_{j-1}, s_j, s_{j+1}) *)
TWCompat = ConstantArray[0, {NStates, NStates}];
TBCompat = ConstantArray[0, {NStates, NStates}];
Do[
  prefixW = Sum[
    BitShiftLeft[BitXor[If[j == 0, 0, BitGet[s, j - 1]], BitOr[BitGet[s, j], BitGet[s, j + 1]]], j],
    {j, 0, K - 2}
  ];
  TWCompat[[s + 1, prefixW + 1]] = 1;
  TWCompat[[s + 1, prefixW + 128 + 1]] = 1;

  prefixB = Sum[
    BitShiftLeft[BitXor[If[j == 0, 1, BitGet[s, j - 1]], BitOr[BitGet[s, j], BitGet[s, j + 1]]], j],
    {j, 0, K - 2}
  ];
  TBCompat[[s + 1, prefixB + 1]] = 1;
  TBCompat[[s + 1, prefixB + 128 + 1]] = 1;
  ,
  {s, 0, NStates - 1}
];
wCompatContraction = NestList[boolStep[#, TWCompat] &, allVec, 15];
Print["   [Comparison] 7-cell-lookahead strip contraction |W_compat^q(All_256)| (q=0..15):"];
Print["   ", Total /@ wCompatContraction];

Print["\n=================================================================="];
Print["PART (B): 3-VERTEX TRIANGLE CLOSURE & CHIRAL LEFT-HANDLE FLIP"];
Print["=================================================================="];

(* Explain & compute the exact coupling between:
   1. Right Handle (columns +1..+8): forward dissipative strip evolves under w^infinity,
      contracting 256 states -> S_0 and locking column +1 (bit 0) at all white phases of column 0.
   2. Hinge (columns 0 and +1): once column +1 is constant on white phases of column 0,
      the OR-mask m_t = a_{t,0} || a_{t,1} is 100% deterministic and periodic with period P = |w|!
   3. Chiral-Flipped Left Handle (columns -1..-k):
      a_{t, -1} = a_{t+1, 0} xor (a_{t, 0} || a_{t, 1}) = a_{t+1, 0} xor m_t.
      Because m_t and a_{t+1, 0} are both locked with period P, Column -1 is 100% locked with period P!
      Then leftward permutivity:
      a_{t, i-1} = a_{t+1, i} xor (a_{t, i} || a_{t, i+1})
      propagates a unique deterministic periodic wave leftward (i = -1, -2, ..., -k) until it
      collides with the Left Light-Cone boundary of the 3-vertex triangle (a_{t, -k} = 0 for t < k, a_{k, -k} = 1)! *)

(* Let's write an explicit Triangle + Dalí Cross Chiral Refutation Engine for any word w *)
chiralDaliCrossAnalyze[w_List, maxWarmup_: 4, maxLeftDepth_: 30] := Module[
  {P = Length[w], wordMat, S0Vec, kWarm, curVec, whiteBit0Locked = True,
   orMaskPeriod, col0Seq, col1WhiteLockedSeq, orColSeq, leftCols, k, t,
   contradictionDepth = -1, contradictionTime = -1, contradictionReason = "None"},

  (* Step 1: Evolve Right Handle (8-cell Dalí Cross) over kWarm = 2..maxWarmup periods of w *)
  wordMat = Fold[boolMatMul[#1, If[#2 == 1, TB, TW]] &, IdentityMatrix[NStates], w];
  S0Vec = Nest[boolStep[#, wordMat] &, allVec, 2];
  For[kWarm = 2, kWarm <= maxWarmup, kWarm++,
    nextVec = boolStep[S0Vec, wordMat];
    If[Total[BitAnd[nextVec, 1 - S0Vec]] == 0,
      Break[];
    ];
    S0Vec = nextVec;
  ];

  (* Step 2: Check if Right Handle locks bit 0 (a_{t,1}) at every white phase (w[[phi]] == 0) *)
  curVec = S0Vec;
  orMaskPeriod = ConstantArray[-1, P];
  Do[
    If[w[[phi]] == 1,
      (* Black phase: a_{t,0} = 1, so m_t = a_{t,0} || a_{t,1} = 1 regardless of a_{t,1}! *)
      orMaskPeriod[[phi]] = 1,
      (* White phase: a_{t,0} = 0, so m_t = a_{t,1} = bit 0 of strip state r *)
      activeStates = Flatten[Position[curVec, 1]] - 1;
      bit0Vals = Union[BitGet[#, 0] & /@ activeStates];
      If[Length[bit0Vals] == 1,
        orMaskPeriod[[phi]] = First[bit0Vals],
        whiteBit0Locked = False;
      ]
    ];
    curVec = boolStep[curVec, If[w[[phi]] == 1, TB, TW]];
    ,
    {phi, 1, P}
  ];

  (* Step 3: If Right Handle locks the Hinge OR-mask m_t, propagate Left Handle chirally! *)
  (* Also test direct t=0 Triangle Closure (where Right Handle starts at Vacuum state r=0 at t=0) *)
  horizon = maxLeftDepth + 3 * P + 10;
  col0Seq = Table[w[[Mod[t, P] + 1]], {t, 0, horizon}];

  If[whiteBit0Locked,
    (* Construct the exact locked periodic column -1 from the Hinge equation:
       a_{t, -1} = a_{t+1, 0} xor m_t *)
    colMinus1 = Table[
      BitXor[col0Seq[[t + 2]], orMaskPeriod[[Mod[t, P] + 1]]],
      {t, 0, horizon - 1}
    ];

    (* Propagate leftward along the Chiral Left Handle:
       a_{t, -k} = a_{t+1, -(k-1)} xor (a_{t, -(k-1)} || a_{t, -(k-2)}) *)
    prevPrevCol = col0Seq;     (* column 0 *)
    prevCol     = colMinus1;   (* column -1 *)

    (* Check if column -1 or further left columns violate Left Light-Cone boundary (t=0 triangle vertex)
       OR violate Erica Jen's 2-adic period-halving invariant *)
    For[k = 1, k <= maxLeftDepth, k++,
      curCol = If[k == 1,
        colMinus1,
        Table[
          BitXor[prevCol[[t + 2]], BitOr[prevCol[[t + 1]], prevPrevCol[[t + 1]]]],
          {t, 0, Length[prevCol] - 2}
        ]
      ];
      (* Check Triangle Left-Cone Boundary: for 0 <= t < k, a_{t, -k} must be 0 (vacuum),
         and at t = k, a_{k, -k} must be 1 (left wavefront) *)
      For[t = 0, t <= k && t < Length[curCol], t++,
        expected = If[t < k, 0, 1];
        If[curCol[[t + 1]] != expected,
          contradictionDepth = k;
          contradictionTime  = t;
          contradictionReason = If[t < k, "Left Light-Cone Vacuum (a_{t,-k}=0)", "Left Wavefront Diagonal (a_{k,-k}=1)"];
          Break[];
        ];
      ];
      If[contradictionDepth != -1, Break[]];
      prevPrevCol = prevCol;
      prevCol     = curCol;
    ];
  ];

  <|
    "Word" -> StringJoin[ToString /@ w],
    "Period" -> P,
    "RightHandleAttractorSize" -> Total[S0Vec],
    "HingeOrMaskLocked" -> whiteBit0Locked,
    "LockedOrMaskPeriod" -> If[whiteBit0Locked, StringJoin[ToString /@ orMaskPeriod], "Unlocked"],
    "LeftHandleCollisionDepth_k" -> contradictionDepth,
    "LeftHandleCollisionTime_t" -> contradictionTime,
    "CollisionBoundary" -> contradictionReason
  |>
];

(* Test the Dalí Cross + Chiral Left-Handle Engine on key periodic words *)
testWords = {
  {0, 1, 1, 1, 1, 1, 1, 1},                 (* 0 1^7 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1},        (* 0^10 1 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1},     (* 0^11 1 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1},        (* 0^9 11 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1},  (* 0^9 1011 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1}, (* 0^9 10011 *)
  {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1}  (* 0^9 11011 *)
};

Print["\n4. Testing Full Dalí Cross Two-Handle + Triangle Closure on Representative Words:"];
results = chiralDaliCrossAnalyze /@ testWords;
Do[
  Print["   Word w = ", r["Word"], " (P=", r["Period"], "): ",
        "|S_0| = ", r["RightHandleAttractorSize"], "/256, ",
        "Hinge m_t Locked = ", r["HingeOrMaskLocked"], " (", r["LockedOrMaskPeriod"], "), ",
        "Left-Handle Collision at k* = ", r["LeftHandleCollisionDepth_k"],
        ", t* = ", r["LeftHandleCollisionTime_t"], " [", r["CollisionBoundary"], "]"],
  {r, results}
];

(* 5. Closed 3-Vertex Triangle Exact Evolution from Apex Vacuum State r=0 *)
(* When anchored at the Top Apex of the Triangle (t=0, where a_{0,0}=1 and a_{0,i}=0 for i != 0),
   the Right Handle starts in the EXACT singleton state r=0 (all 8 right cells = 0) at t=0! *)
Print["\n5. Closed 3-Vertex Triangle (Right Handle Anchored to Right Light-Cone Vacuum a_{t,i}=0 for i>t):"];
Print["   At t = 0..8, the outer bit b_8 = a_{t,9} is NOT free — it is Strictly 0 (Right Vacuum) for all t < 9!"];
rVacuum = 0; (* At t=0, (a_{0,1}..a_{0,8}) = (0,0,0,0,0,0,0,0) *)
trueCenter9 = CellularAutomaton[30, {{1}, 0}, 9][[All, 10]]; (* true center column c_0..c_9 *)
rTrajectory = FoldList[stripStepRight[#2, 0, #1] &, rVacuum, Most[trueCenter9]];
Print["   Exact Right-Handle 8-Cell State Trajectory r_t (t=0..9) under Vacuum Anchor b_8=0:"];
Do[
  Print["   t = ", t - 1, ": c_t = ", trueCenter9[[t]],
        ", 8-cell Dalí strip (b_0..b_7) = ", Reverse[IntegerDigits[rTrajectory[[t]], 2, 8]],
        " (state index r = ", rTrajectory[[t]], ")"],
  {t, 1, Length[rTrajectory]}
];

(* Export complete summary JSON *)
exportData = <|
  "MatrixDimension" -> NStates,
  "RankReal_TW" -> rankRealW,
  "RankReal_TB" -> rankRealB,
  "RankF2_TW" -> rankF2W,
  "RankF2_TB" -> rankF2B,
  "NonZeroEigenvalues_TW" -> Round[ReIm /@ SortBy[nonZeroEigsW, -Abs[#] &], 0.0001],
  "NonZeroEigenvalues_TB" -> Round[ReIm /@ SortBy[nonZeroEigsB, -Abs[#] &], 0.0001],
  "PureWhiteContraction" -> (Total /@ wContraction[[1 ;; 27]]),
  "BlackThenWhiteContraction" -> (Total /@ bThenWContraction[[1 ;; 27]]),
  "Compat7CellContraction" -> (Total /@ wCompatContraction),
  "UniversalStabilization_TW" -> <|
    "Tail_a" -> universalStab[[1]],
    "Period_p" -> universalStab[[2]],
    "Identity" -> "T_W^26 == T_W^22"
  |>,
  "TwoHandleTriangleTests" -> results
|>;

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\artifacts\\dali_cross_spectrum.json", exportData, "RawJSON"];
Print["\nSaved JSON report to artifacts/dali_cross_spectrum.json"];
