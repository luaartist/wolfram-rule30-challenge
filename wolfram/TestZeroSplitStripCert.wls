(* ::Package:: *)
(* ========================================================================== *)
(* The Zero-Vacuum Split Theorem for the 8-Cell Dalí Cross!                   *)
(* Hypothesis:                                                                *)
(*   Why did standard stripCert fail on 0^q 101, 0^q 1111, 0^q 10001,         *)
(*   0^q 11101, 0^q 11111?                                                    *)
(*    ONLY because the all-zeros vacuum strip state r = 0 (1 << 0 = 1) has     *)
(*   a self-loop 0 -> 0 that continuously re-injects transient states!        *)
(*   Once you split phase 0 into:                                             *)
(*     Case A: r_t = 0 forever at period boundaries (Tube({0}))               *)
(*     Case B: r_t enters fullSet \ {0} = fullSet - 1 (which is forward-      *)
(*             closed because no r != 0 can reach 0!)                         *)
(*   Then iterW(w, k, fullSet - 1) contracts directly to the 7-state sink     *)
(*   attractor A_1 where standard forward colConst holds at EVERY white phase!*)
(* ========================================================================== *)

K = 8;
NStates = 2^K;

stripStepRight[a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  NStates
];

WStepMask = Table[
  BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]],
  {r, 0, NStates - 1}
];
BStepMask = Table[
  BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]],
  {r, 0, NStates - 1}
];

imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];
iterW[w_List, k_Integer, S_Integer] := Nest[applyWord[w, #] &, S, k];

fullSet = 2^NStates - 1;
nonZeroSet = fullSet - 1; (* All 255 non-zero states r in {1..255} *)

subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

(* Check if nonZeroSet is forward-closed under w AND contracts after k steps to S1 with standard forward colConst! *)
zeroSplitCert[w_List, k_Integer] := Module[{imgNonZero, S1, cur, okS1 = True, okZeroTube = True, fwd0, bwd0},
  (* 1. Check that no non-zero state can ever reach state 0 in one period of w *)
  imgNonZero = applyWord[w, nonZeroSet];
  If[!subsetB[imgNonZero, nonZeroSet], Return[<|"Certified" -> False, "Reason" -> "nonZeroSet not closed"|>]];

  (* 2. Evolve nonZeroSet for k periods to get S1, check w(S1) ⊆ S1 and forward colConst on S1 *)
  S1 = iterW[w, k, nonZeroSet];
  If[!subsetB[applyWord[w, S1], S1], Return[<|"Certified" -> False, "Reason" -> "S1 not invariant"|>]];
  cur = S1;
  Do[
    If[w[[phi]] == 0 && !colConstAny[cur], okS1 = False; Break[]];
    cur = If[w[[phi]] == 1, imageB[cur], imageW[cur]],
    {phi, 1, Length[w]}
  ];
  If[!okS1, Return[<|"Certified" -> False, "Reason" -> "S1 colConst failed", "SizeS1" -> DigitCount[S1, 2, 1]|>]];

  (* 3. For state {0} (mask = 1), check that any 1-period path 0 -> ... -> 0 has constant bit 0 at white phases *)
  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  Do[
    If[w[[phi]] == 0 && !colConstAny[BitAnd[fwd0[[phi]], bwd0[[phi]]]],
      okZeroTube = False; Break[]
    ],
    {phi, 1, Length[w]}
  ];

  <|
    "Certified" -> (okS1 && okZeroTube),
    "SizeS1" -> DigitCount[S1, 2, 1],
    "StatesInS1" -> Select[Range[0, NStates - 1], BitGet[S1, #] == 1 &]
  |>
];

Print["=================================================================="];
Print["TESTING THE 2-CASE ZERO-VACUUM SPLIT CERTIFICATE (r = 0 vs r != 0)"];
Print["=================================================================="];

familiesToTest = {
  {1, 0, 1},
  {1, 1, 1, 1},
  {1, 0, 0, 0, 1},
  {1, 1, 1, 0, 1},
  {1, 1, 1, 1, 1}
};

Do[
  uStr = StringJoin[ToString /@ u];
  Print["\n--- Testing Family 0^q ++ ", uStr, " (for q = 9..25, warmup k = 3) ---"];
  passList = {};
  Do[
    w = Join[ConstantArray[0, q], u];
    res = zeroSplitCert[w, 3];
    If[res["Certified"], AppendTo[passList, q]];
    If[MemberQ[{9, 10, 11, 12, 14, 22, 23, 24, 25}, q],
      Print["   q = ", q, ": ", res]
    ],
    {q, 9, 25}
  ];
  Print["   Passed q in 9..25: ", passList];
  ,
  {u, familiesToTest}
];
