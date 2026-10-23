(* ::Package:: *)
(* Scan all suffixes u of length 1..6 for BOTH standard stripCert and zeroSplitCert *)
(* at the K=8 Dalí Cross stabilization residues q in {22, 23, 24, 25} *)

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
nonZeroSet = fullSet - 1;
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

stripCert[w_List, k_Integer] := Module[{S0, cur, ok = True},
  S0 = iterW[w, k, fullSet];
  If[!subsetB[applyWord[w, S0], S0], Return[False]];
  cur = S0;
  Do[
    If[w[[phi]] == 0 && !colConstAny[cur], ok = False; Break[]];
    cur = If[w[[phi]] == 1, imageB[cur], imageW[cur]],
    {phi, 1, Length[w]}
  ];
  ok
];

zeroSplitCertBool[w_List, k_Integer] := Module[{imgNonZero, S1, cur, okS1 = True, okZeroTube = True, fwd0, bwd0},
  imgNonZero = applyWord[w, nonZeroSet];
  If[!subsetB[imgNonZero, nonZeroSet], Return[False]];
  S1 = iterW[w, k, nonZeroSet];
  If[!subsetB[applyWord[w, S1], S1], Return[False]];
  cur = S1;
  Do[
    If[w[[phi]] == 0 && !colConstAny[cur], okS1 = False; Break[]];
    cur = If[w[[phi]] == 1, imageB[cur], imageW[cur]],
    {phi, 1, Length[w]}
  ];
  If[!okS1, Return[False]];
  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  Do[
    If[w[[phi]] == 0 && !colConstAny[BitAnd[fwd0[[phi]], bwd0[[phi]]]],
      okZeroTube = False; Break[]
    ],
    {phi, 1, Length[w]}
  ];
  okS1 && okZeroTube
];

candidateU6 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 6}
], 1];

stdFamilies = {};
zeroSplitNewFamilies = {};

Do[
  uStr = StringJoin[ToString /@ u];
  If[AllTrue[{22, 23, 24, 25}, stripCert[Join[ConstantArray[0, #], u], 2] &],
    q0 = 22;
    While[q0 > 1 && stripCert[Join[ConstantArray[0, q0 - 1], u], 2], q0--];
    AppendTo[stdFamilies, <|"u" -> uStr, "q0" -> q0, "Type" -> "StandardStripCert"|>],
    (* Otherwise check zeroSplitCertBool with k = 3 *)
    If[AllTrue[{22, 23, 24, 25}, zeroSplitCertBool[Join[ConstantArray[0, #], u], 3] &],
      q0 = 22;
      While[q0 > 1 && zeroSplitCertBool[Join[ConstantArray[0, q0 - 1], u], 3], q0--];
      AppendTo[zeroSplitNewFamilies, <|"u" -> uStr, "q0" -> q0, "Type" -> "ZeroVacuumSplitCert"|>]
    ]
  ],
  {u, candidateU6}
];

Print["=================================================================="];
Print["SUMMARY OF INFINITE FAMILIES 0^q ++ u (|u| <= 6) AT K=8 DALI CROSS"];
Print["=================================================================="];
Print["1. Standard Bitmask StripCert Infinite Families (count = ", Length[stdFamilies], "):"];
Do[Print["   0^q ++ ", f["u"], " for all q >= ", f["q0"]], {f, stdFamilies}];

Print["\n2. NEW Zero-Vacuum Split (7-Cube Chair + Vacuum {0}) Infinite Families (count = ", Length[zeroSplitNewFamilies], "):"];
Do[Print["   0^q ++ ", f["u"], " for all q >= ", f["q0"]], {f, zeroSplitNewFamilies}];

Print["\nTotal Infinite Families Excluded (|u| <= 6): ", Length[stdFamilies] + Length[zeroSplitNewFamilies], " / ", Length[candidateU6]];
