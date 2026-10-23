(* ::Package:: *)
(* Check the exact tail and period of iterWhite(8, q, S1(u)) and iterWhite(8, q, S2(u))! *)
(* Wait: since S1(u) is a subset of fullSet, and W(W13) = W13, does iterWhite(8, q, S1(u)) *)
(* have period 1, 2, or 4 for q >= 18?! *)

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
applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];

fullSet = 2^NStates - 1;
W13 = Nest[imageW, fullSet, 13];
Print["Verify W(W13) == W13: ", imageW[W13] == W13, " (|W13| = ", DigitCount[W13, 2, 1], " states)"];

(* Wait: if W13 is ALREADY invariant under W (imageW[W13] == W13), what if we use k = 1 warm-up period
   instead of k = 2 warm-up periods?!
   Wait: at k = 1 warm-up period, S0 = applyWord[u, W13] = S1(u)!
   Let's check if stripCert(0^q ++ u, 8, k=1) ALREADY HOLDS for q >= 14!! *)
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

stripCert[w_List, k_Integer] := Module[{S0, cur, ok = True},
  S0 = Nest[applyWord[w, #] &, fullSet, k];
  If[!subsetB[applyWord[w, S0], S0], Return[False]];
  cur = S0;
  Do[
    If[w[[phi]] == 0 && !colConstAny[cur], ok = False; Break[]];
    cur = If[w[[phi]] == 1, imageB[cur], imageW[cur]],
    {phi, 1, Length[w]}
  ];
  ok
];

candidateU6 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 6}
], 1];

Print["\n=== CHECKING k=1 vs k=2 WARMUP AND ORBIT PERIOD OF S1(u) = applyWord(u, W13) ==="];
Do[
  uStr = StringJoin[ToString /@ u];
  S1u = applyWord[u, W13];
  orb = NestList[imageW, S1u, 26];
  (* Find tail a and period p of orb *)
  ap = SelectFirst[Flatten[Table[{a, p}, {a, 0, 22}, {p, 1, 25 - a}], 1], orb[[#[[1]] + #[[2]] + 1]] == orb[[#[[1]] + 1]] &];
  k1Pass = stripCert[Join[ConstantArray[0, 18], u], 1];
  k2Pass = stripCert[Join[ConstantArray[0, 18], u], 2];
  If[k1Pass || k2Pass,
    Print["u = ", uStr, ": k=1 pass (q=18) = ", k1Pass, ", k=2 pass (q=18) = ", k2Pass,
          ", W^q(S1(u)) stabilizes at tail a = ", ap[[1]], ", period p = ", ap[[2]]]
  ],
  {u, candidateU6}
];
