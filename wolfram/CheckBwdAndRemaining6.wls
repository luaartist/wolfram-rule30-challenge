(* CheckBwdAndRemaining6.wls *)
K = 8; NStates = 2^K;
stripStepRight[a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  NStates
];
WStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]], {r, 0, NStates - 1}];
BStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]], {r, 0, NStates - 1}];
imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];
popCount[S_Integer] := DigitCount[S, 2, 1];
maskToList[S_Integer] := Select[Range[0, NStates - 1], BitGet[S, #] == 1 &];
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];
fullSet = 2^NStates - 1;
nonZeroSet = fullSet - 1;

Print["=== 1. BACKWARD PREIMAGE STABILIZATION FOR THE 6 ZERO-SPLIT FAMILIES ==="];
fwdFrom0 = NestList[imageW, 1, 15];
Print["fwdFrom0 popCounts (i=0..15): ", popCount /@ fwdFrom0];
Print["Is imageW(fwdFrom0[[9]]) == fwdFrom0[[9]]? ", imageW[fwdFrom0[[9]]] == fwdFrom0[[9]],
  ", i=14 fixed? ", imageW[fwdFrom0[[14]]] == fwdFrom0[[14]]];

Do[
  uStr = StringJoin[ToString /@ u];
  bwdU = Fold[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[u]];
  bwdList = NestList[preW, bwdU, 16];
  (* Check when bwdList stabilizes! *)
  fixedIdx = SelectFirst[Range[1, 16], bwdList[[# + 1]] == bwdList[[#]] &];
  (* Also check if applyWord[w22, nonZeroSet] is a subset of nonZeroSet! *)
  w22 = Join[ConstantArray[0, 22], u];
  nzClosed = subsetB[applyWord[u, Nest[imageW, nonZeroSet, 14]], nonZeroSet];
  Print["u = ", uStr, ": bwd stabilizes at step ", fixedIdx - 1,
    " (popCount=", popCount[bwdList[[fixedIdx]]], ")",
    ", fixed bwd intersect fixed fwdFrom0 = ", maskToList[BitAnd[bwdList[[fixedIdx]], fwdFrom0[[15]]]],
    ", nzClosed=", nzClosed];
  , {u, {{1, 0, 1}, {1, 1, 1, 1}, {1, 0, 0, 0, 1}, {1, 1, 1, 0, 1}, {1, 1, 1, 1, 1}, {1, 0, 1, 1, 0, 1}}}
];

Print["\n=== 2. INSPECTING THE 6 REMAINING SUFFIXES: 111, 10101, 11001, 100001, 110001, 111101 ==="];
rem6 = {{1, 1, 1}, {1, 0, 1, 0, 1}, {1, 1, 0, 0, 1}, {1, 0, 0, 0, 0, 1}, {1, 1, 0, 0, 0, 1}, {1, 1, 1, 1, 0, 1}};
Do[
  uStr = StringJoin[ToString /@ u];
  W13 = Nest[imageW, fullSet, 13];
  S1 = applyWord[u, W13];
  W22 = Nest[imageW, S1, 22];
  S0 = applyWord[u, W22];
  S1nz = BitAnd[S1, nonZeroSet];
  W22nz = Nest[imageW, S1nz, 22];
  S0nz = applyWord[u, W22nz];
  (* Check if S0nz is closed (never hits 0) and whether colConst holds on S0nz! *)
  s0nzNoZero = !BitGet[S0nz, 0] == 1;
  s0nzValid = AllTrue[Range[0, 22], colConstAny[Nest[imageW, S0nz, #]] &];
  (* What are the states in S0 and S0nz? *)
  Print["u = ", uStr,
    ": |S0|=", popCount[S0], " (", maskToList[S0], ")",
    ", |S0nz|=", popCount[S0nz], " (", maskToList[S0nz], ")",
    ", 0 in S0nz? ", BitGet[S0nz, 0] == 1,
    ", S0nz colConst on 0^q? ", s0nzValid];
  , {u, rem6}
];
