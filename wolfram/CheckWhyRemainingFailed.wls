(* CheckWhyRemainingFailed.wls *)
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

rem6 = {{1, 1, 1}, {1, 0, 1, 0, 1}, {1, 1, 0, 0, 1}, {1, 0, 0, 0, 0, 1}, {1, 1, 0, 0, 0, 1}, {1, 1, 1, 1, 0, 1}};
Do[
  uStr = StringJoin[ToString /@ u];
  w = Join[ConstantArray[0, 22], u];
  W13 = Nest[imageW, fullSet, 13];
  S1 = applyWord[u, W13];
  S1nz = BitAnd[S1, nonZeroSet];
  W22nz = Nest[imageW, S1nz, 22];
  S0nz = applyWord[u, W22nz];
  (* Check colConst on S0nz across ALL phases of w *)
  s0nzPhases = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, S0nz, w];
  s0nzWhiteOk = AllTrue[Range[1, Length[w]], w[[#]] == 1 || colConstAny[s0nzPhases[[#]]] &];
  (* Check bwdU and NestList[preW, bwdU, 15] *)
  bwdU = Fold[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[u]];
  bwd15 = Nest[preW, bwdU, 15];
  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  tubeZeroOk = AllTrue[Range[1, Length[w]], w[[#]] == 1 || colConstAny[BitAnd[fwd0[[#]], bwd0[[#]]]] &];
  Print["u = ", uStr,
    ": s0nzWhiteOk=", s0nzWhiteOk,
    ", bwdU=", maskToList[bwdU],
    ", bwd15=", maskToList[bwd15],
    ", tubeZeroOk=", tubeZeroOk];
  If[!s0nzWhiteOk,
    badPh = Select[Range[1, Length[w]], w[[#]] == 0 && !colConstAny[s0nzPhases[[#]]] &];
    Print["   S0nz bad white phases: ", badPh, " -> ", maskToList /@ s0nzPhases[[badPh]]];
  ];
  If[!tubeZeroOk,
    badTubePh = Select[Range[1, Length[w]], w[[#]] == 0 && !colConstAny[BitAnd[fwd0[[#]], bwd0[[#]]]] &];
    Print["   Tube(0->0) bad white phases: ", badTubePh, " -> ", (maskToList[BitAnd[fwd0[[#]], bwd0[[#]]]]) & /@ badTubePh];
  ];
  , {u, rem6}
];
