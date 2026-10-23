(* TestK9K10ZeroLoop.wls:
   Checks whether 0 can even reach 0 (or if stripCert / zeroSplitCert passes!)
   at K = 8, 9, 10, 11 for ALL 12 families that didn't pass K=8 stripCert!
*)

checkFamilyAtK[K_, u_List, q_:22] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, fullSet, nonZeroSet, bit0ZeroMask, bit0OneMask, subsetB, colConstAny,
   w, S0, stdPass, zeroReachesZero, S1nz, S0nz, nzPass, fwd0, bwd0, tube0Pass},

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
  applyWord[v_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, v];

  fullSet = 2^NStates - 1;
  nonZeroSet = fullSet - 1;
  bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
  colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

  w = Join[ConstantArray[0, q], u];
  S0 = Nest[applyWord[w, #] &, fullSet, 3];
  stdPhases = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, S0, w];
  stdPass = subsetB[Last[stdPhases], S0] && AllTrue[Range[1, Length[w]], w[[#]] == 1 || colConstAny[stdPhases[[#]]] &];

  (* Check if 0 is even in S0! Or if 0 can reach 0 in one period of w! *)
  zeroInS0 = (BitGet[S0, 0] == 1);
  zeroReachesZero = (BitGet[applyWord[w, 1], 0] == 1);

  S0nz = Nest[applyWord[w, #] &, nonZeroSet, 3];
  nzPhases = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, S0nz, w];
  nzClosed = (BitGet[applyWord[w, nonZeroSet], 0] == 0);
  nzPass = nzClosed && subsetB[Last[nzPhases], S0nz] && AllTrue[Range[1, Length[w]], w[[#]] == 1 || colConstAny[nzPhases[[#]]] &];

  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  tube0Pass = AllTrue[Range[1, Length[w]], w[[#]] == 1 || colConstAny[BitAnd[fwd0[[#]], bwd0[[#]]]] &];

  <|
    "K" -> K,
    "stdPass" -> stdPass,
    "zeroInS0" -> zeroInS0,
    "0->0?" -> zeroReachesZero,
    "nzClosed" -> nzClosed,
    "nzPass" -> nzPass,
    "tube0Pass" -> tube0Pass,
    "CERTIFIED" -> (stdPass || (nzPass && (!zeroReachesZero || tube0Pass)))
  |>
];

rem12 = {
  {1, 0, 1}, {1, 1, 1}, {1, 1, 1, 1},
  {1, 0, 0, 0, 1}, {1, 0, 1, 0, 1}, {1, 1, 0, 0, 1}, {1, 1, 1, 0, 1}, {1, 1, 1, 1, 1},
  {1, 0, 0, 0, 0, 1}, {1, 0, 1, 1, 0, 1}, {1, 1, 0, 0, 0, 1}, {1, 1, 1, 1, 0, 1}
};

Do[
  uStr = StringJoin[ToString /@ u];
  Print["=== Suffix u = ", uStr, " ==="];
  Do[
    res = checkFamilyAtK[k, u, 25];
    Print["  K=", k, ": ", Normal[res]];
    If[res["CERTIFIED"], Break[]];
    , {k, {8, 9, 10}}
  ];
  , {u, rem12}
];
