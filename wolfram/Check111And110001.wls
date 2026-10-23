(* Check111And110001.wls *)
checkDetailed[K_, q0_, b_, u_List] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, preWord, iterWhite, iterPreWhite, fullSet, nonZeroSet,
   bit0ZeroMask, bit0OneMask, subsetB, colConstAny,
   WinitNZ, S1NZ, WmidNZ, S0NZ, W0, bwdU},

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
  preWord[v_List, S_Integer] := Fold[If[#2 == 1, preB[#1], preW[#1]] &, S, Reverse[v]];
  iterWhite[q_, S_Integer] := Nest[imageW, S, q];
  iterPreWhite[q_, S_Integer] := Nest[preW, S, q];

  fullSet = 2^NStates - 1;
  nonZeroSet = fullSet - 1;
  bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
  colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

  WinitNZ = iterWhite[q0, nonZeroSet];
  S1NZ = applyWord[u, WinitNZ];
  WmidNZ = iterWhite[q0, S1NZ];
  S0NZ = applyWord[u, WmidNZ];
  W0 = iterWhite[q0 - b, 1];
  bwdU = preWord[u, 1];

  <|
    "WinitNZ_fix" -> (imageW[WinitNZ] == WinitNZ),
    "WmidNZ_fix" -> (imageW[WmidNZ] == WmidNZ),
    "iterW_S0NZ_eq_WmidNZ" -> (iterWhite[q0, S0NZ] == WmidNZ),
    "S0NZ_whiteOk" -> AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0NZ]] &],
    "S0NZ_uOk" -> AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], WmidNZ]] &],
    "W0_fix" -> (imageW[W0] == W0),
    "preW1_fix" -> (preW[1] == 1),
    "bwd_b_eq_1" -> (iterPreWhite[b, bwdU] == 1),
    "tailW_ok" -> AllTrue[Range[0, b], colConstAny[BitAnd[W0, iterPreWhite[b - #, bwdU]]] &],
    "tailU_ok" -> AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[BitAnd[applyWord[Take[u, #], W0], preWord[Drop[u, #], 1]]] &]
  |>
];

Print["u = 111 at K=11, q0=42, b=20: ", Normal[checkDetailed[11, 42, 20, {1, 1, 1}]]];
Print["u = 110001 at K=11, q0=42, b=20: ", Normal[checkDetailed[11, 42, 20, {1, 1, 0, 0, 0, 1}]]];
Print["u = 110001 at K=12, q0=48, b=23: ", Normal[checkDetailed[12, 48, 23, {1, 1, 0, 0, 0, 1}]]];
