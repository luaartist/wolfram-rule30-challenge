(* FindMinQ0B.wls: Finds minimum (q0, b) for K=8,9,10,11,12 *)
checkFast[K_, q0_, b_, u_List, mode_] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, preWord, iterWhite, iterPreWhite, fullSet, nonZeroSet,
   bit0ZeroMask, bit0OneMask, subsetB, colConstAny, Winit, S1, Wmid, S0, W0, bwdU},
  stripStepRight[a_, z_, r_] := Mod[BitXor[BitOr[BitShiftLeft[r, 1], a], BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]], NStates];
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
  fullSet = 2^NStates - 1; nonZeroSet = fullSet - 1;
  bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
  colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];
  If[mode == "white",
    Winit = iterWhite[q0, fullSet]; S1 = applyWord[u, Winit]; Wmid = iterWhite[q0, S1]; S0 = applyWord[u, Wmid];
    (imageW[Winit] == Winit) && (imageW[Wmid] == Wmid) && (iterWhite[q0, S0] == Wmid) &&
    AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], Wmid]] &],
    Winit = iterWhite[q0, nonZeroSet]; S1 = applyWord[u, Winit]; Wmid = iterWhite[q0, S1]; S0 = applyWord[u, Wmid];
    W0 = iterWhite[q0 - b, 1]; bwdU = preWord[u, 1];
    (imageW[Winit] == Winit) && (imageW[Wmid] == Wmid) && (iterWhite[q0, S0] == Wmid) &&
    AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], Wmid]] &] &&
    (imageW[W0] == W0) && (preW[1] == 1) && (iterPreWhite[b, bwdU] == 1) &&
    AllTrue[Range[0, b], colConstAny[BitAnd[W0, iterPreWhite[b - #, bwdU]]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[BitAnd[applyWord[Take[u, #], W0], preWord[Drop[u, #], 1]]] &]
  ]
];

Print["K=9 white 11001 min q0: ", SelectFirst[Range[14, 30], checkFast[9, #, 0, {1, 1, 0, 0, 1}, "white"] &]];
Print["K=10 zeroSplit 100001 & 111101 (q0=34, b=17): ",
  checkFast[10, 34, 17, {1, 0, 0, 0, 0, 1}, "zero"] && checkFast[10, 34, 17, {1, 1, 1, 1, 0, 1}, "zero"]];
Print["K=10 zeroSplit 100001 & 111101 (q0=33, b=16): ",
  checkFast[10, 33, 16, {1, 0, 0, 0, 0, 1}, "zero"] && checkFast[10, 33, 16, {1, 1, 1, 1, 0, 1}, "zero"]];
Print["K=11 zeroSplit 111 (q0=39, b=16): ", checkFast[11, 39, 16, {1, 1, 1}, "zero"]];
Print["K=11 zeroSplit 111 (q0=38, b=15): ", checkFast[11, 38, 15, {1, 1, 1}, "zero"]];
Print["K=12 zeroSplit 110001 (q0=44, b=19): ", checkFast[12, 44, 19, {1, 1, 0, 0, 0, 1}, "zero"]];
Print["K=12 zeroSplit 110001 (q0=42, b=17): ", checkFast[12, 42, 17, {1, 1, 0, 0, 0, 1}, "zero"]];
