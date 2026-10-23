(* VerifyRemainingAndMoveB.wls *)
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
    AllTrue[Range[0, b], colConstAny[BitAnd[W0, iterPreWhite[#, bwdU]]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[BitAnd[applyWord[Take[u, #], W0], preWord[Drop[u, #], 1]]] &]
  ]
];

Print["K=9 (q0=24) white 11001: ", checkFast[9, 24, 0, {1, 1, 0, 0, 1}, "white"]];
Print["K=10 (q0=36, b=17) zeroSplit 100001: ", checkFast[10, 36, 17, {1, 0, 0, 0, 0, 1}, "zero"]];
Print["K=10 (q0=36, b=17) zeroSplit 111101: ", checkFast[10, 36, 17, {1, 1, 1, 1, 0, 1}, "zero"]];
Print["K=11 (q0=43, b=20) zeroSplit 111: ", checkFast[11, 43, 20, {1, 1, 1}, "zero"]];
Print["K=12 (q0=42, b=17) zeroSplit 110001: ", checkFast[12, 42, 17, {1, 1, 0, 0, 0, 1}, "zero"]];

(* Wait: can we replace W0 = iterWhite[q0 - b, 1] with W_full = iterWhite[q0, fullSet] in zeroSplitFamilyCert?!
   Since 1 is a subset of fullSet, any state reachable from 1 in >= q0 - b steps is ALSO in W_full = iterWhite[q0 - b, fullSet]!
   And iterWhite[q, fullSet] stabilizes MUCH EARLIER than iterWhite[q, 1]! *)
checkWithWfull[K_, q0_, b_, u_List] := Module[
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
  Winit = iterWhite[q0, nonZeroSet]; S1 = applyWord[u, Winit]; Wmid = iterWhite[q0, S1]; S0 = applyWord[u, Wmid];
  W0 = iterWhite[q0 - b, fullSet]; bwdU = preWord[u, 1];
  (imageW[Winit] == Winit) && (imageW[Wmid] == Wmid) && (iterWhite[q0, S0] == Wmid) &&
  AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0]] &] &&
  AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], Wmid]] &] &&
  (imageW[W0] == W0) && (preW[1] == 1) && (iterPreWhite[b, bwdU] == 1) &&
  AllTrue[Range[0, b], colConstAny[BitAnd[W0, iterPreWhite[#, bwdU]]] &] &&
  AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[BitAnd[applyWord[Take[u, #], W0], preWord[Drop[u, #], 1]]] &]
];

Print["With W0 = iterWhite[q0-b, fullSet]:"];
Print["  K=10 (q0=34, b=17) 100001 & 111101: ",
  checkWithWfull[10, 34, 17, {1, 0, 0, 0, 0, 1}] && checkWithWfull[10, 34, 17, {1, 1, 1, 1, 0, 1}]];
Print["  K=11 (q0=39, b=20) 111: ", checkWithWfull[11, 39, 20, {1, 1, 1}]];
Print["  K=12 (q0=38, b=17) 110001: ", checkWithWfull[12, 38, 17, {1, 1, 0, 0, 0, 1}]];
