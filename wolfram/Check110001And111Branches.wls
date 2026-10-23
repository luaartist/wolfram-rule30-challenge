(* Check110001And111Branches.wls *)
inspectTubeAtK[K_, q0_, b_, u_List] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, preWord, iterWhite, iterPreWhite, W0, bwdU, endOfWhiteStates},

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

  W0 = iterWhite[q0 - b, 1];
  bwdU = preWord[u, 1];
  endMask = BitAnd[W0, bwdU];
  endOfWhiteStates = Select[Range[0, NStates - 1], BitGet[endMask, #] == 1 &];
  Print["u=", StringJoin[ToString /@ u], ", K=", K, ": W0_fix=", imageW[W0] == W0,
    ", bwd_b_eq_1=", iterPreWhite[b, bwdU] == 1,
    ", endOfWhiteStates=", endOfWhiteStates];
];

inspectTubeAtK[11, 43, 20, {1, 1, 1}];
inspectTubeAtK[12, 48, 23, {1, 1, 0, 0, 0, 1}];
inspectTubeAtK[9, 30, 14, {1, 1, 0, 0, 0, 1}];
