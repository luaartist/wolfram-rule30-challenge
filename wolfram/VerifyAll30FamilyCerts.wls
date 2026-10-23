(* VerifyAll30FamilyCerts.wls:
   Checks the exact finite boolean certificates whiteFamilyCert[K, q0, u]
   and zeroSplitFamilyCert[K, q0, b, u] across all 32 suffixes |u| <= 6!
*)

testAllFamilies[K_, q0_, b_, u_List] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, preWord, iterWhite, iterPreWhite, fullSet, nonZeroSet,
   bit0ZeroMask, bit0OneMask, subsetB, colConstAny,
   Winit, S1, Wmid, S0, whiteCert,
   WinitNZ, S1NZ, WmidNZ, S0NZ, W0, bwdU, zeroSplitCert},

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

  (* 1. whiteFamilyCert *)
  Winit = iterWhite[q0, fullSet];
  S1 = applyWord[u, Winit];
  Wmid = iterWhite[q0, S1];
  S0 = applyWord[u, Wmid];
  whiteCert = (imageW[Winit] == Winit) && (imageW[Wmid] == Wmid) && (iterWhite[q0, S0] == Wmid) &&
    AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], Wmid]] &];

  (* 2. zeroSplitFamilyCert (require q0 >= 2*b) *)
  WinitNZ = iterWhite[q0, nonZeroSet];
  S1NZ = applyWord[u, WinitNZ];
  WmidNZ = iterWhite[q0, S1NZ];
  S0NZ = applyWord[u, WmidNZ];
  W0 = iterWhite[q0 - b, 1];
  bwdU = preWord[u, 1];
  zeroSplitCert = (imageW[WinitNZ] == WinitNZ) && (imageW[WmidNZ] == WmidNZ) && (iterWhite[q0, S0NZ] == WmidNZ) &&
    AllTrue[Range[0, q0], colConstAny[iterWhite[#, S0NZ]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[applyWord[Take[u, #], WmidNZ]] &] &&
    (imageW[W0] == W0) && (preW[1] == 1) && (iterPreWhite[b, bwdU] == 1) &&
    AllTrue[Range[0, b], colConstAny[BitAnd[W0, iterPreWhite[b - #, bwdU]]] &] &&
    AllTrue[Range[0, Length[u] - 1], u[[# + 1]] == 1 || colConstAny[BitAnd[applyWord[Take[u, #], W0], preWord[Drop[u, #], 1]]] &];

  <|"whiteCert" -> whiteCert, "zeroSplitCert" -> zeroSplitCert|>
];

allSuffixes = Join[
  {{1}},
  Flatten[Table[Join[{1}, IntegerDigits[n, 2, len - 2], {1}], {len, 2, 6}, {n, 0, 2^(len - 2) - 1}], 1]
];

white8 = {};
zero8 = {};
other = {};

Do[
  res8 = testAllFamilies[8, 25, 11, u];
  uStr = StringJoin[ToString /@ u];
  If[res8["whiteCert"],
    AppendTo[white8, uStr],
    If[res8["zeroSplitCert"],
      AppendTo[zero8, uStr],
      AppendTo[other, u]
    ]
  ],
  {u, allSuffixes}
];

Print["K=8, q0=25, b=11: whiteFamilyCert passed ", Length[white8], "/32: ", white8];
Print["K=8, q0=25, b=11: zeroSplitFamilyCert passed ", Length[zero8], "/32: ", zero8];
Print["Remaining ", Length[other], " suffixes: ", (StringJoin[ToString /@ #]) & /@ other];

Do[
  uStr = StringJoin[ToString /@ u];
  res9 = testAllFamilies[9, 28, 13, u];
  res10 = testAllFamilies[10, 32, 16, u];
  res11 = testAllFamilies[11, 36, 18, u];
  Print["  u = ", uStr, ": K=9 -> ", Normal[res9], ", K=10 -> ", Normal[res10], ", K=11 -> ", Normal[res11]];
  , {u, other}
];
