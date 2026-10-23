(* TestTail11Cert.wls:
   Verifies that for all 6 zeroSplit families at K=8 (and 100001, 111101 at K=10),
   w_tail = 0^b ++ u (with b=11 or 15) satisfies:
   1. preWord[K, w_tail, 1] == 1
   2. Every white phase s of w_tail has colConstAny[applyWord(take s, 1) &&& preWord(drop s, 1)] == True!
*)

testTailCert[K_, b_, u_List] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, preWord, bit0ZeroMask, bit0OneMask, subsetB, colConstAny,
   wTail, preTail, fwdTail, bwdTail, tailOk},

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

  bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
  colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

  wTail = Join[ConstantArray[0, b], u];
  fwdTail = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, wTail];
  bwdTail = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[wTail]]];
  preTail = First[bwdTail];
  tailOk = AllTrue[Range[1, Length[wTail]], wTail[[#]] == 1 || colConstAny[BitAnd[fwdTail[[#]], bwdTail[[#]]]] &];
  <|"preTail==1" -> (preTail == 1), "preW(1)==1" -> (preW[1] == 1), "tailOk" -> tailOk|>
];

Print["=== K=8, b=11 on the 6 Zero-Split Families ==="];
Do[
  Print["u = ", StringJoin[ToString /@ u], ": ", Normal[testTailCert[8, 11, u]]],
  {u, {{1, 0, 1}, {1, 1, 1, 1}, {1, 0, 0, 0, 1}, {1, 1, 1, 0, 1}, {1, 1, 1, 1, 1}, {1, 0, 1, 1, 0, 1}}}
];

Print["\n=== K=10, b=16 on 100001 and 111101 ==="];
Do[
  Print["u = ", StringJoin[ToString /@ u], ": ", Normal[testTailCert[10, 16, u]]],
  {u, {{1, 0, 0, 0, 0, 1}, {1, 1, 1, 1, 0, 1}}}
];
