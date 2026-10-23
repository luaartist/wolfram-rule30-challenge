(* ::Package:: *)
(* Check if S0 = iterW(8, w, k, fullSet) for 0^q 101 decomposes into a small DAG of *)
(* phase-0 bitmasks A_1, ..., A_d where:                                            *)
(*   (1) S0 is covered by A_1 U ... U A_d                                           *)
(*   (2) applyWord(w, A_i) is a subset of A_1 U ... U A_i (triangular/rank order!)  *)
(*   (3) On each A_i, the Forward-Backward Tube Forward(phi, A_i) & Backward(phi, A_i) *)
(*       has constant bit 0 at every white phase phi!                               *)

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
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];
fullSet = 2^NStates - 1;
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

checkTube[w_List, A_Integer] := Module[{fwd, bwd, ok = True},
  fwd = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, A, w];
  bwd = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, A, Reverse[w]]];
  Do[
    If[w[[phi]] == 0 && !colConstAny[BitAnd[fwd[[phi]], bwd[[phi]]]],
      ok = False; Break[]
    ],
    {phi, 1, Length[w]}
  ];
  ok
];

(* For a word w, find minimal warmup k such that S0 = iterW(w, k, fullSet) is invariant,
   and check how many phase-0 SCCs are inside S0! *)
analyzeS0DAG[w_List] := Module[{S0 = fullSet, kWarm = 0, nextS, active, edges, g, sccs,
  recMasks = {}, transMasks = {}},
  For[k = 1, k <= 20, k++,
    nextS = applyWord[w, S0];
    If[nextS == S0, kWarm = k - 1; Break[]];
    S0 = nextS;
  ];
  active = Select[Range[0, NStates - 1], BitGet[S0, #] == 1 &];
  edges = Flatten[Table[
    Module[{img = applyWord[w, BitShiftLeft[1, r]], tgts},
      tgts = Select[active, BitGet[img, #] == 1 &];
      DirectedEdge[r, #] & /@ tgts
    ],
    {r, active}
  ]];
  g = Graph[active, edges];
  sccs = ConnectedComponents[g];
  <|
    "Warmup_k" -> kWarm,
    "SizeOfS0" -> Length[active],
    "NumSCCsInS0" -> Length[sccs],
    "SCCsInS0" -> sccs,
    "AllTubesValid" -> AllTrue[sccs, checkTube[w, Sum[BitShiftLeft[1, r], {r, #}]] &]
  |>
];

Print["=== PHASE-0 ATTRACTOR S0 DAG DECOMPOSITION FOR 0^q 101 (q = 9..25, K=8) ==="];
Do[
  w = Join[ConstantArray[0, q], {1, 0, 1}];
  info = analyzeS0DAG[w];
  Print["q = ", q, ": kWarm = ", info["Warmup_k"],
        ", |S0| = ", info["SizeOfS0"],
        ", #SCCs in S0 = ", info["NumSCCsInS0"],
        " -> ", info["SCCsInS0"],
        ", AllTubesValid = ", info["AllTubesValid"]],
  {q, 9, 25}
];
