(* ::Package:: *)
(* Inspect the remaining 3 length <= 5 families: 111, 11001, 10101 at K=8 and K=9 *)

stripStepRight[K_, a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  2^K
];

inspectFamily[u_List, K_Integer, q_Integer] := Module[
  {NStates = 2^K, WStepMask, BStepMask, imageW, imageB, preW, preB, applyWord,
   w, S0, active, edges, g, sccs, recSCCs, bit0ZeroMask, bit0OneMask, subsetB, colConstAny, checkTube},

  WStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[K, 0, 0, r]], BitShiftLeft[1, stripStepRight[K, 0, 1, r]]], {r, 0, NStates - 1}];
  BStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[K, 1, 0, r]], BitShiftLeft[1, stripStepRight[K, 1, 1, r]]], {r, 0, NStates - 1}];
  imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
  imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
  preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  applyWord[word_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, word];

  bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
  subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
  colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

  checkTube[word_List, A_Integer] := Module[{fwd, bwd, ok = True},
    fwd = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, A, word];
    bwd = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, A, Reverse[word]]];
    Do[
      If[word[[phi]] == 0 && !colConstAny[BitAnd[fwd[[phi]], bwd[[phi]]]],
        ok = False; Break[]
      ],
      {phi, 1, Length[word]}
    ];
    ok
  ];

  w = Join[ConstantArray[0, q], u];
  S0 = FixedPoint[applyWord[w, #] &, 2^NStates - 1, 15];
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
  recSCCs = Select[sccs, EdgeCount[Subgraph[g, #]] > 0 &];
  <|
    "u" -> StringJoin[ToString /@ u],
    "K" -> K,
    "q" -> q,
    "RecurrentSCCs" -> recSCCs,
    "TubeValidPerRecSCC" -> (checkTube[w, Sum[BitShiftLeft[1, r], {r, #}]] & /@ recSCCs)
  |>
];

Do[
  Print[inspectFamily[u, 8, 22]];
  Print[inspectFamily[u, 9, 22]];
  ,
  {u, {{1, 1, 1}, {1, 1, 0, 0, 1}, {1, 0, 1, 0, 1}}}
];
