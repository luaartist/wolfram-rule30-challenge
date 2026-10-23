(* CheckLast3AtK11.wls:
   Inspects the exact 0 -> 0 paths (or multi-path split of 0 -> 0!) for the last 3 suffixes:
   111, 10101, 110001 at K = 8, 9, 10, 11!
*)

inspectZeroLoop[K_, u_List, q_:25] := Module[
  {NStates = 2^K, stripStepRight, WStepMask, BStepMask, imageW, imageB, preW, preB,
   applyWord, w, fwd0, bwd0, tubeMasks, bwdU, preUStates},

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

  w = Join[ConstantArray[0, q], u];
  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  tubeMasks = MapThread[BitAnd, {fwd0, bwd0}];
  (* Look at the states right before u starts (phase q+1): *)
  preU = tubeMasks[[q + 1]];
  preUStates = Select[Range[0, NStates - 1], BitGet[preU, #] == 1 &];
  Print["  K=", K, ": states at end of 0^q in Tube(0->0) = ", preUStates, " (count=", Length[preUStates], ")"];
  (* Wait: if there are only a few states at phase q+1 in Tube(0->0), what if we split Tube(0->0) by the state s at phase q+1?! *)
  If[Length[preUStates] > 0 && Length[preUStates] <= 16,
    allSingleSplitOk = AllTrue[preUStates, Function[s,
      Module[{bwdFromS, fwdDuringU, bwdDuringU, okW, okU},
        (* Backward from single state s at phase q+1 through 0^q *)
        bwdFromS = Reverse[NestList[preW, BitShiftLeft[1, s], q]];
        okW = AllTrue[Range[1, q],
          Module[{m = BitAnd[fwd0[[#]], bwdFromS[[#]]]},
            DigitCount[m, 2, 1] <= 1 || Length[Union[BitGet[Select[Range[0, NStates - 1], BitGet[m, #] == 1 &], 0]]] <= 1
          ] &
        ];
        (* Forward from single state s at phase q+1 through u, intersected with bwd0 *)
        fwdDuringU = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, BitShiftLeft[1, s], u];
        okU = AllTrue[Range[1, Length[u]],
          u[[#]] == 1 || Module[{m = BitAnd[fwdDuringU[[#]], bwd0[[q + #]]]},
            Length[Union[BitGet[Select[Range[0, NStates - 1], BitGet[m, #] == 1 &], 0]]] <= 1
          ] &
        ];
        okW && okU
      ]
    ]];
    Print["    Wait: if we split Tube(0->0) by which state s in ", preUStates, " is hit at the end of 0^q, is EVERY branch colConst?! -> ", allSingleSplitOk];
  ];
];

Do[
  Print["=== Suffix u = ", StringJoin[ToString /@ u], " ==="];
  Do[inspectZeroLoop[k, u, 25], {k, {8, 9, 10, 11}}];
  , {u, {{1, 1, 1}, {1, 0, 1, 0, 1}, {1, 1, 0, 0, 0, 1}}}
];
