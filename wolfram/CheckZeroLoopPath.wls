(* ::Package:: *)
K = 8; NStates = 2^K;
stripStepRight[a_, z_, r_] := Mod[BitXor[BitOr[BitShiftLeft[r, 1], a], BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]], NStates];
WStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]], {r, 0, NStates - 1}];
BStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]], {r, 0, NStates - 1}];
imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

Do[
  w = Join[ConstantArray[0, 15], u];
  fwd0 = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, 1, w];
  bwd0 = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[w]]];
  tubeStates = Table[Select[Range[0, NStates - 1], BitGet[BitAnd[fwd0[[phi]], bwd0[[phi]]], #] == 1 &], {phi, 1, Length[w] + 1}];
  Print["u = ", StringJoin[ToString /@ u], ": Tube(0 -> 0) states at end of 0^q and during u: ", Drop[tubeStates, 14]],
  {u, {{1, 0, 1}, {1, 1, 1, 1}, {1, 0, 0, 0, 1}, {1, 1, 1, 0, 1}, {1, 1, 1, 1, 1}, {1, 0, 1, 1, 0, 1}}}
];
