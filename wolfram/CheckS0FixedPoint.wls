(* ::Package:: *)
K = 8;
NStates = 2^K;
stripStepRight[a_, z_, r_] := Mod[BitXor[BitOr[BitShiftLeft[r, 1], a], BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]], NStates];
WStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]], {r, 0, NStates - 1}];
BStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]], {r, 0, NStates - 1}];
imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];

fullSet = 2^NStates - 1;
W13 = Nest[imageW, fullSet, 13];

candidateU6 = Flatten[Table[Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &], {len, 1, 6}], 1];

Do[
  S1u = applyWord[u, W13];
  W22S1 = Nest[imageW, S1u, 22];
  S0u = applyWord[u, W22S1];
  W22S0 = Nest[imageW, S0u, 22];
  If[imageW[W22S1] == W22S1,
    Print["u = ", StringJoin[ToString /@ u],
          ": W(W^22(S1)) == W^22(S1) is True | W(W^22(S0)) == W^22(S0) is ", imageW[W22S0] == W22S0,
          " | W^22(S0) == W^22(S1) is ", W22S0 == W22S1,
          " | S0 == S1 is ", S0u == S1u]
  ],
  {u, candidateU6}
];
