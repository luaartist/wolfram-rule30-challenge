(* ::Package:: *)
(* Export hex literals for (W_init, W0, W_mid, S0, bwdU) for K=10, 11, 12 *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

toMask[states_] := Total[BitShiftLeft[1, states]];
toHex[n_] := "0x" <> IntegerString[n, 16];

computeWitness[K_, q0_, b_, u_] := Module[
  {imgW, imgB, preW, preB, appC, appW, iterW, preC, preWord, iterPreW,
   Winit, W0, S1, Wmid, S0, bwdU},
  imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
  imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
  preW = Table[{}, {2^K}];
  preB = Table[{}, {2^K}];
  Do[
    Do[AppendTo[preW[[y + 1]], x], {y, imgW[[x + 1]]}];
    Do[AppendTo[preB[[y + 1]], x], {y, imgB[[x + 1]]}],
    {x, 0, 2^K - 1}
  ];
  appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
  appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
  iterW[q_, S_] := Nest[appC[0, #] &, S, q];
  preC[c_, S_] := Union @@ (If[c == 1, preB, preW][[# + 1]] & /@ S);
  preWord[w_, S_] := Fold[preC[#2, #1] &, S, Reverse[w]];
  iterPreW[q_, S_] := Nest[preC[0, #] &, S, q];

  Winit = iterW[q0, Range[1, 2^K - 1]];
  W0 = iterW[q0 - b, {0}];
  S1 = appW[u, Winit];
  Wmid = iterW[q0, S1];
  S0 = appW[u, Wmid];
  bwdU = preWord[u, {0}];

  <|
    "W_init" -> toHex[toMask[Winit]],
    "W0" -> toHex[toMask[W0]],
    "W_mid" -> toHex[toMask[Wmid]],
    "S0" -> toHex[toMask[S0]],
    "bwdU" -> toHex[toMask[bwdU]]
  |>
];

out = <|
  "K10_100001" -> computeWitness[10, 36, 17, {1,0,0,0,0,1}],
  "K10_111101" -> computeWitness[10, 36, 17, {1,1,1,1,0,1}],
  "K11_111" -> computeWitness[11, 43, 20, {1,1,1}],
  "K12_110001" -> computeWitness[12, 42, 17, {1,1,0,0,0,1}]
|>;

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\artifacts\\witnesses_k10_k12.json", out, "JSON"];
Print["Exported witnesses_k10_k12.json successfully!"];
