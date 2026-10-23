#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

For[K = 6, K <= 11, K++,
  Module[{imgW, imgB, appC, appW, iterW, q0 = 3 * K + 6, W1, S1, W2, S2, W3},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    W1 = iterW[q0, Range[0, 2^K - 1]]; (* FullSet including 0! *)
    S1 = appW[u10101, W1];
    W2 = iterW[q0, S1];
    S2 = appW[u10101, W2];
    W3 = iterW[q0, S2];
    Print["K=", K, " q0=", q0,
      ": |W1|=", Length[W1], " (has 0? ", MemberQ[W1, 0], ")",
      " | |S1|=", Length[S1],
      " | |W2|=", Length[W2], " (has 0? ", MemberQ[W2, 0], ")",
      " | |S2|=", Length[S2], " (S2==S1? ", S2 == S1, ")",
      " | |W3|=", Length[W3], " (W3==W2? ", W3 == W2, ")",
      " | col1 on S2: ", Union[BitGet[#, 0] & /@ S2],
      " | col1 on appC[1,W2]: ", Union[BitGet[#, 0] & /@ appC[1, W2]],
      " | col1 on appW[{1,0,1},W2]: ", Union[BitGet[#, 0] & /@ appW[{1, 0, 1}, W2]]];
  ]
];
