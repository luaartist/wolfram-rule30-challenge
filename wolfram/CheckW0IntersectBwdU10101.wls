(* CheckW0IntersectBwdU10101.wls *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

For[K = 6, K <= 12, K++,
  Module[{u = {1, 0, 1, 0, 1}, imgW, imgB, appC, appW, iterW, preC, preW, W0, bwdU, inter},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];
    preC[c_, S_] := Select[Range[0, 2^K - 1], Intersection[If[c == 1, imgB, imgW][[# + 1]], S] != {} &];
    preW[w_, S_] := Fold[preC[#2, #1] &, S, Reverse[w]];
    W0 = iterW[3*K + 6, {0}];
    bwdU = preW[u, {0}];
    inter = Intersection[W0, bwdU];
    Print["K=", K, " |W0|=", Length[W0], " |bwdU|=", Length[bwdU], " W0 ∩ bwdU = ", inter];
  ]
];
