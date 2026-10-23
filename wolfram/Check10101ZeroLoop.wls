(* Check10101ZeroLoop.wls *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

For[K = 6, K <= 12, K++,
  Module[{u = {1, 0, 1, 0, 1}, imgW, imgB, appC, appW, preC, preW, bwdU},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    preC[c_, S_] := Select[Range[0, 2^K - 1], Intersection[If[c == 1, imgB, imgW][[# + 1]], S] != {} &];
    preW[w_, S_] := Fold[preC[#2, #1] &, S, Reverse[w]];
    bwdU = preW[u, {0}];
    Print["K=", K, " bwdU = preW[10101, {0}] = ", bwdU, " (binary: ", IntegerString[#, 2, K] & /@ bwdU, ")"];
  ]
];
