(* CheckShift10101.wls *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
K = 10; q0 = 36;
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
iterW[q_, S_] := Nest[appC[0, #] &, S, q];
Winit = iterW[q0, Range[1, 2^K - 1]];
s10101 = appW[{1, 0, 1, 0, 1}, Winit];
s100001 = appW[{1, 0, 0, 0, 0, 1}, Winit];
s111101 = appW[{1, 1, 1, 1, 0, 1}, Winit];
Print["s10101 = ", s10101];
Print["s100001 = ", s100001];
Print["s111101 = ", s111101];
Print["Winit = ", Winit];
For[i = 0, i <= 6, i++,
  Print["i=", i, " iterW[i, s10101]=", iterW[i, s10101], " iterW[i, s111101]=", iterW[i, s111101], " iterW[i, s100001]=", iterW[i, s100001]];
];
