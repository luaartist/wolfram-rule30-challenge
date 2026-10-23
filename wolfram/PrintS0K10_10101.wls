(* PrintS0K10_10101.wls *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
K = 10; q0 = 36;
u = {1, 0, 1, 0, 1};
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
iterW[q_, S_] := Nest[appC[0, #] &, S, q];
Winit = iterW[q0, Range[1, 2^K - 1]];
S0 = appW[u, Winit];
toHex[S_] := "0x" <> IntegerString[Total[2^# & /@ S], 16];
Print["Winit=", S0 == appW[{1,1,1,1,0,1}, Winit]];
Print["S0_K10_10101 = ", toHex[S0]];
