(* Test10101AtK10.wls *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

K = 10; q0 = 36; b = 17;
u = {1, 0, 1, 0, 1};
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
iterW[q_, S_] := Nest[appC[0, #] &, S, q];

preC[c_, S_] := Select[Range[0, 2^K - 1], Intersection[If[c == 1, imgB, imgW][[# + 1]], S] != {} &];
preW[w_, S_] := Fold[preC[#2, #1] &, S, Reverse[w]];
iterPreW[q_, S_] := Nest[preC[0, #] &, S, q];

(* 1. Check fullSet K (whiteFamilyCert) *)
WinitFull = iterW[q0, Range[0, 2^K - 1]];
S1Full = appW[u, WinitFull];
WmidFull = iterW[q0, S1Full];
S0Full = appW[u, WmidFull];
Print["FullSet K=10: |WinitFull|=", Length[WinitFull], " |WmidFull|=", Length[WmidFull], " |S0Full|=", Length[S0Full]];

(* 2. Check eraseZero (S0nz) *)
Winit = iterW[q0, Range[1, 2^K - 1]];
S1 = appW[u, Winit];
Wmid = iterW[q0, S1];
S0 = appW[u, Wmid];
Print["EraseZero K=10: Winit==Wmid? ", Winit == Wmid, " S1==S0? ", S1 == S0];
whiteCols = Table[Union[BitGet[#, 0] & /@ iterW[i, S0]], {i, 0, q0}];
Print["S0 whiteCols lengths: ", Length /@ whiteCols, " values: ", Take[whiteCols, 6]];
Print["u[2]=0 col1 on S0nz: ", Union[BitGet[#, 0] & /@ appW[{1}, Wmid]]];
Print["u[4]=0 col1 on S0nz: ", Union[BitGet[#, 0] & /@ appW[{1, 0, 1}, Wmid]]];

(* 3. Check 0-tube for 10101 *)
W0 = iterW[q0 - b, {0}];
bwdU = preW[u, {0}];
bwdB = iterPreW[b, bwdU];
Print["0-tube: |W0|=", Length[W0], " |bwdU|=", Length[bwdU], " bwdB==", bwdB];
tubeWhiteCols = Table[Union[BitGet[#, 0] & /@ Intersection[W0, iterPreW[i, bwdU]]], {i, 0, b}];
Print["0-tube white step cols: ", tubeWhiteCols];
Print["0-tube u[2]=0 col1: ", Union[BitGet[#, 0] & /@ Intersection[appW[{1}, W0], preW[{0, 1, 0, 1}, {0}]]]];
Print["0-tube u[4]=0 col1: ", Union[BitGet[#, 0] & /@ Intersection[appW[{1, 0, 1}, W0], preW[{0, 1}, {0}]]]];
