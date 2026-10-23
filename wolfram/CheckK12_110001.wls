(* ::Package:: *)
stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
K = 12; q0 = 42; b = 17; u = {1,1,0,0,0,1};
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
preW = Table[{}, {2^K}]; preB = Table[{}, {2^K}];
Do[Do[AppendTo[preW[[y + 1]], x], {y, imgW[[x + 1]]}]; Do[AppendTo[preB[[y + 1]], x], {y, imgB[[x + 1]]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
iterW[q_, S_] := Nest[appC[0, #] &, S, q];
preC[c_, S_] := Union @@ (If[c == 1, preB, preW][[# + 1]] & /@ S);
preWord[w_, S_] := Fold[preC[#2, #1] &, S, Reverse[w]];
iterPreW[q_, S_] := Nest[preC[0, #] &, S, q];
colConstAny[S_] := If[S === {}, True, Or @@ Table[Length[Union[BitGet[#, k] & /@ S]] <= 1, {k, 0, K - 1}]];

Winit = iterW[q0, Range[1, 2^K - 1]];
W0 = iterW[q0 - b, {0}];
S1 = appW[u, Winit];
Wmid = iterW[q0, S1];
S0 = appW[u, Wmid];
bwdU = preWord[u, {0}];

Print["fixW=", appC[0, Winit] == Winit];
Print["fixW0=", appC[0, W0] == W0];
Print["S1==S0: ", S1 == S0, " Wmid==Winit: ", Wmid == Winit];
Print["allWhiteStepsConst S0: ", And @@ Table[colConstAny[iterW[i, S0]], {i, 0, q0}]];
Print["u_all S0: ", And @@ Table[u[[j]] == 1 || colConstAny[appW[Take[u, j - 1], Wmid]], {j, 1, Length[u]}]];
Print["iterPreW b bwdU == {0}: ", iterPreW[b, bwdU] == {0}];
Print["allPreWhiteStepsConst: ", And @@ Table[colConstAny[Intersection[W0, iterPreW[i, bwdU]]], {i, 0, b}]];
Print["tailU: ", And @@ Table[u[[j]] == 1 || colConstAny[Intersection[appW[Take[u, j - 1], W0], preWord[Drop[u, j - 1], {0}]]], {j, 1, Length[u]}]];
Do[Print["tailU j=", j, " u[[j]]=", u[[j]], " const=", colConstAny[Intersection[appW[Take[u, j - 1], W0], preWord[Drop[u, j - 1], {0}]]], " states=", Intersection[appW[Take[u, j - 1], W0], preWord[Drop[u, j - 1], {0}]]], {j, 1, Length[u]}];
Do[If[!colConstAny[Intersection[W0, iterPreW[i, bwdU]]], Print["fail preWhite i=", i, " states=", Intersection[W0, iterPreW[i, bwdU]]]], {i, 0, b}];
