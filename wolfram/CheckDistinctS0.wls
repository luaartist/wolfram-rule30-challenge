K = 10; q0 = 36;
rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == K, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[a, 0, s]]; res = BitSet[res, step[a, 1, s]]], {s, 0, 2^K - 1}]; res];
applyWord[u_, S_] := Fold[img[#2, #1] &, S, u];
iterWhite[q_, S_] := Nest[img[0, #] &, S, q];
Winit = iterWhite[q0, 2^K - 2];
suffixes = {{1},{1,1},{1,0,1},{1,1,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,0,1},{1,0,1,1,1},{1,1,0,0,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,0,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,0,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,0,1},{1,1,1,1,1,1}};
S0s = Table[applyWord[u, Winit], {u, suffixes}];
uniq = DeleteDuplicates[S0s];
Print["Distinct S0 count: ", Length[uniq]];
Do[Print["Unique ", j, ": 0x", IntegerString[uniq[[j]], 16]], {j, 1, Length[uniq]}];
Do[Print[i, " ", suffixes[[i]], " -> idx ", FirstPosition[uniq, S0s[[i]]][[1]]], {i, 1, 32}];
