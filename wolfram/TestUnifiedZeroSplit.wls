K = 8; q0 = 25; b = 11;
rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[Kv_, a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[
    p = If[k == 0, a, BitGet[r, k - 1]];
    q = BitGet[r, k];
    rv = If[k + 1 == Kv, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]],
    {k, 0, Kv - 1}];
  res];
img[Kv_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1,
    res = BitSet[res, step[Kv, a, 0, s]];
    res = BitSet[res, step[Kv, a, 1, s]]], {s, 0, 2^Kv - 1}];
  res];
pre[Kv_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, step[Kv, a, 0, n]] == 1 || BitGet[S, step[Kv, a, 1, n]] == 1,
    res = BitSet[res, n]], {n, 0, 2^Kv - 1}];
  res];
applyWord[Kv_, u_, S_] := Fold[img[Kv, #2, #1] &, S, u];
preWord[Kv_, u_, S_] := Fold[pre[Kv, #2, #1] &, S, Reverse[u]];
iterWhite[Kv_, q_, S_] := Nest[img[Kv, 0, #] &, S, q];
iterPreWhite[Kv_, q_, S_] := Nest[pre[Kv, 0, #] &, S, q];
colConstAny[Kv_, S_] := Module[{has0 = False, has1 = False},
  Do[If[BitGet[S, s] == 1, If[BitGet[s, 0] == 0, has0 = True, has1 = True]], {s, 0, 2^Kv - 1}];
  !(has0 && has1)];

suffixes32 = {{1},{1,1},{1,0,1},{1,1,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,0,1},{1,0,1,1,1},{1,1,0,0,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,0,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,0,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,0,1},{1,1,1,1,1,1}};

checkUnified[Kv_, q0v_, bv_, u_] := Module[{Winit, W0, S0, bwdU, p1, okPre, okU},
  Winit = iterWhite[Kv, q0v, 2^(Kv + 1) - 2]; (* eraseZero(fullSet K) = 2^K - 2 *)
  Winit = iterWhite[Kv, q0v, 2^Kv - 2];
  W0 = iterWhite[Kv, q0v - bv, 1];
  S0 = applyWord[Kv, u, Winit];
  bwdU = preWord[Kv, u, 1];
  p1 = iterPreWhite[Kv, bv, bwdU];
  okPre = AllTrue[Range[0, bv], colConstAny[Kv, BitAnd[W0, iterPreWhite[Kv, #, bwdU]]] &];
  okU = AllTrue[Range[0, Length[u] - 1], (u[[# + 1]] == 1 || colConstAny[Kv, BitAnd[applyWord[Kv, Take[u, #], W0], preWord[Kv, Drop[u, #], 1]]]) &];
  {p1 <= 1, okPre, okU, iterWhite[Kv, q0v, S0] == Winit}
];

Print["=== K=8, q0=25, b=11 ==="];
Do[
  res = checkUnified[8, 25, 11, u];
  If[!AllTrue[res, TrueQ], Print["FAIL K=8: ", u, " -> ", res]],
  {u, suffixes32}];

Print["=== K=10, q0=36, b=17 ==="];
Do[
  res = checkUnified[10, 36, 17, u];
  If[!AllTrue[res, TrueQ], Print["FAIL K=10: ", u, " -> ", res]],
  {u, suffixes32}];
