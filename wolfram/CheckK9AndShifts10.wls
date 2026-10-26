rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[Kv_, a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == Kv, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, Kv - 1}]; res];
img[Kv_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[Kv, a, 0, s]]; res = BitSet[res, step[Kv, a, 1, s]]], {s, 0, 2^Kv - 1}]; res];
applyWord[Kv_, u_, S_] := Fold[img[Kv, #2, #1] &, S, u];
iterWhite[Kv_, q_, S_] := Nest[img[Kv, 0, #] &, S, q];
colConstAny[Kv_, S_] := Module[{has0 = False, has1 = False},
  Do[If[BitGet[S, s] == 1, If[BitGet[s, 0] == 0, has0 = True, has1 = True]], {s, 0, 2^Kv - 1}];
  !(has0 && has1)];

suffixes = {{1},{1,1},{1,0,1},{1,1,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,0,1},{1,0,1,1,1},{1,1,0,0,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,0,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,0,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,0,1},{1,1,1,1,1,1}};

Winit9 = iterWhite[9, 29, 2^9 - 2];
Print["K=9 Winit fixed: ", img[9, 0, Winit9] == Winit9];
Do[
  S0 = applyWord[9, u, Winit9];
  okRet = (iterWhite[9, 29, S0] == Winit9);
  okW = AllTrue[Range[0, 29], colConstAny[9, iterWhite[9, #, S0]] &];
  okU = AllTrue[Range[0, Length[u] - 1], (u[[# + 1]] == 1 || colConstAny[9, applyWord[9, Take[u, #], Winit9]]) &];
  If[!(okRet && okW && okU), Print["FAIL K=9: ", u, " -> ", {okRet, okW, okU}]],
  {u, suffixes}];

Winit10 = iterWhite[10, 31, 2^10 - 2];
Print["K=10 q0=31 Winit==Winit36: ", Winit10 == iterWhite[10, 36, 2^10 - 2]];
ChairBase10 = Sum[2^(128*k), {k, {0,1,2,3,5,6,7}}];
shifts10 = Table[
  S0 = applyWord[10, u, Winit10];
  sh = SelectFirst[Range[0, 127], BitShiftLeft[ChairBase10, #] == S0 &];
  sh,
  {u, suffixes}];
Print["K=10 shifts for 32 suffixes: ", shifts10];
