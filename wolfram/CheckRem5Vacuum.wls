rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[Kv_, a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == Kv, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, Kv - 1}]; res];
reconstruct[Kv_, y_, rkTop_, z_] := Module[{r = 0, rk = rkTop, rkp1 = z, prev},
  r = BitOr[r, BitShiftLeft[rk, Kv - 1]];
  Do[
    prev = BitXor[BitGet[y, k], BitOr[rk, rkp1]];
    If[prev == 1, r = BitSet[r, k - 1]];
    rkp1 = rk; rk = prev,
    {k, Kv - 1, 1, -1}];
  r];
preds1[Kv_, a_, y_] := Select[
  DeleteDuplicates[Flatten[Table[reconstruct[Kv, y, rk, z], {rk, 0, 1}, {z, 0, 1}]]],
  (step[Kv, a, 0, #] == y || step[Kv, a, 1, #] == y) &];
predsSet[Kv_, a_, S_] := DeleteDuplicates[Flatten[preds1[Kv, a, #] & /@ S]];
predsWord[Kv_, u_, S_] := Fold[predsSet[Kv, #2, #1] &, S, Reverse[u]];

rem5 = {{1,1,1}, {1,0,0,0,1}, {1,0,0,0,0,1}, {1,1,0,0,0,1}, {1,1,1,1,0,1}};
Do[
  Do[
    S = predsWord[Kv, u, {0}];
    S25 = Nest[predsSet[Kv, 0, #] &, S, 25];
    Print["K=", Kv, " u=", u, " |preds(u,0)|=", Length[S], " after 25 white: ", S25],
    {u, rem5}],
  {Kv, 8, 20}];
