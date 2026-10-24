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
survives5[Kv_, x_] := Length[Nest[predsSet[Kv, 0, #] &, {x}, 5]] > 0;

suffixes31 = {{1},{1,1},{1,0,1},{1,1,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,1,1},{1,1,0,0,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,0,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,0,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,0,1},{1,1,1,1,1,1}};

tot0 = 0; tot5 = 0; tot10 = 0;
Do[
  S0 = Select[predsWord[14, u, {0}], survives5[14, #] &];
  S5 = Select[Nest[predsSet[14, 0, #] &, S0, 5], survives5[14, #] &];
  S10 = Select[Nest[predsSet[14, 0, #] &, S5, 5], survives5[14, #] &];
  tot0 += Length[S0]; tot5 += Length[S5]; tot10 += Length[S10];
  If[Length[S0] > 0, Print[u, " -> c0(", Length[S0], ")=", Sort[S0], " c5(", Length[S5], ")=", Sort[S5], " c10(", Length[S10], ")=", Sort[S10]]],
  {u, suffixes31}];
Print["Total states across all 31 suffixes at K=14: c0=", tot0, " c5=", tot5, " c10=", tot10];
