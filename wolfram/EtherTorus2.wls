(* EtherTorus2.wls - 01 ether: test temporal period 4, extract 7x4 torus *)
buildGrid[c_List, rInit_List] := Module[
  {T = Length[c] - 1, g, i, t},
  g = ConstantArray[0, {T + 1, 2 T + 2}];
  Do[If[i <= Length[rInit], g[[1, T + 1 + i]] = rInit[[i]]], {i, 1, T}];
  Do[g[[t + 1, T + 1]] = c[[t + 1]], {t, 0, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t, T + i]], BitOr[g[[t, T + 1 + i]], g[[t, T + 2 + i]]]],
      {i, 1, T - t}], {t, 1, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t + 2, T + 2 + i]],
        BitOr[g[[t + 1, T + 2 + i]], g[[t + 1, T + 3 + i]]]],
      {t, 0, T + i}], {i, -1, -T, -1}];
  g];
rowAt[g_, T_, t_, x_] := g[[t + 1, T + 1 + x]];
ruleQ[p_, q_, r_] := BitXor[p, BitOr[q, r]];

T = 28;
p2c = Table[Mod[t, 2], {t, 0, T}];
r2 = ConstantArray[0, 15]; r2[[6]] = 1; r2[[13]] = 1;
g2 = buildGrid[p2c, r2];

tp4 = And @@ Table[
    And @@ Table[rowAt[g2, T, t + 4, x] == rowAt[g2, T, t, x], {x, -10, -4}],
    {t, 0, 0}];
Print["temporal period 4 for 01 ether: ", tp4];
Print["t=0..5 rows x=-13..6:"];
Do[Print["t=", t, ": ", Table[rowAt[g2, T, t, x], {x, -13, 6}]], {t, 0, 5}];

tor = Table[Table[rowAt[g2, T, t, x], {x, -6, 0}], {t, 0, 3}];
Print["7x4 torus block (x=-6..0): ", tor];
ok = And @@ Flatten[Table[
     Module[{x = Mod[x0, 7], t = Mod[t0, 4], L, C, R},
      L = tor[[t + 1, Mod[x - 1, 7] + 1]];
      C = tor[[t + 1, Mod[x, 7] + 1]];
      R = tor[[t + 1, Mod[x + 1, 7] + 1]];
      tor[[Mod[t + 1, 4] + 1, Mod[x, 7] + 1]] == ruleQ[L, C, R]],
     {t0, 0, 3}, {x0, 0, 6}]];
Print["RULE HOLDS ON 7x4 TORUS (01): ", ok];
Print["center column (x=0, col 7): ", Table[tor[[t + 1, 7]], {t, 0, 3}], " (expect 0,1,0,1)"];