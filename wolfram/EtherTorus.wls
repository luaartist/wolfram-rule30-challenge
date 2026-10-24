(* EtherTorus.wls - the bi-infinite ether crystal as a closed torus test.
   For 0011: spatial period 7 (1s at x = 2 mod 7 at t=0), temporal period 4.
   For 01:   spatial period 7 (1s at x = 6 mod 7 at t=0), temporal period 2.
   Test: rows periodic in space (7) and time, rule holds with wraparound. *)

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

T = 28;
p4c = Table[{0, 0, 1, 1}[[Mod[t, 4] + 1]], {t, 0, T}];
p2c = Table[Mod[t, 2], {t, 0, T}];

Print["=== 0011 with FULL crystal seed (left forced + right 1s at 2,9 mod 7) ==="];
r4 = ConstantArray[0, 14]; r4[[2]] = 1; r4[[9]] = 1;
g4 = buildGrid[p4c, r4];
Print["t=0 row x=-16..9:  ", Table[rowAt[g4, T, 0, x], {x, -16, 9}]];
Print["t=1 row x=-16..9:  ", Table[rowAt[g4, T, 1, x], {x, -16, 9}]];
Print["t=2 row x=-16..9:  ", Table[rowAt[g4, T, 2, x], {x, -16, 9}]];
Print["t=3 row x=-16..9:  ", Table[rowAt[g4, T, 3, x], {x, -16, 9}]];
Print["t=4 row x=-16..9:  ", Table[rowAt[g4, T, 4, x], {x, -16, 9}]];
sp4 = And @@ Table[
    And @@ Table[rowAt[g4, T, t, x] == rowAt[g4, T, t, x + 7], {x, -9, -3}],
    {t, 0, 3}];
tp4 = And @@ Table[
    And @@ Table[rowAt[g4, T, t + 4, x] == rowAt[g4, T, t, x], {x, -9, -3}],
    {t, 0, 0}];
Print["spatial period 7 (interior, t=0..3): ", sp4];
Print["temporal period 4 (interior): ", tp4];
tor4 = Table[Table[rowAt[g4, T, t, x], {x, -5, 1}], {t, 0, 3}];
Print["7x4 torus block (x=-5..1, t=0..3): ", tor4];
ruleQ[p_, q_, r_] := BitXor[p, BitOr[q, r]];
ok4 = And @@ Flatten[Table[
     Module[{x = Mod[x0, 7], t = Mod[t0, 4], L, C, R},
      L = tor4[[t + 1, Mod[x - 1, 7] + 1]];
      C = tor4[[t + 1, Mod[x, 7] + 1]];
      R = tor4[[t + 1, Mod[x + 1, 7] + 1]];
      tor4[[Mod[t + 1, 4] + 1, Mod[x, 7] + 1]] == ruleQ[L, C, R]],
     {t0, 0, 3}, {x0, 0, 6}]];
Print["RULE HOLDS ON 7x4 TORUS: ", ok4];
Print["center column of torus (x=0): ", Table[tor4[[t + 1, 7]], {t, 0, 3}], " (expect 0,0,1,1)"];

Print[""];
Print["=== 01 with FULL crystal seed (1s at 6 mod 7) ==="];
r2 = ConstantArray[0, 15]; r2[[6]] = 1; r2[[13]] = 1;
g2 = buildGrid[p2c, r2];
sp2 = And @@ Table[
    And @@ Table[rowAt[g2, T, t, x] == rowAt[g2, T, t, x + 7], {x, -10, -4}],
    {t, 0, 1}];
tp2 = And @@ Table[
    And @@ Table[rowAt[g2, T, t + 2, x] == rowAt[g2, T, t, x], {x, -10, -4}],
    {t, 0, 0}];
Print["t=0 row x=-16..10: ", Table[rowAt[g2, T, 0, x], {x, -16, 10}]];
Print["t=1 row x=-16..10: ", Table[rowAt[g2, T, 1, x], {x, -16, 10}]];
Print["spatial period 7 (t=0..1): ", sp2];
Print["temporal period 2: ", tp2];
tor2 = Table[Table[rowAt[g2, T, t, x], {x, -6, 0}], {t, 0, 1}];
Print["7x2 torus block (x=-6..0, t=0..1): ", tor2];
ok2 = And @@ Flatten[Table[
     Module[{x = Mod[x0, 7], t = Mod[t0, 2], L, C, R},
      L = tor2[[t + 1, Mod[x - 1, 7] + 1]];
      C = tor2[[t + 1, Mod[x, 7] + 1]];
      R = tor2[[t + 1, Mod[x + 1, 7] + 1]];
      tor2[[Mod[t + 1, 2] + 1, Mod[x, 7] + 1]] == ruleQ[L, C, R]],
     {t0, 0, 1}, {x0, 0, 6}]];
Print["RULE HOLDS ON 7x2 TORUS: ", ok2];
Print["center column of torus (x=0): ", Table[tor2[[t + 1, 7]], {t, 0, 1}], " (expect 0,1)"];