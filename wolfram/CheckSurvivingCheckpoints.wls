#!/usr/bin/env wolframscript
(* ::Package:: *)

preStep3[K_, c_, y_] := Module[{res = {}, x, curXk, curOr, xkm1},
  Do[
    curXk = pair[[1]];
    curOr = pair[[2]];
    x = curXk * 2^(K - 1);
    xkm1 = BitXor[BitGet[y, K - 1], curOr];
    x += xkm1 * 2^(K - 2);
    For[k = K - 2, k >= 1, k--,
      curOr = BitOr[xkm1, curXk];
      curXk = xkm1;
      xkm1 = BitXor[BitGet[y, k], curOr];
      x += xkm1 * 2^(k - 1);
    ];
    curOr = BitOr[xkm1, curXk];
    If[c == BitXor[BitGet[y, 0], curOr],
      AppendTo[res, x];
    ];
    , {pair, {{0, 0}, {0, 1}, {1, 1}}}
  ];
  res
];

K = 19;
u10101 = {1, 0, 1, 0, 1};
s0 = Fold[Function[{S, c}, Union @@ (preStep3[K, c, #] & /@ S)], {0}, Reverse[u10101]];

(* Compute layers L[0..25] of white steps from s0 *)
L = NestList[Function[S, Union @@ (preStep3[K, 0, #] & /@ S)], s0, 25];

(* A state x in L[[s+1]] survives k more steps iff Nest[preStep, {x}, k] != {} *)
survives[x_, k_] := (Nest[Function[S, Union @@ (preStep3[K, 0, #] & /@ S)], {x}, k] =!= {});

For[s = 0, s <= 24, s++,
  surv5 = Select[L[[s + 1]], survives[#, 5] &];
  Print["white step ", s, ": |L| = ", Length[L[[s + 1]]],
        ", survives 5 more steps: ", Length[surv5],
        ", survives 8 more steps: ", Length[Select[L[[s + 1]], survives[#, 8] &]]];
];
