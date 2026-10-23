#!/usr/bin/env wolframscript
(* ::Package:: *)

preStep4[K_, c_, y_] := Module[{res = {}, x, curXk, curXkp1, xkm1},
  Do[
    curXk = xkInit;
    curXkp1 = xK;
    x = curXk * 2^(K - 1);
    For[k = K - 1, k >= 1, k--,
      xkm1 = BitXor[BitGet[y, k], BitOr[curXk, curXkp1]];
      x += xkm1 * 2^(k - 1);
      curXkp1 = curXk;
      curXk = xkm1;
    ];
    If[c == BitXor[BitGet[y, 0], BitOr[curXk, curXkp1]],
      AppendTo[res, x];
    ];
    , {xK, 0, 1}, {xkInit, 0, 1}
  ];
  Union[res]
];

K = 19;
u10101 = {1, 0, 1, 0, 1};
s0 = Fold[Function[{S, c}, Union @@ (preStep4[K, c, #] & /@ S)], {0}, Reverse[u10101]];
L = NestList[Function[S, Union @@ (preStep4[K, 0, #] & /@ S)], s0, 25];
survives[x_, k_] := (Nest[Function[S, Union @@ (preStep4[K, 0, #] & /@ S)], {x}, k] =!= {});

c0 = Select[L[[1]], survives[#, 5] &];
c5 = Select[L[[6]], survives[#, 5] &];
c10 = Select[L[[11]], survives[#, 5] &];
c15 = Select[L[[16]], survives[#, 5] &];

Print["c0 (len ", Length[c0], "): ", c0];
Print["c5 (len ", Length[c5], "): ", c5];
Print["c10 (len ", Length[c10], "): ", c10];
Print["c15 (len ", Length[c15], "): ", c15];
