#!/usr/bin/env wolframscript
(* ::Package:: *)

preStepCExact[K_, c_, y_] := Module[{res = {}, x, curXk, curXkp1, xkm1},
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

preSetC[K_, c_, S_] := If[S === {}, {}, Union @@ (preStepCExact[K, c, #] & /@ S)];
preWord[K_, w_, S_] := Fold[preSetC[K, #2, #1] &, S, Reverse[w]];

u10101 = {1, 0, 1, 0, 1};
K = 19;
s0 = preWord[K, u10101, {0}];
Print["K = 19 |s0| = ", Length[s0]];
Do[
  cur = {x};
  steps = 0;
  While[cur =!= {} && steps <= 30,
    cur = preSetC[K, 0, cur];
    steps++;
  ];
  Print["State ", x, " (", Reverse[IntegerDigits[x, 2, K]], ") dies in ", steps, " backward white steps"];
  , {x, s0}
];
