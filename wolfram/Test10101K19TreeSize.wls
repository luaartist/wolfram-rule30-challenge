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
  res
];

u10101 = {1, 0, 1, 0, 1};
wFull = Join[Table[0, {25}], u10101]; (* length 30 *)

K = 19;
curDedup = {0};
curTreeCount = 1;
totalDedup = 0;
totalTree = 0;
Do[
  c = wFull[[step]];
  nextList = Flatten[preStepCExact[K, c, #] & /@ curDedup];
  curTreeCount = Total[Length[preStepCExact[K, c, #]] & /@ curDedup];
  curDedup = Union[nextList];
  totalDedup += Length[curDedup];
  Print["step ", 31 - step, " (c=", c, "): |curDedup| = ", Length[curDedup], " (raw expansion = ", Length[nextList], ")"];
  , {step, 30, 1, -1}
];
Print["Total sum of |curDedup| across all 30 steps: ", totalDedup];
