#!/usr/bin/env wolframscript
(* ::Package:: *)

(* 3-branch exact preimage: (xkInit, orTop) in {(0,0), (0,1), (1,1)} *)
preStep3[K_, c_, y_] := Module[{res = {}, x, curXk, curOr, xkm1},
  Do[
    curXk = pair[[1]];
    curOr = pair[[2]];
    x = curXk * 2^(K - 1);
    (* k = K - 1 step uses curOr = curXk OR xK *)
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

u10101 = {1, 0, 1, 0, 1};
wFull = Join[Table[0, {25}], u10101]; (* length 30 *)

K = 19;
curTree = {0};
totalRawNodes = 0;
Do[
  c = wFull[[step]];
  curTree = Flatten[preStep3[K, c, #] & /@ curTree];
  totalRawNodes += Length[curTree];
  Print["step ", 31 - step, " (c=", c, "): |curTree| (NO DEDUP!) = ", Length[curTree], " (|Union| = ", Length[Union[curTree]], ")"];
  , {step, 30, 1, -1}
];
Print["Total raw nodes WITHOUT ANY DEDUP across all 30 steps: ", totalRawNodes];
