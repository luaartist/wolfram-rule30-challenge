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
wFull = Join[Table[0, {25}], u10101];

(* Suppose we checkpoint at step 15 (after 10 zeros + 10101): |Union| = 279 *)
s15 = Fold[Union @@ (preStep3[K, #2, #] & /@ #1) &, {0}, Reverse[Drop[wFull, 15]]];
Print["|s15| = ", Length[s15]];

(* Count raw DFS nodes from s15 for the remaining 15 zeros *)
cur = s15;
total2 = 0;
Do[
  cur = Flatten[preStep3[K, 0, #] & /@ cur];
  total2 += Length[cur];
  , {15}
];
Print["Raw DFS nodes in first 15 steps from {0}: ",
  Module[{c = {0}, t = 0}, Do[c = Flatten[preStep3[K, wFull[[i]], #] & /@ c]; t += Length[c], {i, 30, 16, -1}]; t]];
Print["Raw DFS nodes in last 15 steps from s15: ", total2, " (final len = ", Length[cur], ")"];
