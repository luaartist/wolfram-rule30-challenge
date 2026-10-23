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

For[K = 14, K <= 19, K++,
  Module[{s0, cur, seen = <||>, step = 0, hit0 = {}, hit2K = {}},
    s0 = preWord[K, u10101, {0}];
    cur = s0;
    While[!KeyExistsQ[seen, cur] && step <= 100,
      seen[cur] = step;
      If[MemberQ[cur, 0], AppendTo[hit0, step]];
      If[MemberQ[cur, 2^(K - 1)], AppendTo[hit2K, step]];
      cur = preSetC[K, 0, cur];
      step++;
    ];
    Print["K = ", K, ": |s0| = ", Length[s0],
          ", loop at step ", step, " -> ", Lookup[seen, cur, "none"],
          ", |cur_final| = ", Length[cur],
          ", total states in backward closure = ", Length[Union @@ Keys[seen]],
          ", hit 0 at: ", hit0,
          ", hit 2^(K-1) at: ", hit2K, " (m = ", (hit2K + 1) - K, ")"];
  ];
];
