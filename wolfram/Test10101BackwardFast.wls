#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Fast exact preimage of a set of states S under stepC(K, c) using left-permutivity:
   x_{k-1} = y_k XOR (x_k OR x_{k+1}) for k = K-1 down to 0, where x_{-1} = c *)
preStepC[K_, c_, y_] := Module[{res = {}, x, xk, xkp1, xkm1, valid},
  Do[
    x = xk * 2^(K - 1);
    xkp1 = xK;
    For[k = K - 1, k >= 1, k--,
      xkm1 = BitXor[BitGet[y, k], BitOr[xk, xkp1]];
      x += xkm1 * 2^(k - 1);
      xkp1 = xk;
      xk = xkm1;
    ];
    (* Check k = 0: c == y_0 XOR (x_0 OR x_1) *)
    If[c == BitXor[BitGet[y, 0], BitOr[xk, xkp1]],
      AppendTo[res, x];
    ];
    , {xK, 0, 1}, {xkInit, 0, 1} /. xkInit :> (xk = xkInit)
  ];
  res
];

(* Wait: in Do loop above, xk gets overwritten during inner For loop! Fix that: *)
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

For[K = 10, K <= 22, K++,
  Module[{s0, cur, validM = {}},
    s0 = preWord[K, u10101, {0}];
    cur = s0;
    (* If we go backwards b - 1 steps of c = 0 from s0, is 2^(K-1) in cur? *)
    (* b = K + m, so b - 1 = K + m - 1 steps of c = 0 *)
    For[step = 0, step <= K + 16, step++,
      If[MemberQ[cur, 2^(K - 1)],
        AppendTo[validM, (step + 1) - K];
      ];
      cur = preSetC[K, 0, cur];
    ];
    Print["K = ", K, " (|s0| = ", Length[s0], "): valid m = b - K: ", validM];
  ];
];
