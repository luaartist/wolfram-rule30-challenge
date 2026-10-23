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

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
fwdStepC[K_, c_, S_] := If[S === {}, {}, Union @@ (Table[{stepRow[K, c, x], stepRow[K, c, x + 2^K]}, {x, S}])];
fwdWord[K_, w_, S_] := Fold[fwdStepC[K, #2, #1] &, S, w];

colConstAny[S_] := (Length[Union[BitAnd[#, 1] & /@ S]] <= 1);

u10101 = {1, 0, 1, 0, 1};

For[K = 14, K <= 19, K++,
  Module[{bwdU, cur, b = 0, W0, allConstBwd = True, allConstU = True},
    bwdU = preWord[K, u10101, {0}];
    cur = bwdU;
    (* Find b such that cur == {0} or {} *)
    While[cur =!= {0} && cur =!= {} && b <= 40,
      cur = preSetC[K, 0, cur];
      b++;
    ];
    (* Compute W0 = iterWhite (K + 20) {0} *)
    W0 = Nest[fwdStepC[K, 0, #] &, {0}, K + 18];
    (* Check allPreWhiteStepsConst K W0 b bwdU *)
    cur = bwdU;
    For[m = 0, m <= b, m++,
      If[!colConstAny[Intersection[W0, cur]],
        allConstBwd = False;
        Print["  K = ", K, " fails colConstAny at m = ", m, " bits0 = ", Union[BitAnd[#, 1] & /@ Intersection[W0, cur]]];
      ];
      cur = preSetC[K, 0, cur];
    ];
    For[j = 0, j < 5, j++,
      If[u10101[[j + 1]] == 0,
        If[!colConstAny[Intersection[fwdWord[K, Take[u10101, j], W0], preWord[K, Drop[u10101, j], {0}]]],
          allConstU = False;
          Print["  K = ", K, " fails u phase j = ", j];
        ];
      ];
    ];
    Print["K = ", K, ": b = ", b, ", final bwd = ", cur, ", |W0| = ", Length[W0],
          ", allPreWhiteStepsConst = ", allConstBwd, ", allUConst = ", allConstU];
  ];
];
