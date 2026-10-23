#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

For[K = 10, K <= 14, K++,
  Module[{imgW, imgB, appC, appW, iterW, validM = {}},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    (* b = K + m, where m in -K .. 16 *)
    For[m = -2, m <= 16, m++,
      Module[{b = K + m, afterWhite, after10101},
        If[b >= 1,
          afterWhite = iterW[b - 1, {2^(K - 1)}];
          after10101 = appW[u10101, afterWhite];
          If[MemberQ[after10101, 0],
            AppendTo[validM, m];
          ];
        ];
      ];
    ];
    Print["K = ", K, ": valid m = b - K reaching r'=0 after 10101: ", validM];
  ];
];
