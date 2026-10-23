#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

For[K = 8, K <= 15, K++,
  Module[{imgW, appW0, q0 = 2*K + 16, win},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    appW0[S_] := Union @@ (imgW[[# + 1]] & /@ S);
    win = Complement[Nest[appW0, Range[0, 2^K - 1], q0], {0}];
    Print["K = ", K, ": |W_init_nz(K)| = ", Length[win], " | binary: ", IntegerString[#, 2, K] & /@ Take[win, UpTo[8]]];
  ];
];
