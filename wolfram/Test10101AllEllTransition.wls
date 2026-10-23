#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

Print["=================================================================="];
Print["  CHECKING ALL BREAKOUT STEPS m = q - ell IN 0..36 FOR 0^q ++ 10101"];
Print["=================================================================="];

(* Suppose at step q - b (for b in 0..36), the K-cell right strip leaves r = 0
   by becoming r = 2^(K-1) (a single 1 at col K, with cols 1..K-1 all 0).
   Wait: at the exact step when the first black cell enters col K (from col K+1),
   the K-cell strip state is 2^(K-1)!
   Then it undergoes b remaining white steps of 0^q, followed by 10101 (5 steps).
   Let's check for K = 10, 11, 12 what states in 0..2^K-1 are reachable at the start
   of the NEXT period for each b in 0..36! *)

For[K = 10, K <= 12, K++,
  Module[{imgW, imgB, appC, appW, iterW, bZeroReach = {}},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    For[b = 0, b <= 36, b++,
      Module[{startSet, afterWhite, after10101},
        (* If b == 0, the strip is STILL 0 at the end of 0^q!
           If b >= 1, the strip was 0 at step q - b, and at step q - b + 1 became {2^(K-1)},
           then underwent b - 1 white steps! *)
        afterWhite = If[b == 0, {0}, iterW[b - 1, {2^(K - 1)}]];
        after10101 = appW[u10101, afterWhite];
        If[MemberQ[after10101, 0],
          AppendTo[bZeroReach, b];
        ];
      ];
    ];
    Print["K = ", K, ": breakout steps b in 0..36 from r=0 that can reach r'=0 after 10101: ", bZeroReach];
    (* For those b that reach r'=0, which specific state at the end of 0^q reaches r'=0 after 10101? *)
    Do[
      Module[{afterWhite = If[b == 0, {0}, iterW[b - 1, {2^(K - 1)}]], pre0},
        pre0 = Select[afterWhite, MemberQ[appW[u10101, {#}], 0] &];
        Print["   b = ", b, " (m = b - K = ", b - K, "): states at end of 0^q reaching r'=0: ",
           IntegerString[#, 2, K] & /@ pre0];
      ],
      {b, bZeroReach}
    ];
  ];
];
