#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

For[K = 8, K <= 11, K++,
  Module[{imgW, imgB, appC, appW, iterW, q0 = 3 * K + 6, Wfrom0, s0, bValid = {}},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    Wfrom0 = iterW[q0, {0}];
    s0 = Select[Wfrom0, MemberQ[appW[u10101, {#}], 0] &];
    (* Remember how zeroSplitFamilyCert / tubeSplitFamilyCert works!
       In Case 2, the trajectory starts at 0 at phase 0, stays at 0 for q - b steps,
       then at step q - b + 1 jumps to 2^(K-1), and takes b - 1 white steps to land in s0 at phase q!
       Wait: if b > q0, it would have >= q0 white steps from 2^(K-1) <= eraseZero(fullSet K),
       so it would land in WinitNz!
       Wait: DOES WinitNz intersect s0?! *)
    WinitNz = iterW[q0, Range[1, 2^K - 1]];
    Print["K = ", K, ": s0 = ", s0, " | WinitNz = ", WinitNz,
      " | Intersection[s0, WinitNz] = ", Intersection[s0, WinitNz]];
    For[b = 1, b <= q0, b++,
      Module[{reachAtEnd = iterW[b - 1, {2^(K - 1)}]},
        If[IntersectingQ[reachAtEnd, s0],
          AppendTo[bValid, b];
        ];
      ];
    ];
    Print["   Valid breakout lengths b in 1..", q0, " reaching s0: ", bValid];
    (* For each valid b, check if the backward-filtered tube from {2^(K-1)} to s0 in b-1 steps locks col 1 at EVERY step! *)
    Do[
      Module[{fSets, bSets, tubeSets, col1Locked},
        fSets = NestList[appC[0, #] &, {2^(K - 1)}, b - 1];
        bSets = Table[{}, {b}];
        bSets[[b]] = Intersection[fSets[[b]], s0];
        For[j = b - 1, j >= 1, j--,
          bSets[[j]] = Select[fSets[[j]], IntersectingQ[imgW[[# + 1]], bSets[[j + 1]]] &];
        ];
        col1Locked = AllTrue[bSets, Length[Union[BitGet[#, 0] & /@ #]] == 1 &];
        Print["     b = ", b, ": tube sizes = ", Length /@ bSets, " | col 1 locked at every step? ", col1Locked];
      ],
      {b, bValid}
    ];
  ];
];
