#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

stepCellZBL[x_, k_] := BitXor[BitGet[x, k + 1], BitOr[BitGet[x, k], If[k == 0, 0, BitGet[x, k - 1]]]];
stepRowZBL[L_, x_] := Sum[stepCellZBL[x, k] * 2^k, {k, 0, L - 1}];

(* Compatibility at step t with center(t)=cCurr, center(t+1)=cNext:
   col -1 (BitGet[l, 0]) == BitXor[cNext, BitOr[cCurr, col +1 (BitGet[r, 0])]] *)
compat[cCurr_, cNext_, l_, r_] := BitGet[l, 0] == BitXor[cNext, BitOr[cCurr, BitGet[r, 0]]];

Print["=== Testing if ANY joint state (l, r) can reach (l=0, r=0) after 10101 (or b white steps + 10101) ==="];

For[L = 2, L <= 7, L++,
  For[K = 2, K <= 7, K++,
    If[L + K <= 11,
      Module[{imgW, imgB, imgZBL, stepJ, S, reach00After10101},
        imgW = Table[Union[{stepRow[K, 0, r], stepRow[K, 0, r + 2^K]}], {r, 0, 2^K - 1}];
        imgB = Table[Union[{stepRow[K, 1, r], stepRow[K, 1, r + 2^K]}], {r, 0, 2^K - 1}];
        imgZBL = Table[Union[{stepRowZBL[L, l], stepRowZBL[L, l + 2^L]}], {l, 0, 2^L - 1}];

        (* Advance a set of pairs {l, r} under (cCurr, cNext) *)
        stepJ[cCurr_, cNext_, pairs_] := Module[{valid},
          valid = Select[pairs, compat[cCurr, cNext, #[[1]], #[[2]]] &];
          Union @@ (Flatten[Outer[List, imgZBL[[#[[1]] + 1]], If[cCurr == 1, imgB, imgW][[#[[2]] + 1]], 1], 1] & /@ valid)
        ];

        (* Start from ALL 2^(L+K) pairs at phase q-1 (the last 0 before 10101):
           The 6 transitions from phase q-1 to phase 0 of next period are:
           (0,1) [phase q-1], (1,0) [phase q], (0,1) [phase q+1], (1,0) [phase q+2], (0,1) [phase q+3], (1,0) [phase q+4] *)
        S = Flatten[Table[{l, r}, {l, 0, 2^L - 1}, {r, 0, 2^K - 1}], 1];
        S = Fold[stepJ[#2[[1]], #2[[2]], #1] &, S, {{0, 1}, {1, 0}, {0, 1}, {1, 0}, {0, 1}, {1, 0}}];
        reach00After10101 = MemberQ[S, {0, 0}];
        (* Also check which {0, r} states are in S (where l = 0, forced by L consecutive 0s of Col -1 in next period!) *)
        Module[{l0States = Select[S, #[[1]] == 0 &]},
          Print["(L=", L, ", K=", K, "): |S after 10101|=", Length[S],
            " | {0,0} reachable? ", reach00After10101,
            " | # of {l=0, r} states: ", Length[l0States],
            " (r values with l=0: ", #[[2]] & /@ l0States, ")"];
        ];
      ];
    ];
  ];
];
