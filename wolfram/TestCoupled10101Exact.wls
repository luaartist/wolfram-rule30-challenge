#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

(* ZBL left-strip step: bit k (0 <= k < L) is col -(k+1), so bit 0 is col -1, bit k+1 is col -(k+2) (left neighbor!),
   and bit k-1 is col -k (right neighbor, which for k=0 is effective boundary 0!). *)
stepCellZBL[x_, k_] := BitXor[BitGet[x, k + 1], BitOr[BitGet[x, k], If[k == 0, 0, BitGet[x, k - 1]]]];
stepRowZBL[L_, x_] := Sum[stepCellZBL[x, k] * 2^k, {k, 0, L - 1}];

u10101 = {1, 0, 1, 0, 1};

Print["=== 1. Right-Strip Evolution of {0} and FullSet under 0^q ++ 10101 ==="];
For[K = 6, K <= 11, K++,
  Module[{imgW, imgB, appC, appW, iterW, q0 = 3 * K + 6, WinitNz, from0, afterWfrom0},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    WinitNz = iterW[q0, Range[1, 2^K - 1]];
    from0 = appW[u10101, {0}];
    afterWfrom0 = iterW[q0, from0];
    Print["K=", K, ": |WinitNz|=", Length[WinitNz],
      " | appW[10101, {0}] = ", from0,
      " | iterW[q0, appW[10101, {0}]] has 0? ", MemberQ[afterWfrom0, 0],
      " | size=", Length[afterWfrom0],
      " | col1 bits=", Union[BitGet[#, 0] & /@ afterWfrom0]];
  ]
];

Print["\n=== 2. Coupled Left (ZBL width L) + Right (width K) in Case 2 (r=0 vacuum tube) ==="];
(* Wait: in Case 2, the right-strip state at the END of 0^q (just before 10101) is r = 0!
   Wait: as the user pointed out:
   To end at r = 0 after 0^q, the right-strip trajectory through 0^q must stay at r = 0 for the first q - b steps
   (where b <= K), so col +1 (bit 0 of r) is 0 for at least q - K steps!
   And since center(t) = 0 and center(t+1) = 0 during the first q - 1 steps of 0^q,
   cell t (-1) = center(t+1) xor (center(t) || cell t 1) = cell t 1 = 0!
   WAIT A SECOND!
   Look at the Left Handle (ZBL):
   In ZBL, cell (t+1) (-1) = cell t (-2) xor cell t (-1).
   If cell t (-1) = 0 for N consecutive steps (t = t0 .. t0 + N - 1), what does that force in ZBL?!
   Let's check in ZBL!
   If cell t (-1) = 0 and cell (t+1) (-1) = 0, then cell t (-2) = cell (t+1) (-1) xor cell t (-1) = 0!
   By induction (zrow_inv / zero_run_local in Rule30ZeroBoundary.lean):
   If Col -1 is 0 for N consecutive steps in ZBL, then at time t0, Col -1, Col -2, ..., Col -N are ALL ZERO (0)!
   AND because the boundary at Col 0 in ZBL is ALSO 0 forever (for all t >= T!),
   once Col -1 .. Col -N are 0 at time t0, how does the 0-region in ZBL evolve forward in time?! *)

For[L = 4, L <= 8, L++,
  Module[{imgZBL, appZBL, S},
    imgZBL = Table[Union[{stepRowZBL[L, x], stepRowZBL[L, x + 2^L]}], {x, 0, 2^L - 1}];
    (* Filter states where col -1 (bit 0) is 0 at step j *)
    stepZBLWithCol1[bit_, set_] := Select[
      If[set === {}, {}, Union @@ (imgZBL[[# + 1]] & /@ set)],
      BitGet[#, 0] == bit &
    ];
    (* Suppose Col -1 is 0 for L steps, and then we reach phase q-1 (1 step) and phase q (where Col -1 MUST be 1!) *)
    S = Select[Range[0, 2^L - 1], BitGet[#, 0] == 0 &];
    S = Nest[stepZBLWithCol1[0, #] &, S, L + 2];
    Print["L=", L, ": ZBL states surviving ", L + 3, " consecutive steps of (Col -1 == 0): ", S];
  ]
];
