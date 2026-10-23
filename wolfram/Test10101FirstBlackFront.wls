#!/usr/bin/env wolframscript
(* ::Package:: *)

Print["=================================================================="];
Print["  EXACT FIRST-BLACK FRONT ANALYSIS FOR 0^q ++ 10101 (Rule30BlackRuns style)"];
Print["=================================================================="];

rule30[a_, b_, c_] := BitXor[a, BitOr[b, c]];

(* Case B: At time a + q (right at the end of 0^q, just before 10101),
   suppose the first black cell is at column z + 1 (so cols 1..z are 0, col z+1 is 1,
   and cols z+2..z+6 are arbitrary bits b1..b5).
   Since 10101 has length 5, cols 1..3 at time a + q + 5 only depend on cols 1..8 at time a + q! *)

For[z = 1, z <= 8, z++,
  Module[{firstBlackNext = {}, col1234Next = {}},
    Do[
      Module[{row, cSeq = {1, 0, 1, 0, 1}},
        (* row at time a+q: cols 1..10 *)
        row = Table[
          Which[p <= z, 0, p == z + 1, 1, True, BitGet[tailMask, p - (z + 2)]],
          {p, 1, 10}
        ];
        Do[
          row = Table[
            rule30[If[p == 1, cSeq[[step]], row[[p - 1]]], row[[p]], row[[p + 1]]],
            {p, 1, Length[row] - 1}
          ],
          {step, 1, 5}
        ];
        (* Now row has cols 1..5 at time a + q + 5 (start of next period!) *)
        AppendTo[col1234Next, Take[row, 5]];
        AppendTo[firstBlackNext, FirstPosition[Take[row, 5], 1, {">5"}][[1]]];
      ],
      {tailMask, 0, 31}
    ];
    Print["z = ", z, " (first black at col ", z + 1, " at end of 0^q):"];
    Print["   Possible cols 1..5 at start of next period: ", Union[col1234Next]];
    Print["   First black col at start of next period:    ", Union[firstBlackNext]];
  ];
];

Print["\n--- Case A: First black cell at start of period is at col ell + 1 <= q ---"];
(* By front_moves, at time a + ell, col 1 becomes 1, and stays 1 for the remaining m = q - ell steps of 0^q!
   If m = q - ell >= 9, by nine_black (Lemma A in Rule30BlackRuns.lean), col 1 being 1 for 9 steps
   forces col 2 = 0, col 3 = 1 at the end of 9 steps!
   Even better: we already know that if ell <= q - 36, at time a + ell the 10-cell strip is non-zero
   and has >= 36 white steps left, so at time a + q it is in W_init_K10 (7 states), and after 10101
   it is in S0_K10_10101 = {64, 192, 320, 576, 704, 832, 960} (where col 7 is 1, so next period has ell <= 6!).
   What if q - 35 <= ell <= q (so m = q - ell is in 0..35)?
   Wait: at time a + ell, cols 1..ell+1 had first black at ell+1 at time a, so at time a + ell:
   col 1 is 1! What about for ANY m = q - ell in 0..35, starting from col 1 = 1 at time a + ell,
   running m white steps + 10101 (5 steps)? How many columns are needed to see where the first black cell is? *)

For[m = 0, m <= 12, m++,
  Module[{width = m + 5 + 6, firstBlackNext = {}},
    (* At time a + ell, col 1 is 1! Wait: cols 2..width at time a + ell can be anything (2^8 = 256 for local cone) *)
    Do[
      Module[{row, cSeq = Join[ConstantArray[0, m], {1, 0, 1, 0, 1}]},
        row = Prepend[ Table[BitGet[mask, i], {i, 0, 9}], 1 ]; (* col 1 = 1, cols 2..11 from mask *)
        (* Wait: only works if m + 5 <= 10, so for m <= 5 we get exact cols 1..5 *)
        If[m <= 5,
          Do[
            row = Table[
              rule30[If[p == 1, cSeq[[step]], row[[p - 1]]], row[[p]], row[[p + 1]]],
              {p, 1, Length[row] - 1}
            ],
            {step, 1, m + 5}
          ];
          AppendTo[firstBlackNext, FirstPosition[row, 1, {">5"}][[1]]];
        ];
      ],
      {mask, 0, 511}
    ];
    If[m <= 5,
      Print["m = q - ell = ", m, " (col 1 = 1 at time a + ell): First black col at next period in ", Union[firstBlackNext]];
    ];
  ];
];
