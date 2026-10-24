(* SearchForbiddenFreeWordsQ01_Deep.wls
   Extend the forbidden-word search on Q01 free bits s_k to length L = 20
   at widths K = 6, 7, 8, 9, 10, and inspect the growth rate / entropy!
*)

rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];

step[K_, a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[
    p = If[k == 0, a, BitGet[r, k - 1]];
    q = BitGet[r, k];
    rv = If[k + 1 == K, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]],
    {k, 0, K - 1}
  ];
  res
];

analyzeWidthDeep[K_, maxLen_] := Module[
  {step0, step1, twoStepMask, filterMask, advanceS, fullMask,
   minForbidden = {}, containsMinForbiddenQ, active, nextActive,
   wordCounts, wStr, S, cand},

  step0 = Table[{step[K, 0, 0, r], step[K, 0, 1, r]}, {r, 0, 2^K - 1}];
  step1 = Table[{step[K, 1, 0, r], step[K, 1, 1, r]}, {r, 0, 2^K - 1}];

  twoStepMask = Table[
    Module[{m = 0, m1},
      m1 = step0[[r + 1]];
      Do[
        Do[m = BitSet[m, u], {u, step1[[v + 1]]}],
        {v, m1}
      ];
      m
    ],
    {r, 0, 2^K - 1}
  ];

  filterMask[0] = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];
  filterMask[1] = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];

  advanceS[S0_, b_] := Module[{Sf = BitAnd[S0, filterMask[b]], out = 0},
    Do[
      If[BitGet[Sf, r] == 1, out = BitOr[out, twoStepMask[[r + 1]]]],
      {r, 0, 2^K - 1}
    ];
    out
  ];

  fullMask = 2^(2^K) - 1;
  containsMinForbiddenQ[str_] := AnyTrue[minForbidden, StringContainsQ[str, #] &];

  (* Exact valid words of length L *)
  active = {{"", fullMask}};
  wordCounts = Table[0, {maxLen}];

  Do[
    nextActive = {};
    Do[
      {wStr, S} = pair;
      Do[
        cand = wStr <> ToString[b];
        If[BitAnd[S, filterMask[b]] == 0,
          If[!containsMinForbiddenQ[cand], AppendTo[minForbidden, cand]],
          If[L < maxLen,
            AppendTo[nextActive, {cand, advanceS[S, b]}]
          ];
          wordCounts[[L]]++
        ],
        {b, {0, 1}}
      ],
      {pair, active}
    ];
    active = nextActive;
    , {L, 1, maxLen}
  ];

  {minForbidden, wordCounts}
];

lines = {
  "# Forbidden Free-Bit Words & Entropy Decay for Q01 (Period 2)",
  "",
  "Under an alternating center `c(T+2k) = 1, c(T+2k+1) = 0`, the free bits are",
  "`s_k = cell(T+2k+1, -1) = !cell(T+2k+1, 1)` (`Rule30PeriodTwo.p1_odd`).",
  "By `alternating_free_bits_clock`, `s_k` can never be eventually periodic.",
  "Previously in `Rule30ZeroBoundary.lean`, only `00` (L=2) and `11111` (L=5, checked via `allLists 11`) were proven forbidden.",
  ""
};

Do[
  {minForb, wCounts} = analyzeWidthDeep[K, 18];
  Print["K = ", K, " | #minForbidden(<=18) = ", Length[minForb]];
  Print["  all minForbidden(<=18) = ", minForb];
  Print["  wordCounts(1..18)  = ", wCounts];
  ratios = N[ Table[wCounts[[i]] / wCounts[[i - 1]], {i, 10, 18}], 4 ];
  Print["  ratios L=10..18    = ", ratios];
  AppendTo[lines, "## Width K = " <> ToString[K] <> " (2^" <> ToString[K] <> " = " <> ToString[2^K] <> " strip states)"];
  AppendTo[lines, "- **Minimal forbidden words (`L <= 18`, count = " <> ToString[Length[minForb]] <> ")**: `" <> ToString[minForb] <> "`"];
  AppendTo[lines, "- **Allowed word counts (`L = 1..18`)**: `" <> ToString[wCounts] <> "`"];
  AppendTo[lines, "- **Growth ratio `N(18)/N(17)`**: `" <> ToString[Last[ratios]] <> "` (topological entropy bound `<= " <> ToString[N[Log2[Last[ratios]], 4]] <> "` bits/step)"];
  AppendTo[lines, ""];
  , {K, {2, 4, 5, 6, 7, 8, 9, 10}}
];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\ForbiddenFreeWordsQ01_RESULTS.md",
  StringRiffle[lines, "\n"], "Text"];
Print["Updated ForbiddenFreeWordsQ01_RESULTS.md"];
