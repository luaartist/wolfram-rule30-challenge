(* AnalyzeABCDBlockLanguage.wls
   Since 00 and 11111 are forbidden in s_k, every free-bit sequence (starting at a 0)
   is a sequence of blocks from:
     A = {0, 1}       (length 2)
     B = {0, 1, 1}    (length 3)
     C = {0, 1, 1, 1} (length 4)
     D = {0, 1, 1, 1, 1} (length 5)
   Wait: each block has length 2..5 in free bits (4..10 Rule 30 steps).
   Let's check which block words over {A, B, C, D} are allowed at width K = 6..12!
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

blocks = <|
  "A" -> {0, 1},
  "B" -> {0, 1, 1},
  "C" -> {0, 1, 1, 1},
  "D" -> {0, 1, 1, 1, 1}
|>;

analyzeBlocks[K_, maxBlocks_] := Module[
  {step0, step1, twoStepMask, filterMask, advanceS, advanceBlock,
   fullMask, minForb = {}, containsMinForbQ, active, nextActive, wStr, S, cand, Snext},

  step0 = Table[{step[K, 0, 0, r], step[K, 0, 1, r]}, {r, 0, 2^K - 1}];
  step1 = Table[{step[K, 1, 0, r], step[K, 1, 1, r]}, {r, 0, 2^K - 1}];
  twoStepMask = Table[
    Module[{m = 0, m1 = step0[[r + 1]]},
      Do[Do[m = BitSet[m, u], {u, step1[[v + 1]]}], {v, m1}]; m
    ],
    {r, 0, 2^K - 1}
  ];
  filterMask[0] = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];
  filterMask[1] = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];

  advanceS[S0_, b_] := Module[{Sf = BitAnd[S0, filterMask[b]], out = 0},
    Do[If[BitGet[Sf, r] == 1, out = BitOr[out, twoStepMask[[r + 1]]]], {r, 0, 2^K - 1}];
    out
  ];

  advanceBlock[S0_, blkName_] := Fold[advanceS[#1, #2] &, S0, blocks[blkName]];

  (* Start after an initial '1' (end of previous block) AND require next bit '0' at end *)
  fullMask = advanceS[2^(2^K) - 1, 1];
  containsMinForbQ[str_] := AnyTrue[minForb, StringContainsQ[str, #] &];

  active = {{"", fullMask}};
  counts = Table[0, {maxBlocks}];

  Do[
    nextActive = {};
    Do[
      {wStr, S} = pair;
      Do[
        cand = wStr <> sym;
        Snext = advanceBlock[S, sym];
        (* Check if followed by 0 (start of next block) is non-empty *)
        If[BitAnd[Snext, filterMask[0]] == 0,
          If[!containsMinForbQ[cand], AppendTo[minForb, cand]],
          counts[[L]]++;
          If[L < maxBlocks, AppendTo[nextActive, {cand, Snext}]]
        ],
        {sym, {"A", "B", "C", "D"}}
      ],
      {pair, active}
    ];
    active = nextActive;
    , {L, 1, maxBlocks}
  ];
  {minForb, counts, First /@ active}
];

Do[
  {mf, cnts, surv} = analyzeBlocks[K, 6];
  Print["=== K = ", K, " ==="];
  Print["  Minimal forbidden block words (len <= 6): ", mf];
  Print["  Surviving block counts (len 1..6): ", cnts];
  If[Length[surv] <= 40, Print["  Surviving len-6 block words: ", surv]];
  , {K, {5, 6, 7, 8, 9, 10, 11}}
];
