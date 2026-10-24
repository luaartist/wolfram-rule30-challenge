(* SearchForbiddenFreeWordsQ01.wls
   Attack 2 on Q01 (Period 2: 01):
   Under an alternating center c(T + 2k) = 1, c(T + 2k + 1) = 0,
   let the free bits be s_k = cell(T + 2k + 1, -1).
   By Rule30PeriodTwo.p1_odd, at every white center step t = T + 2k + 1:
     cell(t, 1) = !s_k,  c(t) = 0,  c(t+1) = 1.
   On a width-K right strip (columns 1..K), bit 0 of state r is cell(t, 1).
   So s_k = b in {0, 1} filters to states r with BitGet[r, 0] == 1 - b,
   then advances one step with center = 0 and one step with center = 1.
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

(* Build transition tables for width K *)
analyzeWidth[K_, maxLen_] := Module[
  {step0, step1, twoStep0, twoStep1, filter0, filter1,
   imgBitmask, stepS, fullMask, reach, wordsByLen, minForbidden = {},
   containsMinForbiddenQ, wStr, nextReach, s, r, mid0, mid1, adj, eig},

  (* Precompute 1-step images for each state r in 0..2^K-1 *)
  step0 = Table[{step[K, 0, 0, r], step[K, 0, 1, r]}, {r, 0, 2^K - 1}];
  step1 = Table[{step[K, 1, 0, r], step[K, 1, 1, r]}, {r, 0, 2^K - 1}];

  (* For each r, compute the bitmask of states reachable in 2 steps (c=0 then c=1) *)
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

  (* Filter masks for bit 0 of r:
     s_k = 0 => cell(t, 1) = 1 => BitGet[r, 0] == 1 (odd r)
     s_k = 1 => cell(t, 1) = 0 => BitGet[r, 0] == 0 (even r) *)
  filterMask[0] = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];
  filterMask[1] = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];

  advanceS[S_, b_] := Module[{Sf = BitAnd[S, filterMask[b]], out = 0},
    Do[
      If[BitGet[Sf, r] == 1, out = BitOr[out, twoStepMask[[r + 1]]]],
      {r, 0, 2^K - 1}
    ];
    out
  ];

  fullMask = 2^(2^K) - 1;

  (* BFS over words of free bits s_0, ..., s_{m-1} *)
  (* A word w = s_0 ... s_{m-1} is realizable iff after advancing by s_0..s_{m-2},
     the resulting state set has non-empty intersection with filterMask[s_{m-1}]. *)
  containsMinForbiddenQ[str_] := AnyTrue[minForbidden, StringContainsQ[str, #] &];

  (* Track active (wordString, stateMaskAfterWord) *)
  active = {{"", fullMask}};
  counts = {};

  Do[
    nextActive = {};
    validCount = 0;
    Do[
      {wStr, S} = pair;
      Do[
        cand = wStr <> ToString[b];
        If[!containsMinForbiddenQ[cand],
          If[BitAnd[S, filterMask[b]] == 0,
            AppendTo[minForbidden, cand],
            validCount++;
            AppendTo[nextActive, {cand, advanceS[S, b]}]
          ]
        ],
        {b, {0, 1}}
      ],
      {pair, active}
    ];
    (* Also count total valid words of length L *)
    active = nextActive;
    , {L, 1, maxLen}
  ];

  (* Also compute exact number of allowed words of length L = 1..maxLen *)
  wordCounts = Table[0, {maxLen}];
  bfs = {{0, fullMask}};
  Do[
    nextBfs = {};
    cnt = 0;
    Do[
      S = pair[[2]];
      Do[
        If[BitAnd[S, filterMask[b]] != 0,
          cnt++;
          If[L < maxLen, AppendTo[nextBfs, {0, advanceS[S, b]}]]
        ],
        {b, {0, 1}}
      ],
      {pair, bfs}
    ];
    wordCounts[[L]] = cnt;
    bfs = nextBfs;
    , {L, 1, maxLen}
  ];

  {minForbidden, wordCounts}
];

Print["=== Minimal Forbidden Free-Bit Words (s_k) by Right-Strip Width K ==="];
lines = {"# Forbidden Free-Bit Words Search for Q01 (Period 2)\n"};
AppendTo[lines, "Under an alternating center `c(T+2k)=1, c(T+2k+1)=0`, the free bits are `s_k = cell(T+2k+1, -1) = !cell(T+2k+1, 1)`.\n"];

Do[
  maxL = If[K <= 9, 12, 11];
  {minForb, wCounts} = analyzeWidth[K, maxL];
  msg = "K = " <> ToString[K] <> " (maxLen=" <> ToString[maxL] <> "): " <>
        "minForbidden = " <> ToString[minForb] <>
        " | allowed counts L=1.." <> ToString[maxL] <> ": " <> ToString[wCounts];
  Print[msg];
  AppendTo[lines, "- **" <> msg <> "**"];
  , {K, 2, 11}
];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\ForbiddenFreeWordsQ01_RESULTS.md",
  StringRiffle[lines, "\n"], "Text"];
Print["Saved ForbiddenFreeWordsQ01_RESULTS.md"];
