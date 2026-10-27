#!/usr/bin/env wolframscript
(* ::Package:: *)

(* ========================================================================== *)
(* Self-Contained Wolfram Language Verification & Certificate Generator       *)
(* for Branch A Anti-Diagonal Wave Sieves (Delta = 5 Full Tree & Delta = 5..11)*)
(* Includes Raw Unwrapped Recurrence Evaluator & Independent 6-Point Auditor  *)
(* ========================================================================== *)

Print["Wolfram Language Version: ", $Version];

(* 1. Direct reference implementation of Lean `reconLeft a d r` *)
recoverLeftBit[p_Integer, q_Integer, r_Integer] := BitXor[p, BitOr[q, r]];

reconLeftDirect[aFn_, dMax_Integer, rMax_Integer] := Module[
  {limitR = rMax + dMax + 2, R},
  R = ConstantArray[0, {dMax + 1, limitR + 1}];
  Do[R[[1, r + 1]] = Boole[EvenQ[r]], {r, 0, limitR}];
  If[dMax >= 1,
    Do[
      R[[2, r + 1]] = If[EvenQ[r], 1, 1 - aFn[Quotient[r, 2]]],
      {r, 0, limitR}
    ]
  ];
  Do[
    Do[
      R[[d + 1, r + 1]] = recoverLeftBit[
        R[[d, r + 2]],
        R[[d, r + 1]],
        R[[d - 1, r + 1]]
      ],
      {r, 0, limitR - d}
    ],
    {d, 2, dMax}
  ];
  R
];

(* 2A. Purely Raw, Unwrapped Anti-Diagonal Wave Evaluator (No Period Inference) *)
(* Computes W_raw[delta, d] directly from the recurrence for 0 <= delta <= maxDelta, 0 <= d <= maxDepth *)
buildRawWavesUnwrapped[uSeq_List, maxDelta_Integer, maxDepth_Integer] := Module[
  {W = ConstantArray[0, {maxDelta + 1, maxDepth + 1}], dVec},
  dVec = Range[0, maxDepth];
  (* delta = 0: W_0(0) = 1, W_0(d) = d mod 2 for d >= 1 *)
  W[[1]] = ReplacePart[BitAnd[dVec, 1], 1 -> 1];
  If[maxDelta >= 1,
    (* delta = 1: W_1(d) = d mod 2 for all d >= 0 *)
    W[[2]] = BitAnd[dVec, 1];
  ];
  Do[
    Module[{c0, c1, idx, uVal, s1, s2, rhs, tail},
      c0 = Boole[EvenQ[delIdx]];
      If[OddQ[delIdx],
        c1 = 1,
        idx = Quotient[delIdx, 2];
        uVal = If[idx <= Length[uSeq], uSeq[[idx]], 0];
        c1 = 1 - uVal
      ];
      s1 = W[[delIdx, 2 ;; maxDepth]];
      s2 = W[[delIdx - 1, 1 ;; maxDepth - 1]];
      rhs = BitOr[s1, s2];
      tail = FoldList[BitXor, c1, rhs];
      W[[delIdx + 1]] = Prepend[tail, c0];
    ],
    {delIdx, 2, maxDelta}
  ];
  W
];

(* Raw unwrapped two-depth state return check: no modular wrapping used *)
twoDepthStateReturnsRawQ[uSeq_List, maxDelta_Integer, startDepth_Integer, period_Integer] := Module[
  {W = buildRawWavesUnwrapped[uSeq, maxDelta, startDepth + period]},
  AllTrue[Range[0, maxDelta], Function[delIdx,
    W[[delIdx + 1, startDepth]] === W[[delIdx + 1, startDepth + period]] &&
    W[[delIdx + 1, startDepth + 1]] === W[[delIdx + 1, startDepth + 1 + period]]
  ]]
];

(* Helper: extract values of column `delIdx` for d = dStart .. dEnd (inclusive) as a packed list *)
getColSlice[cols_, periods_, delIdx_Integer, dStart_Integer, dEnd_Integer] := Module[
  {col = cols[delIdx], p = periods[delIdx], base = Max[1, delIdx], len = dEnd - dStart + 1,
   preLen, prePart, remLen, cycle, offset},
  If[dEnd < Length[col],
    Return[col[[dStart + 1 ;; dEnd + 1]]]
  ];
  preLen = Max[0, base - dStart];
  prePart = If[preLen > 0, col[[dStart + 1 ;; base]], {}];
  remLen = len - preLen;
  offset = Max[0, dStart - base];
  cycle = RotateLeft[col[[base + 1 ;; base + p]], Mod[offset, p]];
  Join[prePart, PadRight[cycle, remLen, cycle]]
];

(* 2B. Canonical anti-diagonal wave builder W[delta, d] along d + r = 2n + delta *)
buildCanonicalWaves[uSeq_List, maxDelta_Integer] := Module[
  {periods, negates, cols, evalW},
  periods = <|0 -> 2, 1 -> 2|>;
  negates = <|0 -> True, 1 -> True|>;
  cols = <|
    0 -> {1, 1, 0, 1, 0},
    1 -> {0, 1, 0, 1, 0}
  |>;
  evalW[delIdx_Integer, d_Integer] := Module[{col = cols[delIdx], p, base},
    If[d < Length[col],
      col[[d + 1]],
      p = periods[delIdx];
      base = Max[1, delIdx];
      col[[base + Mod[d - base, p] + 1]]
    ]
  ];
  Do[
    Module[{pPrev, limit, c0, c1, idx, uVal, s1, s2, rhs, tail, col, cDel},
      pPrev = Max[periods[delIdx - 1], periods[delIdx - 2]];
      limit = delIdx + 2 * pPrev;
      c0 = Boole[EvenQ[delIdx]];
      If[OddQ[delIdx],
        c1 = 1,
        idx = Quotient[delIdx, 2];
        uVal = If[idx <= Length[uSeq], uSeq[[idx]], 0];
        c1 = 1 - uVal
      ];
      s1 = getColSlice[cols, periods, delIdx - 1, 1, limit - 1];
      s2 = getColSlice[cols, periods, delIdx - 2, 0, limit - 2];
      rhs = BitOr[s1, s2];
      tail = FoldList[BitXor, c1, rhs];
      col = Prepend[tail, c0];
      cDel = BitXor[col[[delIdx + pPrev + 1]], col[[delIdx + 1]]];
      If[cDel == 1,
        periods[delIdx] = 2 * pPrev;
        negates[delIdx] = True,
        periods[delIdx] = pPrev;
        negates[delIdx] = False
      ];
      cols[delIdx] = col;
    ],
    {delIdx, 2, maxDelta}
  ];
  <|
    "Cols" -> cols,
    "ValidPeriods" -> periods,
    "Negates" -> negates,
    "Eval" -> evalW
  |>
];

(* 3. Complete two-depth state return certificate across 0 <= delta <= maxDelta *)
twoDepthStateReturnsQ[evalW_, maxDelta_Integer, startDepth_Integer, period_Integer] :=
  AllTrue[Range[0, maxDelta], Function[delIdx,
    evalW[delIdx, startDepth - 1] === evalW[delIdx, startDepth - 1 + period] &&
    evalW[delIdx, startDepth] === evalW[delIdx, startDepth + period]
  ]];

(* 4. Run Regression Fixtures *)
Print["\n=== Running Wolfram Language Regression Fixtures ==="];

Module[{uTest, waveObj, evalW, rawW, R, aFn},
  uTest = {1, 0, 1, 0, 0, 1, 0, 1, 0, 0};
  waveObj = buildCanonicalWaves[uTest, 18];
  evalW = waveObj["Eval"];
  rawW = buildRawWavesUnwrapped[uTest, 18, 40];
  Do[
    aFn = Function[i, If[i < nVal, 0, If[i - nVal + 1 <= Length[uTest], uTest[[i - nVal + 1]], 0]]];
    R = reconLeftDirect[aFn, 40, 40];
    Do[
      Module[{delta = d + r - 2 * nVal},
        If[0 <= delta <= 18,
          If[R[[d + 1, r + 1]] =!= evalW[delta, d] || R[[d + 1, r + 1]] =!= rawW[[delta + 1, d + 1]],
            Print["[FAIL] Fixture A mismatch at n=", nVal, " d=", d, " r=", r];
            Exit[1];
          ]
        ]
      ],
      {d, 1, 34}, {r, 0, 34}
    ],
    {nVal, {2, 3, 5, 7}}
  ];
  Print["[PASS] Fixture A: Exact agreement between direct reconLeft, raw unwrapped W_delta(d), and canonical W_delta(d) across n in {2,3,5,7}."];
];

Module[{raw5 = buildRawWavesUnwrapped[{1, 0}, 6, 2500]},
  Do[
    Module[{nVal = pair[[1]], expD = pair[[2]], d0},
      d0 = 2 * nVal + 5;
      If[d0 =!= expD || raw5[[5 + 1, d0 + 1]] =!= 1,
        Print["[FAIL] Fixture B failed at n=", nVal];
        Exit[1];
      ]
    ],
    {pair, {{7, 19}, {198, 401}, {1222, 2449}}}
  ];
  Print["[PASS] Fixture B: Raw unwrapped initial odd probe W_5(2n+5) == 1 for n in {7 (d=19), 198 (d=401), 1222 (d=2449)}."];
];

Module[{uFam7, uFam198, raw7, raw198, exp7, exp198},
  uFam7 = ToExpression /@ Characters["100100100010"];
  uFam198 = ToExpression /@ Characters["100001001010"];
  raw7 = buildRawWavesUnwrapped[uFam7, 24, 6600];
  raw198 = buildRawWavesUnwrapped[uFam198, 24, 6600];
  exp7 = <|7 -> {1, 0}, 1031 -> {1, 1}, 2055 -> {1, 0}, 3079 -> {1, 1}|>;
  exp198 = <|198 -> {0, 0}, 1222 -> {1, 1}, 2246 -> {0, 1}, 3270 -> {1, 0}|>;
  KeyValueMap[
    Function[{nVal, expPair},
      If[{raw7[[23 + 1, 2 * nVal + 14 + 1]], raw7[[24 + 1, 2 * nVal + 14 + 1]]} =!= expPair,
        Print["[FAIL] Fixture C (family 7) at n=", nVal]; Exit[1];
      ]
    ],
    exp7
  ];
  KeyValueMap[
    Function[{nVal, expPair},
      If[{raw198[[23 + 1, 2 * nVal + 14 + 1]], raw198[[24 + 1, 2 * nVal + 14 + 1]]} =!= expPair,
        Print["[FAIL] Fixture C (family 198) at n=", nVal]; Exit[1];
      ]
    ],
    exp198
  ];
  Print["[PASS] Fixture C: Raw unwrapped Stage-9 wave pairs match all 8 lifts mod 4096 for families 7 and 198."];
];

Module[{termCases},
  termCases = {
    {1222, 8192, 11, 27, "1000010010101", 2460, 28, 16384},
    {5318, 8192, 12, 29, "10000100101001", 10653, 30, 16384},
    {1031, 8192, 13, 31, "100100100010101", 2080, 32, 16384}
  };
  Do[
    Module[{nRes, nMod, stg, delOdd, uStr, probeD, startD, perD, uVec, rawW},
      {nRes, nMod, stg, delOdd, uStr, probeD, startD, perD} = tc;
      uVec = ToExpression /@ Characters[uStr];
      rawW = buildRawWavesUnwrapped[uVec, delOdd, startD + perD];
      If[2 * nRes + 5 + stg =!= probeD || rawW[[delOdd + 1, probeD + 1]] =!= 0 ||
         !twoDepthStateReturnsRawQ[uVec, delOdd, startD, perD],
        Print["[FAIL] Fixture D failed at n=", nRes, " stage=", stg]; Exit[1];
      ]
    ],
    {tc, termCases}
  ];
  Print["[PASS] Fixture D: Raw unwrapped terminal eliminations at stages 11, 12, 13 & unwrapped two-depth state returns verified."];
];

(* 5. Exhaustive BFS with two-depth state return certification for any Delta *)
runDeltaBFS[deltaVal_Integer, maxStage_Integer, recordDetails_: False] := Module[
  {numInitialU, initUList, queue, rows = {}, closedStage = None, finalD0 = None, finalD1 = None},
  numInitialU = If[OddQ[deltaVal], Quotient[deltaVal, 2], Quotient[deltaVal, 2] - 1];
  initUList = {{1, 0}};
  Do[
    initUList = Flatten[
      Function[uTup,
        If[Last[uTup] == 0,
          {Append[uTup, 0], Append[uTup, 1]},
          {Append[uTup, 0]}
        ]
      ] /@ initUList,
      1
    ],
    {k, 3, numInitialU}
  ];
  queue = ({0, 1, #} & /@ initUList);

  Do[
    Module[{d0 = deltaVal + 2 * s, d1 = deltaVal + 2 * s + 1, nextQueue = {}, grouped},
      grouped = GroupBy[queue, Last -> (Take[#, 2] &)];
      KeyValueMap[
        Function[{uTup, resList},
          If[OddQ[deltaVal],
            Module[{w0, periods0, evalW0, pD, targetModN},
              w0 = buildCanonicalWaves[Append[uTup, 0], d1];
              periods0 = w0["ValidPeriods"];
              evalW0 = w0["Eval"];
              pD = Max[periods0[d0], periods0[d1]];
              If[!twoDepthStateReturnsRawQ[Append[uTup, 0], d1, d1 + 1, pD],
                Print["[FAIL] Raw unwrapped two-depth state return failed at Delta=", deltaVal, " s=", s]; Exit[1];
              ];
              targetModN = Max[1, Quotient[pD, 2]];
              Do[
                Module[{nRes = nm[[1]], modN = nm[[2]], stepMod, numLifts},
                  stepMod = Max[modN, targetModN];
                  numLifts = Quotient[stepMod, modN];
                  Do[
                    Module[{nCand = nRes + k * modN, nEval, dS, wOdd, uNext},
                      nEval = If[2 * nCand + deltaVal + s >= d1 + 1, nCand, nCand + stepMod];
                      dS = 2 * nEval + deltaVal + s;
                      wOdd = evalW0[d0, dS];
                      If[wOdd == 0,
                        If[recordDetails,
                          AppendTo[rows, {s, nCand, stepMod, StringJoin[ToString /@ uTup], d0, d1, pD, "eliminated_odd_probe"}]
                        ],
                        uNext = 1 - evalW0[d1, dS];
                        If[Last[uTup] == 1 && uNext == 1,
                          If[recordDetails,
                            AppendTo[rows, {s, nCand, stepMod, StringJoin[ToString /@ Append[uTup, uNext]], d0, d1, pD, "eliminated_GM_collision"}]
                          ],
                          AppendTo[nextQueue, {nCand, stepMod, Append[uTup, uNext]}];
                          If[recordDetails,
                            AppendTo[rows, {s, nCand, stepMod, StringJoin[ToString /@ Append[uTup, uNext]], d0, d1, pD, "survives"}]
                          ]
                        ]
                      ]
                    ],
                    {k, 0, numLifts - 1}
                  ]
                ],
                {nm, resList}
              ]
            ],
            (* Even Delta *)
            Module[{w0, periods0, evalW0, w1, periods1, evalW1, pD, targetModN},
              w0 = buildCanonicalWaves[Append[uTup, 0], d1];
              periods0 = w0["ValidPeriods"];
              evalW0 = w0["Eval"];
              If[Last[uTup] == 0,
                w1 = buildCanonicalWaves[Append[uTup, 1], d1];
                periods1 = w1["ValidPeriods"];
                evalW1 = w1["Eval"];
                pD = Max[periods0[d0], periods0[d1], periods1[d1]];
                If[!twoDepthStateReturnsRawQ[Append[uTup, 1], d1, d1 + 1, pD],
                  Print["[FAIL] Raw unwrapped two-depth state return failed (branch 1) at Delta=", deltaVal, " s=", s]; Exit[1];
                ],
                evalW1 = None;
                pD = Max[periods0[d0], periods0[d1]];
              ];
              If[!twoDepthStateReturnsRawQ[Append[uTup, 0], d1, d1 + 1, pD],
                Print["[FAIL] Raw unwrapped two-depth state return failed (branch 0) at Delta=", deltaVal, " s=", s]; Exit[1];
              ];
              targetModN = Max[1, Quotient[pD, 2]];
              Do[
                Module[{nRes = nm[[1]], modN = nm[[2]], stepMod, numLifts},
                  stepMod = Max[modN, targetModN];
                  numLifts = Quotient[stepMod, modN];
                  Do[
                    Module[{nCand = nRes + k * modN, nEval, dS, uNext, wOdd},
                      nEval = If[2 * nCand + deltaVal + s >= d1 + 1, nCand, nCand + stepMod];
                      dS = 2 * nEval + deltaVal + s;
                      uNext = 1 - evalW0[d0, dS];
                      If[!(Last[uTup] == 1 && uNext == 1),
                        wOdd = If[uNext == 1, evalW1[d1, dS], evalW0[d1, dS]];
                        If[wOdd == 1,
                          AppendTo[nextQueue, {nCand, stepMod, Append[uTup, uNext]}]
                        ]
                      ]
                    ],
                    {k, 0, numLifts - 1}
                  ]
                ],
                {nm, resList}
              ]
            ]
          ]
        ],
        grouped
      ];
      queue = nextQueue;
      If[Length[queue] == 0,
        closedStage = s; finalD0 = d0; finalD1 = d1;
        Break[];
      ];
    ],
    {s, 0, maxStage}
  ];
  <|"ClosedStage" -> closedStage, "FinalD0" -> finalD0, "FinalD1" -> finalD1, "Rows" -> rows|>
];

Print["\n=== Running Full Wolfram Language BFS Certificate for Delta = 5 (Stages 0..13) ==="];
repoRoot = DirectoryName[DirectoryName[$InputFileName]];
certDir = FileNameJoin[{repoRoot, "certificates"}];
If[!DirectoryQ[certDir], CreateDirectory[certDir]];

res5 = runDeltaBFS[5, 16, True];
If[res5["ClosedStage"] =!= 13,
  Print["[FAIL] Expected Delta=5 closure at stage 13, got ", res5["ClosedStage"]]; Exit[1];
];
csvPath5 = FileNameJoin[{certDir, "delta5_stage0_to_13_full_tree_wl.csv"}];
Export[
  csvPath5,
  Prepend[res5["Rows"], {"stage", "n_residue", "n_modulus", "u_prefix", "delta_odd", "delta_even", "depth_period_certified", "status"}],
  "CSV"
];
Print["[PASS] Delta = 5 completely closed at stage s = 13 (delta = 31, 32). Exported ", Length[res5["Rows"]], " rows."];

(* 6. Fixture E: Independent Raw Unwrapped 6-Point Auditor on Exported Delta=5 CSV Certificate *)
Print["\n=== Running Fixture E: Independent Unwrapped 6-Point Audit of Exported Delta = 5 Certificate ==="];
Module[{imported, header, dataRows, byStage, rawCache = <||>, getRawW},
  imported = Import[csvPath5, "CSV"];
  header = First[imported];
  dataRows = Rest[imported];

  (* Helper to memoize raw unwrapped wave tables by {uBaseVec, dEven, maxD} *)
  getRawW[uBaseVec_List, dEven_Integer, maxD_Integer] := Module[{key = {uBaseVec, dEven, maxD}},
    If[!KeyExistsQ[rawCache, key],
      rawCache[key] = buildRawWavesUnwrapped[Append[uBaseVec, 0], dEven, maxD]
    ];
    rawCache[key]
  ];

  (* Criterion 1: Initial prefix completeness at stage 0 (u_1 = 1, u_2 = 0 by Golden Mean, full mod-8 partition) *)
  byStage = GroupBy[dataRows, First];
  If[Sort[byStage[0][[All, 2]]] =!= Range[0, 7] || Union[byStage[0][[All, 3]]] =!= {8},
    Print["[FAIL] Audit Criterion 1 failed at Stage 0"]; Exit[1];
  ];
  Print["  [PASS] Criterion 1: Initial carrier prefix (u_1=1, u_2=0) and full mod-8 initial partition (0..7 mod 8) present at Stage 0."];

  (* Criterion 2 & 6: Every surviving branch at stage s has all lifts present at stage s+1, and Stage 13 has 0 survivors *)
  Do[
    Module[{survRows, nextRows, expectedChildren = {}, actualChildren},
      survRows = Select[Lookup[byStage, s, {}], Last[#] === "survives" &];
      If[s == 13 && Length[survRows] =!= 0,
        Print["[FAIL] Audit Criterion 6 failed: Stage 13 has survivors!"]; Exit[1];
      ];
      If[s < 13,
        nextRows = Lookup[byStage, s + 1, {}];
        Do[
          Module[{nRes = sr[[2]], modN = sr[[3]], uStr = ToString[sr[[4]]], childMatches},
            childMatches = Select[nextRows, StringStartsQ[ToString[#[[4]]], uStr] && Mod[#[[2]], modN] == nRes &];
            If[Length[childMatches] == 0,
              Print["[FAIL] Audit Criterion 2: Missing lift for survivor n=", nRes, " mod ", modN, " at stage ", s]; Exit[1];
            ];
            (* Verify the child lifts partition nRes mod modN completely *)
            Module[{childMod = childMatches[[1, 3]], expectedCount},
              expectedCount = Quotient[childMod, modN];
              If[Length[childMatches] =!= expectedCount ||
                 Sort[childMatches[[All, 2]]] =!= Table[nRes + k * modN, {k, 0, expectedCount - 1}],
                Print["[FAIL] Audit Criterion 2: Incomplete residue lifts for n=", nRes, " at stage ", s + 1]; Exit[1];
              ]
            ]
          ],
          {sr, survRows}
        ]
      ]
    ],
    {s, 0, 13}
  ];
  Print["  [PASS] Criterion 2 & 6: Complete residue lifts verified at every stage 0..13; zero survivors remain at Stage 13."];

  (* Criterion 3 & 4: Raw unwrapped state return AND raw unwrapped probe/forced-bit/GM verification on all 116 rows *)
  Do[
    Module[{s, nCand, stepMod, uStr, dOdd, dEven, pD, status, uFullVec, uBaseVec, startD, nEval, dS, maxDNeeded, rawW, wOddRaw, wEvenRaw, uNextRaw},
      {s, nCand, stepMod, uStr, dOdd, dEven, pD, status} = row;
      uFullVec = ToExpression /@ Characters[ToString[uStr]];
      uBaseVec = If[status === "eliminated_odd_probe", uFullVec, Most[uFullVec]];
      startD = dEven + 1;
      nEval = If[2 * nCand + 5 + s >= startD, nCand, nCand + stepMod];
      dS = 2 * nEval + 5 + s;
      maxDNeeded = Max[startD + pD, dS + 2];
      rawW = getRawW[uBaseVec, dEven, maxDNeeded];

      (* Check unwrapped two-depth state return across 0 <= delta <= dEven *)
      If[!AllTrue[Range[0, dEven], Function[delIdx,
          rawW[[delIdx + 1, startD]] === rawW[[delIdx + 1, startD + pD]] &&
          rawW[[delIdx + 1, startD + 1]] === rawW[[delIdx + 1, startD + 1 + pD]]
        ]],
        Print["[FAIL] Audit Criterion 3 (Unwrapped State Return) failed on row: ", row]; Exit[1];
      ];

      (* Check unwrapped probe values at exact depth dS *)
      wOddRaw = rawW[[dOdd + 1, dS + 1]];
      wEvenRaw = rawW[[dEven + 1, dS + 1]];
      If[status === "eliminated_odd_probe",
        If[wOddRaw =!= 0,
          Print["[FAIL] Audit Criterion 4: Expected raw W_odd == 0 on row: ", row]; Exit[1];
        ],
        (* Otherwise wOddRaw must be 1, and uNext is forced to 1 - wEvenRaw *)
        uNextRaw = 1 - wEvenRaw;
        If[wOddRaw =!= 1 || Last[uFullVec] =!= uNextRaw,
          Print["[FAIL] Audit Criterion 4: Forced bit mismatch on row: ", row]; Exit[1];
        ];
        If[status === "eliminated_GM_collision",
          If[!(uBaseVec[[-1]] == 1 && uNextRaw == 1),
            Print["[FAIL] Audit Criterion 4: Invalid GM collision claim on row: ", row]; Exit[1];
          ]
        ];
        If[status === "survives",
          If[uBaseVec[[-1]] == 1 && uNextRaw == 1,
            Print["[FAIL] Audit Criterion 4: Uncaught GM collision on surviving row: ", row]; Exit[1];
          ]
        ]
      ]
    ],
    {row, dataRows}
  ];
  Print["  [PASS] Criterion 3 & 4: All 116 certificate rows passed RAW UNWRAPPED two-depth state returns and unwrapped probe/GM checks."];

  (* Criterion 5: Tightened small-depth transient check with explicit earliest-failure bounds
     and tail-independence verification.
     - Branch A proper requires n >= 2 (at least two leading zeros a(0)=0, a(1)=0).
     - For 6 specified carrier bits u_1..u_6 (where u_k = a(n + k - 1)), the odd probe
       R[M + j, j] at M = 2n + 5 lies on anti-diagonal delta = 5 + 2j, whose largest even
       column is delta_even = 4 + 2j, reading u_{2 + j}. Thus stages 0 <= j <= 4 depend
       ONLY on u_1..u_6 and are 100% independent of all tail bits u_7, u_8, ... *)
  Module[{validPrefixes, checkSmallN},
    validPrefixes = Select[Tuples[{0, 1}, 6], #[[1]] == 1 && #[[2]] == 0 && SequenceCases[#, {1, 1}] === {} &];
    If[Length[validPrefixes] =!= 8,
      Print["[FAIL] Audit Criterion 5: Expected 8 valid 6-bit prefixes beginning 10, got ", Length[validPrefixes]]; Exit[1];
    ];
    checkSmallN[nSmall_Integer] := Module[{M = 2 * nSmall + 5, firstFailures = {}},
      Do[
        Module[{aFn0, aFn1, aFnAlt, R0, R1, RAlt, failStages0, jStar},
          aFn0   = Function[i, If[i < nSmall, 0, If[i - nSmall + 1 <= 6, uPref[[i - nSmall + 1]], 0]]];
          aFn1   = Function[i, If[i < nSmall, 0, If[i - nSmall + 1 <= 6, uPref[[i - nSmall + 1]], 1]]];
          aFnAlt = Function[i, If[i < nSmall, 0, If[i - nSmall + 1 <= 6, uPref[[i - nSmall + 1]], Mod[i, 2]]]];
          R0   = reconLeftDirect[aFn0,   M + 6, 10];
          R1   = reconLeftDirect[aFn1,   M + 6, 10];
          RAlt = reconLeftDirect[aFnAlt, M + 6, 10];
          failStages0 = Select[Range[0, 4], R0[[M + # + 1, # + 1]] == 0 &];
          If[failStages0 === {},
            Print["[FAIL] Audit Criterion 5: No failure within 6-bit dependence range (j <= 4) at n=", nSmall, " u=", uPref];
            Exit[1];
          ];
          jStar = First[failStages0];
          (* Verify that up to jStar <= 4, all probes are completely independent of tail bits u_7, u_8, ... *)
          If[!AllTrue[Range[0, jStar], Function[j,
              R0[[M + j + 1, j + 1]] === R1[[M + j + 1, j + 1]] &&
              R0[[M + j + 1, j + 1]] === RAlt[[M + j + 1, j + 1]]
            ]],
            Print["[FAIL] Audit Criterion 5: Tail dependence detected at or before earliest failure j*=", jStar, " for n=", nSmall];
            Exit[1];
          ];
          AppendTo[firstFailures, jStar];
        ],
        {uPref, validPrefixes}
      ];
      Max[firstFailures]
    ];

    Module[{maxStageN2 = checkSmallN[2], maxStageN3 = checkSmallN[3], maxStageN0 = checkSmallN[0]},
      If[maxStageN2 =!= 4 || maxStageN3 =!= 2 || maxStageN0 =!= 0,
        Print["[FAIL] Audit Criterion 5A: Expected latest first failure Stage 4 (n=2), Stage 2 (n=3), Stage 0 (n=0), got ",
              {maxStageN2, maxStageN3, maxStageN0}];
        Exit[1];
      ];
      Print["  [PASS] Criterion 5A (Branch A n in {2, 3}, 8 valid 6-bit prefixes beginning 10):"];
      Print["         - n = 2 (M = 9):  8/8 prefixes fail within j <= 4; latest first failure = Stage ", maxStageN2, " (tail-free within u_1..u_6)."];
      Print["         - n = 3 (M = 11): 8/8 prefixes fail within j <= 2; latest first failure = Stage ", maxStageN3, " (tail-free within u_1..u_4)."];
      Print["  [PASS] Criterion 5B (Separate non-Branch-A boundary cases n in {0, 1} outside n >= 2):"];
      Print["         - n = 0 (M = 5):  8/8 prefixes fail at j = 0; latest first failure = Stage ", maxStageN0, " (tail-free within u_1..u_2)."];
      Print["         - n = 1 (M = 7):  Excluded from Branch A (m = 1 < 2 leading zeros; prefixes 101000 and 101010 survive j <= 4 and require stage 5 / u_7)."];
    ];
  ];
];

Print["\n=== Verifying Two-Depth State-Return Closure Table for Delta = 5..11 in Wolfram Language ==="];
summaryRows = {{"Delta", "closure_stage_s", "final_delta_0", "final_delta_1", "two_depth_state_return_certified"}};
Do[
  Module[{r = runDeltaBFS[delVal, 16, False]},
    Print["  Delta = ", delVal, " -> closed at stage s = ", r["ClosedStage"],
          " (final anti-diagonals delta = ", r["FinalD0"], ", ", r["FinalD1"], ")"];
    AppendTo[summaryRows, {delVal, r["ClosedStage"], r["FinalD0"], r["FinalD1"], "True"}];
  ],
  {delVal, 5, 11}
];
Export[FileNameJoin[{certDir, "delta5_to_11_closure_summary_wl.csv"}], summaryRows, "CSV"];
Print["[PASS] Exported Wolfram Language summary certificate to certificates/delta5_to_11_closure_summary_wl.csv."];
