#!/usr/bin/env wolframscript
(* ::Package:: *)

Print["================================================================"];
Print["  COUPLED LEFT (ZBL) + RIGHT STRIP TEST FOR 0^q ++ 10101"];
Print["================================================================"];

rule30[a_Integer, b_Integer, c_Integer] := BitXor[a, BitOr[b, c]];

(* Right-strip step of width K given center bit c0 *)
stepRight[K_Integer, c0_Integer, s_Integer] := Module[{bits, next0, next1},
  bits = IntegerDigits[s, 2, K]; (* bits[[1]] = col 1, ..., bits[[K]] = col K *)
  next0 = Table[
    rule30[If[j == 1, c0, bits[[j - 1]]], bits[[j]], If[j == K, 0, bits[[j + 1]]]],
    {j, 1, K}
  ];
  next1 = Table[
    rule30[If[j == 1, c0, bits[[j - 1]]], bits[[j]], If[j == K, 1, bits[[j + 1]]]],
    {j, 1, K}
  ];
  Union[{FromDigits[next0, 2], FromDigits[next1, 2]}]
];

(* Left-strip ZBL step of width L (effective boundary at col 0 is ALWAYS 0!) *)
(* State l has bits[[1]] = col -1, bits[[2]] = col -2, ..., bits[[L]] = col -L *)
stepZBL[L_Integer, l_Integer] := Module[{bits, next0, next1},
  bits = IntegerDigits[l, 2, L];
  next0 = Table[
    rule30[If[j == L, 0, bits[[j + 1]]], bits[[j]], If[j == 1, 0, bits[[j - 1]]]],
    {j, 1, L}
  ];
  next1 = Table[
    rule30[If[j == L, 1, bits[[j + 1]]], bits[[j]], If[j == 1, 0, bits[[j - 1]]]],
    {j, 1, L}
  ];
  Union[{FromDigits[next0, 2], FromDigits[next1, 2]}]
];

col1Bit[K_Integer, s_Integer] := BitAnd[BitShiftRight[s, K - 1], 1];
colNeg1Bit[L_Integer, l_Integer] := BitAnd[BitShiftRight[l, L - 1], 1];

(* Compatibility across center column at step t:
   cell t (-1) == BitXor[center(t+1), BitOr[center(t), cell t 1]] *)
compatibleQ[L_Integer, K_Integer, cCurr_Integer, cNext_Integer, l_Integer, r_Integer] :=
  colNeg1Bit[L, l] == BitXor[cNext, BitOr[cCurr, col1Bit[K, r]]];

(* Test 1: In Case 2 (Right strip in 0 -> 0 vacuum tube), what is the trajectory of r = 0
   through 0^q ++ 10101?
   Wait: under c0 = 0, r = 0 has image {0, 1} (where 0 stays at 0, and 1 is a single black cell at col K).
   Wait: if r = 0 at the start of 0^q, and stays 0 for q - b steps, then col +1 is 0 for ALL q steps of 0^q
   as long as b <= K! Wait: EVEN IF r leaves 0 at step 0 of 0^q, if r starts at 0 at phase 0,
   then col +1 is 0 for the first K steps of 0^q! *)

For[K = 4, K <= 8, K++,
  Module[{trans0, trans1, reachFrom0After10101},
    trans0 = Table[stepRight[K, 0, s], {s, 0, 2^K - 1}];
    trans1 = Table[stepRight[K, 1, s], {s, 0, 2^K - 1}];
    appR[c_, S_] := Union @@ trans0[[S + 1]] /; c == 0;
    appR[c_, S_] := Union @@ trans1[[S + 1]] /; c == 1;
    (* Apply 10101 to {0} *)
    reachFrom0After10101 = Fold[appR[#2, #1] &, {0}, {1, 0, 1, 0, 1}];
    (* Wait: what if we apply 0^K then 10101? No, in Case 2, at the start of 0^q (phase 0), the state IS 0!
       Wait: why is the state 0 at phase 0 in Case 2?
       Because in our Zero-Vacuum Split (not_eventuallyWord_zeroSplit_family):
       After q white steps, any state in fullSet K either lands in S0_nonzero (Case 1) OR lands in {0} (Case 2)!
       Wait: if it lands in {0} AT THE END of 0^q (just before 10101!), then entering 10101 the right state is r = 0! *)
    Print["K = ", K, ": Image of {0} under 10101 = ", reachFrom0After10101,
      " (size ", Length[reachFrom0After10101], "), contains 0? ", MemberQ[reachFrom0After10101, 0]];
    (* Now apply 0^q (say q = 36) to reachFrom0After10101! *)
    Module[{afterWhite = Nest[appR[0, #] &, reachFrom0After10101, 36]},
      Print["   After 10101 ++ 0^36 from {0}: size = ", Length[afterWhite],
        ", contains 0? ", MemberQ[afterWhite, 0], ", subset of W_init? ",
         SubsetQ[Nest[appR[0, #] &, Range[1, 2^K - 1], 36], Complement[afterWhite, {0}]]];
    ];
  ];
];

Print["\n--- Test 2: Coupled Left (ZBL width L) + Right (width K) Joint Transfer Operator on 0^q ++ 10101 ---"];
(* A joint state is a pair (l, r) in {0..2^L-1} x {0..2^K-1}, encoded as l * 2^K + r.
   For a step with current center bit cCurr and next center bit cNext:
   1. First filter (l, r) by compatibility: colNeg1Bit[L, l] == BitXor[cNext, BitOr[cCurr, col1Bit[K, r]]]
   2. Then step l via stepZBL[L, l] and step r via stepRight[K, cCurr, r]. *)

For[L = 3, L <= 6, L++,
  For[K = 3, K <= 6, K++,
    If[L + K <= 10,
      Module[{N = 2^(L + K), stepJoint, W00, W01, W10, S, q0 = 26, Safter0q, Speriod},
        (* Precompute transitions for (cCurr, cNext) in {(0,0), (0,1), (1,0)} *)
        stepJoint[cCurr_, cNext_] := Table[
          Module[{l = Quotient[idx, 2^K], r = Mod[idx, 2^K]},
            If[!compatibleQ[L, K, cCurr, cNext, l, r],
              {},
              Flatten[Outer[
                (#1 * 2^K + #2) &,
                stepZBL[L, l],
                stepRight[K, cCurr, r]
              ]]
            ]
          ],
          {idx, 0, N - 1}
        ];
        W00 = stepJoint[0, 0];
        W01 = stepJoint[0, 1];
        W10 = stepJoint[1, 0];
        appJ[tab_, set_] := If[set === {}, {}, Union @@ tab[[set + 1]]];

        (* In 0^q ++ 10101 (with q >= 1):
           - The first q-1 steps have (cCurr, cNext) = (0, 0) -> W00^(q-1)
           - Step q-1 has (cCurr, cNext) = (0, 1) -> W01
           - Step q   has (cCurr, cNext) = (1, 0) -> W10
           - Step q+1 has (cCurr, cNext) = (0, 1) -> W01
           - Step q+2 has (cCurr, cNext) = (1, 0) -> W10
           - Step q+3 has (cCurr, cNext) = (0, 1) -> W01
           - Step q+4 has (cCurr, cNext) = (1, 0) -> W10 (since phase 0 of next period is 0!) *)
        (* Wait: does W00^q stabilize for large q? Let's check period/stabilization of W00 on full space! *)
        Module[{seq = NestList[appJ[W00, #] &, Range[0, N - 1], 40], sizes},
          sizes = Length /@ seq;
          (* Apply one full period for q = 26..35 *)
          onePeriod[q_, init_] := Module[{s = Nest[appJ[W00, #] &, init, q - 1]},
            s = appJ[W01, s];
            s = appJ[W10, s];
            s = appJ[W01, s];
            s = appJ[W10, s];
            s = appJ[W01, s];
            s = appJ[W10, s];
            s
          ];
          Module[{p1 = onePeriod[25, Range[0, N - 1]], p2, p3, p4},
            p2 = onePeriod[25, p1];
            p3 = onePeriod[25, p2];
            p4 = onePeriod[25, p3];
            Print["(L=", L, ", K=", K, "): W00^30 size = ", sizes[[31]],
              " | After 1,2,3,4 periods (q=25): sizes = ",
              {Length[p1], Length[p2], Length[p3], Length[p4]}];
            If[Length[p4] > 0,
              (* Check if col +1 or col -1 is locked on p4 or if r=0 is in p4! *)
              Module[{rVals = Union[Mod[p4, 2^K]], lVals = Union[Quotient[p4, 2^K]]},
                Print["   p4 active r states: ", rVals, " (contains r=0? ", MemberQ[rVals, 0], ")"];
                Print["   p4 active l states: ", lVals, " (contains l=0? ", MemberQ[lVals, 0], ")"];
              ];
            ];
          ];
        ];
      ];
    ];
  ];
];
