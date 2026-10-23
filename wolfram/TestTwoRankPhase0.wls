(* ::Package:: *)
(* ========================================================================== *)
(* Phase-0 Ranked Strip Certificate Discovery                                 *)
(* Why did Rule30StripCertificates.lean need 1,309 to 6,866 ranks for 0^q 101?*)
(* Because it ranked all P * 2^K phase-strip nodes!                           *)
(* What if we rank ONLY the 2^K = 256 states at phase phi = 0, and for any    *)
(* rank class A_r at phase 0, track only the trajectories over 1 period (or   *)
(* m periods) of w that BOTH start in A_r AND end in A_r?!                    *)
(* ========================================================================== *)

K = 8;
NStates = 2^K;

stripStepRight[a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  NStates
];

WStepMask = Table[
  BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]],
  {r, 0, NStates - 1}
];
BStepMask = Table[
  BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]],
  {r, 0, NStates - 1}
];

imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];

(* Precompute backward preimage masks preW (a=0) and preB (a=1):
   preW[S] = set of states r such that imageW[1<<r] intersects S *)
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

(* Given a phase-0 subset A_r (a Recurrent SCC at phase 0 under w^m) and word wm = w^m:
   A 1-period trajectory s_0 -> s_1 -> ... -> s_L (where L = Length[wm]) that starts in A_r
   AND ends in A_r must at step phi lie in:
     Forward(phi, A_r)  INTERSECT  Backward(phi, A_r) !!
   Let's check if at every white phase phi of wm,
     BitAnd[Forward(phi, A_r), Backward(phi, A_r)]
   has constant bit 0! *)
checkForwardBackwardTube[wm_List, Ar_Integer] := Module[
  {L = Length[wm], fwd, bwd, ok = True, tube},
  fwd = FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, Ar, wm]; (* length L+1: phi = 0..L *)
  bwd = Reverse[FoldList[If[#2 == 1, preB[#1], preW[#1]] &, Ar, Reverse[wm]]]; (* length L+1: phi = 0..L *)
  Do[
    If[wm[[phi]] == 0,
      tube = BitAnd[fwd[[phi]], bwd[[phi]]];
      If[!colConstAny[tube], ok = False; Break[]];
    ],
    {phi, 1, L}
  ];
  ok
];

(* Full Phase-0 SCC Rank Certificate Synthesizer using Forward-Backward Tubes! *)
testPhase0TubeCert[w_List, maxM_: 4] := Module[
  {mFound = -1, numRecSCCs = 0, recSizes = {}, totalSCCs = 0},
  Do[
    wm = Flatten[ConstantArray[w, m]];
    (* Build 256-vertex graph on phase 0 under wm *)
    edges = Flatten[Table[
      Module[{img = Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, BitShiftLeft[1, r], wm], targets},
        targets = Select[Range[0, NStates - 1], BitGet[img, #] == 1 &];
        DirectedEdge[r + 1, # + 1] & /@ targets
      ],
      {r, 0, NStates - 1}
    ]];
    g0 = Graph[Range[NStates], edges];
    sccs0 = ConnectedComponents[g0];
    recComps = Select[sccs0, EdgeCount[Subgraph[g0, #]] > 0 &];
    allTubesOK = AllTrue[recComps, Function[comp,
      Module[{Ar = Sum[BitShiftLeft[1, r - 1], {r, comp}]},
        checkForwardBackwardTube[wm, Ar]
      ]
    ]];
    If[allTubesOK,
      mFound = m;
      numRecSCCs = Length[recComps];
      recSizes = Length /@ recComps;
      totalSCCs = Length[sccs0];
      Break[];
    ],
    {m, {1, 2, 3, 4}}
  ];
  <|
    "Certified" -> (mFound != -1),
    "SubHarmonicMultiplier_m" -> mFound,
    "NumPhase0RecurrentSCCs" -> numRecSCCs,
    "Phase0RecurrentSCCSizes" -> recSizes,
    "TotalPhase0Ranks" -> totalSCCs
  |>
];

Print["=================================================================="];
Print["PHASE-0 FORWARD-BACKWARD TUBE CERTIFICATE (K=8 DALI CROSS)"];
Print["=================================================================="];

Print["\n1. Testing 0^q 101 for q = 9..25:"];
Do[
  w = Join[ConstantArray[0, q], {1, 0, 1}];
  res = testPhase0TubeCert[w];
  Print["   q = ", q, " (0^", q, " 101): Certified = ", res["Certified"],
        ", m = ", res["SubHarmonicMultiplier_m"],
        ", #RecurrentSCCs at Phase 0 = ", res["NumPhase0RecurrentSCCs"],
        " (sizes ", res["Phase0RecurrentSCCSizes"], ")",
        ", TotalPhase0Ranks = ", res["TotalPhase0Ranks"], " (vs ", (q + 3)*256, " full graph nodes!)"],
  {q, 9, 25}
];

Print["\n2. Testing ALL 16 Suffixes u of Length <= 5 at Stabilization Residues q in {22..25}:"];
candidateU5 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 5}
], 1];

certifiedCount = 0;
Do[
  uStr = StringJoin[ToString /@ u];
  res4 = Table[testPhase0TubeCert[Join[ConstantArray[0, q], u]], {q, {22, 23, 24, 25}}];
  If[AllTrue[res4, #["Certified"] &],
    certifiedCount++;
    Print["   CERTIFIED INFINITE FAMILY: 0^q ++ ", uStr,
          " | m = ", (#["SubHarmonicMultiplier_m"] & /@ res4),
          " | #RecurrentSCCs = ", (#["NumPhase0RecurrentSCCs"] & /@ res4),
          " | SCC Sizes = ", (#["Phase0RecurrentSCCSizes"] & /@ res4)];
  ],
  {u, candidateU5}
];
Print["\nTotal Length <= 5 Infinite Families Certified by Phase-0 Forward-Backward Tubes: ",
      certifiedCount, " / ", Length[candidateU5]];
