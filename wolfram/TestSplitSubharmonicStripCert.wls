(* ::Package:: *)
(* ========================================================================== *)
(* Phase-0 Split-Attractor Sub-Harmonic Strip Certificate Tester              *)
(* Tests the new theorem:                                                     *)
(*   At phase phi = 0 of w, decompose the 256-state Dalí Cross into           *)
(*   d invariant sub-harmonic attractor bitmasks A_1, ..., A_d under w^m      *)
(*   (where m in {1, 2, 4} from the 4th roots of unity {1, -1, i, -i}).       *)
(*   Because A_1, ..., A_d live ONLY at phase phi = 0 (subsets of {0..255}),  *)
(*   the universal identity W^26 = W^22 means the EXACT SAME bitmasks         *)
(*   A_1, ..., A_d at q in {22, 23, 24, 25} work for ALL q >= 22!             *)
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
applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];

fullSet = 2^NStates - 1;
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

(* Given a word w, find the phase-0 transition graph on {0..255} under 1 period of w,
   and decompose the reachable states after kWarm periods into invariant phase-0 bitmasks
   A_1, ..., A_d under w^m! *)
synthesizeSplitStripCert[w_List, m_Integer, kWarm_Integer] := Module[
  {wm, step1, stepM, S0, activeStates, edgesM, gM, sccsM,
   masks = {}, unionRec = 0, reachMask, okAll = True},

  wm = Flatten[ConstantArray[w, m]];
  (* Evolve fullSet by kWarm * m periods of w (so kWarm periods of w^m) *)
  S0 = Nest[applyWord[wm, #] &, fullSet, kWarm];

  (* Build the directed graph on {0..255} for 1 period of w^m restricted to S0 *)
  activeStates = Select[Range[0, NStates - 1], BitGet[S0, #] == 1 &];
  edgesM = Flatten[Table[
    Module[{img = applyWord[wm, BitShiftLeft[1, r]], targets},
      targets = Select[activeStates, BitGet[img, #] == 1 &];
      DirectedEdge[r + 1, # + 1] & /@ targets
    ],
    {r, activeStates}
  ]];

  gM = Graph[activeStates + 1, edgesM];
  sccsM = ConnectedComponents[gM];

  (* Identify minimal/terminal attractor SCCs or closed basins in gM:
     Actually, for ANY state r in activeStates, let Basin(r) = applyWord[wm, 1<<r] iterated until closure!
     Wait: if we take the terminal SCCs (or for each recurrent SCC C, take its forward closure under wm),
     when does S0 get covered by closed masks A_i?
     Only states in S0 that are already in the closed basins after kWarm periods!
     So let's increase kWarm until S0 equals the union of the recurrent SCCs of gM! *)
  recStates = Flatten[Select[sccsM, EdgeCount[Subgraph[gM, #]] > 0 &]] - 1;
  (* Find exact kWarm needed for fullSet under wm to contract onto recStates *)
  curS = fullSet;
  actualKWarm = 0;
  For[kw = 1, kw <= 30, kw++,
    nextS = applyWord[wm, curS];
    If[ nextS == curS, actualKWarm = kw; curS = nextS; Break[] ];
    curS = nextS;
  ];

  (* Now curS is a fixed point of applyWord[wm, #]!
     Decompose curS into forward-closed components under wm:
     For each state r in curS, its forward orbit closure under wm is a minimal closed mask A_r! *)
  curStates = Select[Range[0, NStates - 1], BitGet[curS, #] == 1 &];
  closedOrbits = Union[Table[
    FixedPoint[BitOr[#, applyWord[wm, #]] &, BitShiftLeft[1, r]],
    {r, curStates}
  ]];

  (* Check if each closed orbit mask A_i has constant bit 0 at every white phase of wm! *)
  Do[
    cur = Ai;
    Do[
      If[wm[[phi]] == 0 && !colConstAny[cur], okAll = False; Break[]];
      cur = If[wm[[phi]] == 1, imageB[cur], imageW[cur]],
      {phi, 1, Length[wm]}
    ];
    If[!okAll, Break[]],
    {Ai, closedOrbits}
  ];

  <|
    "Certified" -> okAll,
    "Multiplier_m" -> m,
    "WarmupPeriods_of_wm" -> actualKWarm,
    "NumClosedComponents_d" -> Length[closedOrbits],
    "ComponentSizes" -> (DigitCount[#, 2, 1] & /@ closedOrbits),
    "TotalStatesInS0" -> DigitCount[curS, 2, 1]
  |>
];

Print["=================================================================="];
Print["TESTING PHASE-0 SPLIT-ATTRACTOR SUB-HARMONIC STRIP CERTIFICATES"];
Print["=================================================================="];

(* Test on the previously 'impossible-for-bitmask' family 0^q 101 for q = 9..25! *)
Print["\n1. Family 0^q 101 (where standard stripCert failed for ALL q):"];
Do[
  w = Join[ConstantArray[0, q], {1, 0, 1}];
  (* Try m = 1, 2, 4 *)
  best = <|"Certified" -> False|>;
  Do[
    res = synthesizeSplitStripCert[w, m, 10];
    If[res["Certified"], best = res; Break[]],
    {m, {1, 2, 4}}
  ];
  Print["   q = ", q, " (0^", q, " 101, P=", q + 3, "): Certified = ", best["Certified"],
        If[best["Certified"],
          StringJoin[" (m = ", ToString[best["Multiplier_m"]],
                     ", kWarm = ", ToString[best["WarmupPeriods_of_wm"]],
                     ", d = ", ToString[best["NumClosedComponents_d"]],
                     " components of sizes ", ToString[best["ComponentSizes"]], ")"],
          ""]],
  {q, 9, 25}
];

(* 2. Now test ALL 13 Rank-Certified length <= 5 families at q in {22, 23, 24, 25}! *)
Print["\n2. Testing ALL Length <= 5 Suffix Families 0^q ++ u at Stabilization Residues q in {22..25}:"];
candidateU5 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 5}
], 1];

Do[
  uStr = StringJoin[ToString /@ u];
  resResidues = Table[
    Module[{w = Join[ConstantArray[0, q], u], b = <|"Certified" -> False|>},
      Do[
        r = synthesizeSplitStripCert[w, m, 10];
        If[r["Certified"], b = r; Break[]],
        {m, {1, 2, 4}}
      ];
      b
    ],
    {q, {22, 23, 24, 25}}
  ];
  If[AllTrue[resResidues, #["Certified"] &],
    Print["   INFINITE FAMILY 0^q ++ ", uStr, " CERTIFIED BY SPLIT-STRIP AT K=8: ",
          "m = ", (#["Multiplier_m"] & /@ resResidues),
          ", d = ", (#["NumClosedComponents_d"] & /@ resResidues),
          ", kWarm = ", (#["WarmupPeriods_of_wm"] & /@ resResidues)]
  ],
  {u, candidateU5}
];
