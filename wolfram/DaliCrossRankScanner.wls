(* ::Package:: *)
(* ========================================================================== *)
(* Dalí Cross Sub-Harmonic Rank Certificate Scanner (Option 2)                *)
(* Tests the exact mathematical bridge:                                       *)
(*   Even when the Hinge OR-mask m_t = a_{t,0} || a_{t,1} does NOT lock to    *)
(*   period 1*P on the union of reachable strip states (so bitmask stripCert  *)
(*   fails), decomposing the Dalí Cross phase-strip graph into Strongly       *)
(*   Connected Components (SCCs / Rank classes r) allows m_t to lock to a     *)
(*   SUB-HARMONIC period m_r * P inside each SCC!                             *)
(*   Once m_t is eventually periodic with period m_r * P, Erica Jen's Chiral  *)
(*   Left Handle (Rule30MaskedJen.masked_jen) forces a collision with the     *)
(*   left light-cone vacuum for ALL transients T >= 0!                        *)
(* ========================================================================== *)

stripStepRight[b_, a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, b - 1]]
  ],
  2^b
];

(* Exact SCC Rank Certificate test for a word w at strip width b *)
(* Returns <|"Certified" -> True/False, "NumNodes" -> ..., "NumSCCs" -> ..., "ActiveSCCs" -> ..., "MaxPeriodMultiplier_m" -> ..., "SubHarmonicPeriods" -> ...|> *)
checkRankCert[w_List, b_Integer] := Module[
  {P = Length[w], nStates = 2^b, nNodes, edges = {}, g, sccs,
   nonTrivSCCs, allCertified = True, maxM = 1, sccPeriods = {}},

  nNodes = P * nStates;
  (* Node index: phi * nStates + r + 1, where phi in 0..P-1, r in 0..2^b-1 *)
  edges = Flatten[Table[
    Module[{a = w[[phi + 1]], phiNext = Mod[phi + 1, P], r0, r1, uIdx},
      uIdx = phi * nStates + r + 1;
      r0 = stripStepRight[b, a, 0, r];
      r1 = stripStepRight[b, a, 1, r];
      If[r0 == r1,
        {DirectedEdge[uIdx, phiNext * nStates + r0 + 1]},
        {DirectedEdge[uIdx, phiNext * nStates + r0 + 1],
         DirectedEdge[uIdx, phiNext * nStates + r1 + 1]}
      ]
    ],
    {phi, 0, P - 1}, {r, 0, nStates - 1}
  ]];

  g = Graph[Range[nNodes], edges];
  sccs = ConnectedComponents[g]; (* In Wolfram, ConnectedComponents on a directed Graph returns Strongly Connected Components! *)

  (* A trajectory can only stay forever in an SCC that has at least one internal edge *)
  Do[
    subG = Subgraph[g, comp];
    If[EdgeCount[subG] > 0,
      (* Check if inside this recurrent SCC, column 1 (bit 0 of r) at white phases is deterministic
         along a modulo-m white-step counter!
         Equivalent graph condition: in subG, if we contract black-phase edges (weight 0) and give
         white-phase edges weight 1, all directed cycles must have weight divisible by some period m,
         and any two nodes in comp at the same white-counter position mod m must agree on bit 0 at white phases! *)
      compSet = AssociationThread[comp -> True];
      (* BFS/DFS in subG to assign white-step distance d(u) from First[comp] and find cycle GCD *)
      root = First[comp];
      dist = <||>;
      dist[root] = 0;
      queue = {root};
      cycleDiffs = {};
      While[Length[queue] > 0,
        u = First[queue];
        queue = Rest[queue];
        phiU = Quotient[u - 1, nStates];
        stepWeight = If[w[[phiU + 1]] == 0, 1, 0];
        outVerts = VertexOutComponent[subG, {u}, {1}];
        Do[
          If[!KeyExistsQ[dist, v],
            dist[v] = dist[u] + stepWeight;
            AppendTo[queue, v],
            diff = Abs[dist[u] + stepWeight - dist[v]];
            If[diff > 0, AppendTo[cycleDiffs, diff]];
          ],
          {v, outVerts}
        ];
      ];
      mCand = If[Length[cycleDiffs] == 0, 1, GCD @@ cycleDiffs];
      If[mCand == 0, mCand = 1];

      (* Now check if at every white node u in comp, bit 0 of r_u depends ONLY on Mod[dist[u], mCand] *)
      whiteNodes = Select[comp, w[[Quotient[# - 1, nStates] + 1]] == 0 &];
      posToBit0 = GroupBy[whiteNodes, Mod[dist[#], mCand] & -> (BitGet[Mod[# - 1, nStates], 0] &)];
      consistent = AllTrue[Values[posToBit0], Length[Union[#]] == 1 &];

      If[!consistent,
        allCertified = False;
        Break[],
        (* Find minimal divisor m of mCand that already makes the white output word periodic *)
        AppendTo[sccPeriods, mCand];
        maxM = Max[maxM, mCand];
      ];
    ],
    {comp, sccs}
  ];

  <|
    "Certified" -> allCertified,
    "NumNodes" -> nNodes,
    "NumSCCs" -> Length[sccs],
    "RecurrentSCCs" -> Length[sccPeriods],
    "MaxSubHarmonicMultiplier_m" -> maxM,
    "SCCMultipliers" -> Union[sccPeriods]
  |>
];

Print["=================================================================="];
Print["1. VALIDATING RANK CERTIFICATE SCANNER ON KNOWN PRIZEKIT EXAMPLES"];
Print["=================================================================="];

(* Test 0^6 1 1 at b = 6 (PrizeKit theorem not_eventually_00000011) *)
w0611 = {0, 0, 0, 0, 0, 0, 1, 1};
res0611 = checkRankCert[w0611, 6];
Print["Word 0^6 11 (b=6): ", res0611];

(* Test 0^9 1 0 1 at b = 7 (PrizeKit theorem not_eventually_000000000101) *)
w09101 = {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1};
res09101 = checkRankCert[w09101, 7];
Print["Word 0^9 101 (b=7): ", res09101];

Print["\n=================================================================="];
Print["2. TESTING SUB-HARMONIC RANK CERTIFICATES ON THE 'MISSING' FAMILY 0^q 101"];
Print["   (Where Bitmask stripCert Failed Because m_t Cycles with m > 1!)"];
Print["=================================================================="];

(* Test 0^q 101 at strip widths b = 7 and b = 8 (Dalí Cross) for q = 7..26 *)
Do[
  w = Join[ConstantArray[0, q], {1, 0, 1}];
  res7 = checkRankCert[w, 7];
  res8 = checkRankCert[w, 8];
  Print["q = ", q, " (0^", q, " 101, P=", q + 3, "): ",
        "b=7 -> Certified=", res7["Certified"], " (m in ", res7["SCCMultipliers"], ", #SCCs=", res7["NumSCCs"], ") | ",
        "b=8 (Dalí Cross) -> Certified=", res8["Certified"], " (m in ", res8["SCCMultipliers"], ", #SCCs=", res8["NumSCCs"], ")"],
  {q, 7, 25}
];

Print["\n=================================================================="];
Print["3. SCANNING ALL LENGTH <= 4 SUFFIX FAMILIES 0^q ++ u AT b=8 (DALI CROSS)"];
Print["   AT THE 4 ROOTS-OF-UNITY STABILIZATION RESIDUES q in {22, 23, 24, 25}"];
Print["=================================================================="];

candidateU4 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 4}
], 1];

Do[
  uStr = StringJoin[ToString /@ u];
  resList = Table[checkRankCert[Join[ConstantArray[0, q], u], 8], {q, {22, 23, 24, 25}}];
  allPass = AllTrue[resList, #["Certified"] &];
  mults = Union @@ (#["SCCMultipliers"] & /@ resList);
  Print["Family 0^q ++ ", uStr, " (q in {22..25}, b=8): AllCertified = ", allPass,
        ", Sub-Harmonic Multipliers m = ", mults],
  {u, candidateU4}
];
