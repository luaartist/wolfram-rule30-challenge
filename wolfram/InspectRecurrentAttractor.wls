(* ::Package:: *)
(* Inspect the exact Recurrent SCC Attractor States in the b=8 Dalí Cross *)
(* Why does #SCCs(0^q 101, b=8) grow by EXACTLY +248 per white step for all q >= 14? *)
(* Because 256 - 248 = 8 states per white phase live in the Recurrent Attractor! *)

stripStepRight[b_, a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, b - 1]]
  ],
  2^b
];

inspectRecurrentSCCs[w_List, b_Integer] := Module[
  {P = Length[w], nStates = 2^b, nNodes, edges, g, sccs, recSCCs = {}},
  nNodes = P * nStates;
  edges = Flatten[Table[
    Module[{a = w[[phi + 1]], phiNext = Mod[phi + 1, P], r0, r1, uIdx},
      uIdx = phi * nStates + r + 1;
      r0 = stripStepRight[b, a, 0, r];
      r1 = stripStepRight[b, a, 1, r];
      Union[{
        DirectedEdge[uIdx, phiNext * nStates + r0 + 1],
        DirectedEdge[uIdx, phiNext * nStates + r1 + 1]
      }]
    ],
    {phi, 0, P - 1}, {r, 0, nStates - 1}
  ]];
  g = Graph[Range[nNodes], edges];
  sccs = ConnectedComponents[g];
  Do[
    subG = Subgraph[g, comp];
    If[EdgeCount[subG] > 0,
      (* Group nodes in this recurrent SCC by phase phi *)
      byPhase = GroupBy[comp, Quotient[# - 1, nStates] & -> (Mod[# - 1, nStates] &)];
      AppendTo[recSCCs, <|
        "TotalNodesInSCC" -> Length[comp],
        "NodesPerPhase" -> (Length /@ KeySort[byPhase]),
        "StatesAtPhase0" -> Sort[Lookup[byPhase, 0, {}]],
        "StatesAtLastWhitePhase" -> Sort[Lookup[byPhase, P - 4, {}]]
      |>];
    ],
    {comp, sccs}
  ];
  recSCCs
];

Print["=== 1. RECURRENT ATTRACTOR SCCs FOR 0^q 101 AT b=8 (q = 14, 15, 22, 23, 24, 25) ==="];
Do[
  w = Join[ConstantArray[0, q], {1, 0, 1}];
  recs = inspectRecurrentSCCs[w, 8];
  Print["q = ", q, " (P = ", q + 3, "): #RecurrentSCCs = ", Length[recs]];
  Do[
    Print["   SCC #", i, ": TotalNodes = ", recs[[i]]["TotalNodesInSCC"],
          ", StatesAtPhase0 = ", recs[[i]]["StatesAtPhase0"],
          ", MaxStatesInAnyPhase = ", Max[Values[recs[[i]]["NodesPerPhase"]]]],
    {i, 1, Length[recs]}
  ],
  {q, {14, 15, 22, 23, 24, 25}}
];

Print["\n=== 2. SCANNING ALL LENGTH <= 5 SUFFIXES u FOR SUB-HARMONIC RANK CERTIFICATES AT b=8 ==="];
candidateU5 = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 5}
], 1];

(* Fast checkRankCert *)
fastCheckRankCert[w_List, b_Integer] := Module[
  {P = Length[w], nStates = 2^b, nNodes, edges, g, sccs, allCertified = True, sccMults = {}},
  nNodes = P * nStates;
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
  sccs = ConnectedComponents[g];
  Do[
    If[Length[comp] > 1,
      subG = Subgraph[g, comp];
      If[EdgeCount[subG] > 0,
        root = First[comp];
        dist = <||>; dist[root] = 0; queue = {root}; cycleDiffs = {};
        While[Length[queue] > 0,
          u = First[queue]; queue = Rest[queue];
          phiU = Quotient[u - 1, nStates];
          stepW = If[w[[phiU + 1]] == 0, 1, 0];
          Do[
            If[!KeyExistsQ[dist, v],
              dist[v] = dist[u] + stepW; AppendTo[queue, v],
              diff = Abs[dist[u] + stepW - dist[v]];
              If[diff > 0, AppendTo[cycleDiffs, diff]]
            ],
            {v, VertexOutComponent[subG, {u}, {1}]}
          ];
        ];
        mCand = If[Length[cycleDiffs] == 0, 1, GCD @@ cycleDiffs];
        whiteNodes = Select[comp, w[[Quotient[# - 1, nStates] + 1]] == 0 &];
        posToBit0 = GroupBy[whiteNodes, Mod[dist[#], mCand] & -> (BitGet[Mod[# - 1, nStates], 0] &)];
        If[!AllTrue[Values[posToBit0], Length[Union[#]] == 1 &],
          allCertified = False; Break[],
          AppendTo[sccMults, mCand]
        ];
      ];
    ],
    {comp, sccs}
  ];
  {allCertified, Union[sccMults]}
];

rankFamilies = {};
Do[
  uStr = StringJoin[ToString /@ u];
  checks = Table[fastCheckRankCert[Join[ConstantArray[0, q], u], 8], {q, {22, 23, 24, 25}}];
  If[AllTrue[checks, First],
    mults = Union @@ (Last /@ checks);
    AppendTo[rankFamilies, <|"u" -> uStr, "Multipliers" -> mults|>];
    Print["RANK-CERTIFIED FAMILY (b=8): 0^q ++ ", uStr, " -> Multipliers m at q in {22..25}: ", mults];
  ],
  {u, candidateU5}
];
Print["Total length <= 5 families certified by Dalí Cross Rank Certificates: ", Length[rankFamilies], " / ", Length[candidateU5]];
