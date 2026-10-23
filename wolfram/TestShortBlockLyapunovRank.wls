(* TestShortBlockLyapunovRank.wls:
   Tests Move B: Does the bouquet product graph G_driver x {0..2^K - 1}
   for the short-block semigroup <0011, 00011, 00111> admit a Joint Lyapunov
   Rank / Counter Certificate at K = 6, 7, 8, 9?
*)

analyzeBouquetSemigroup[K_, blocks_List] := Module[
  {NStates = 2^K, stripStepRight, phaseList, nPhases, edges = {},
   g, sccs, recSCCs, sccSummary},

  stripStepRight[a_, z_, r_] := Mod[
    BitXor[
      BitOr[BitShiftLeft[r, 1], a],
      BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
    ],
    NStates
  ];

  (* Build the bouquet driver graph:
     Vertex {0, 0} is the shared block boundary.
     For block idx b in 1..Length[blocks], internal phases are {b, j} for j = 2..Length[blocks[[b]]].
     At {0, 0}, for EACH block b, it reads blocks[[b, 1]] and transitions to {b, 2}.
     At {b, j} (j < L_b), it reads blocks[[b, j]] and transitions to {b, j+1}.
     At {b, L_b}, it reads blocks[[b, L_b]] and transitions back to {0, 0}.
  *)
  Do[
    blk = blocks[[b]];
    L = Length[blk];
    Do[
      (* From {0, 0, r} under blk[[1]] -> {b, 2, r'} *)
      r0 = stripStepRight[blk[[1]], 0, r];
      r1 = stripStepRight[blk[[1]], 1, r];
      AppendTo[edges, {0, 0, r} -> {b, 2, r0}];
      If[r1 != r0, AppendTo[edges, {0, 0, r} -> {b, 2, r1}]];

      (* Internal steps j = 2 .. L-1 *)
      Do[
        rj0 = stripStepRight[blk[[j]], 0, r];
        rj1 = stripStepRight[blk[[j]], 1, r];
        AppendTo[edges, {b, j, r} -> {b, j + 1, rj0}];
        If[rj1 != rj0, AppendTo[edges, {b, j, r} -> {b, j + 1, rj1}]];
        , {j, 2, L - 1}
      ];

      (* Last step j = L back to {0, 0, r'} *)
      rL0 = stripStepRight[blk[[L]], 0, r];
      rL1 = stripStepRight[blk[[L]], 1, r];
      AppendTo[edges, {b, L, r} -> {0, 0, rL0}];
      If[rL1 != rL0, AppendTo[edges, {b, L, r} -> {0, 0, rL1}]];
      , {r, 0, NStates - 1}
    ];
    , {b, 1, Length[blocks]}
  ];

  g = Graph[edges];
  (* In Wolfram, ConnectedComponents[g] on a directed Graph gives strongly connected components! *)
  sccs = ConnectedComponents[g];
  recSCCs = Select[sccs, Length[#] > 1 || EdgeQ[g, First[#] -> First[#]] &];

  (* For each recurrent SCC, check:
     1. Does it contain all 3 blocks (a truly mixed recurrent component) or only 1 block?
     2. At white driver nodes ({0, 0, r} and {b, j, r} where blocks[[b, j]] == 0),
        is bit 0 of r constant at each driver phase within the SCC? *)
  sccSummary = Table[
    Module[{comp = recSCCs[[i]], blocksPresent, byPhase, whitePhasesOk},
      blocksPresent = Union[Select[comp[[All, 1]], # > 0 &]];
      byPhase = GroupBy[comp, Take[#, 2] &];
      (* Check white driver phases: {0,0} is always white since all blocks start with 0;
         {b, j} is white iff blocks[[b, j]] == 0 *)
      whitePhasesOk = AllTrue[Keys[byPhase], Function[ph,
        Module[{isWhite, statesAtPh, bits0},
          isWhite = If[ph == {0, 0}, True, blocks[[ph[[1]], ph[[2]]]] == 0];
          If[!isWhite, True,
            statesAtPh = byPhase[ph][[All, 3]];
            bits0 = Union[BitAnd[#, 1] & /@ statesAtPh];
            Length[bits0] <= 1
          ]
        ]
      ]];
      <|
        "Size" -> Length[comp],
        "Blocks" -> blocksPresent,
        "PhaseConst(m=1)" -> whitePhasesOk,
        "BoundaryStates" -> If[KeyExistsQ[byPhase, {0, 0}], Sort[byPhase[{0, 0}][[All, 3]]], {}]
      |>
    ],
    {i, 1, Length[recSCCs]}
  ];

  Print["=== Bouquet Semigroup Analysis at K = ", K, " (Total vertices = ", VertexCount[g], ") ==="];
  Print["Total SCCs: ", Length[sccs], " | Recurrent SCCs: ", Length[recSCCs]];
  Do[
    Print["  RecSCC #", i, ": ", Normal[sccSummary[[i]]]],
    {i, 1, Length[sccSummary]}
  ];
];

blocks3 = {{0, 0, 1, 1}, {0, 0, 0, 1, 1}, {0, 0, 1, 1, 1}};
Do[analyzeBouquetSemigroup[k, blocks3], {k, {6, 7, 8}}];
