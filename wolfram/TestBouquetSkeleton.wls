(* ::Package:: *)
(* Check which phases have bit 0 (column 1) or bits 0..2 locked in the main recurrent SCC
   of individual short blocks {0011, 00011, 00111} and the Bouquet Semigroup <0011, 00011, 00111> *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

inspectWordSkeleton[w_, K_] := Module[
  {P = Length[w], V, edges = {}, g, sccs, adj, recSCCs, mainSCC, byPhi},
  V = Range[0, P * 2^K - 1];
  Do[
    Do[
      v = phi * 2^K + s;
      v0 = Mod[phi + 1, P] * 2^K + stepRow[K, w[[phi + 1]], s];
      v1 = Mod[phi + 1, P] * 2^K + stepRow[K, w[[phi + 1]], s + 2^K];
      AppendTo[edges, {v, v0}];
      If[v1 != v0, AppendTo[edges, {v, v1}]],
      {s, 0, 2^K - 1}
    ],
    {phi, 0, P - 1}
  ];
  g = Graph[V, DirectedEdge @@@ edges];
  adj = GroupBy[edges, First -> Last];
  sccs = ConnectedComponents[g];
  recSCCs = Select[sccs, Length[#] > 1 || MemberQ[Lookup[adj, #[[1]], {}], #[[1]]] &];
  mainSCC = First[SortBy[recSCCs, -Length[#] &]];
  Table[
    states = Mod[Select[mainSCC, Quotient[#, 2^K] == phi &], 2^K];
    <|"phi" -> phi, "c" -> w[[phi + 1]], "numStates" -> Length[states],
      "col1" -> Union[BitGet[#, 0] & /@ states],
      "col2" -> Union[BitGet[#, 1] & /@ states],
      "col3" -> Union[BitGet[#, 2] & /@ states]|>,
    {phi, 0, P - 1}
  ]
];

Print["=== Part 1: Single Short-Block Forced Skeletons (K = 7) ==="];
Do[
  Print["Word ", w, ": ", inspectWordSkeleton[w, 7]],
  {w, {{0,0,1,1}, {0,0,0,1,1}, {0,0,1,1,1}}}
];

Print["\n=== Part 3: Bouquet Semigroup <0011, 00011> (and <0^q 11 : q >= 2>) Forced Skeleton (K = 6, 7, 8) ==="];
driverBit2 = <|0->0, 1->0, 2->1, 3->1, 4->0, 5->0, 6->0, 7->1, 8->1|>;
nextPhases2 = <|0->{1}, 1->{2}, 2->{3}, 3->{0, 4}, 4->{5}, 5->{6}, 6->{7}, 7->{8}, 8->{0, 4}|>;

Do[
  V = Range[0, 9 * 2^K - 1];
  edges = {};
  Do[
    c = driverBit2[phi];
    Do[
      v = phi * 2^K + s;
      s0 = stepRow[K, c, s];
      s1 = stepRow[K, c, s + 2^K];
      Do[
        AppendTo[edges, {v, pNext * 2^K + s0}];
        If[s1 != s0, AppendTo[edges, {v, pNext * 2^K + s1}]],
        {pNext, nextPhases2[phi]}
      ],
      {s, 0, 2^K - 1}
    ],
    {phi, 0, 8}
  ];
  g = Graph[V, DirectedEdge @@@ edges];
  adj = GroupBy[edges, First -> Last];
  sccs = ConnectedComponents[g];
  recSCCs = Select[sccs, Length[#] > 1 || MemberQ[Lookup[adj, #[[1]], {}], #[[1]]] &];
  Print["Bouquet <0011, 00011> K=", K, " numRecSCCs=", Length[recSCCs], " sizes=", Length /@ recSCCs];
  Do[
    comp = recSCCs[[idx]];
    Print["  SCC #", idx, " (size=", Length[comp], "):"];
    Do[
      states = Mod[Select[comp, Quotient[#, 2^K] == phi &], 2^K];
      If[Length[states] > 0,
        Print["    phi=", phi, " (c=", driverBit2[phi], "): |S|=", Length[states],
          " col1=", Union[BitGet[#, 0] & /@ states],
          " col2=", Union[BitGet[#, 1] & /@ states]]
      ],
      {phi, 0, 8}
    ],
    {idx, 1, Length[recSCCs]}
  ],
  {K, 6, 7}
];

