(* ::Package:: *)
(* Move B: Exact Counter-Certificate (m(r) >= 1) Analysis for Short Blocks
   {0011, 00011, 00111}, Mixed Words, and the Bouquet Semigroup <T_0011, T_00011, T_00111> *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

(* Check if a directed graph with vertex list V, edges E, white-indicator isWhite[v],
   and bit0[v] admits a Counter Certificate on every recurrent SCC *)
checkGraphCounterCert[V_, edges_, isWhiteAssoc_, bit0Assoc_] := Module[
  {g, sccs, adj, recSCCs, results, allPass = True},
  g = Graph[V, DirectedEdge @@@ edges];
  adj = GroupBy[edges, First -> Last];
  sccs = ConnectedComponents[g];
  recSCCs = Select[sccs, Function[comp,
    Length[comp] > 1 || MemberQ[Lookup[adj, comp[[1]], {}], comp[[1]]]
  ]];
  results = Table[
    Module[{compSet, v0, pos, queue, head, u, nbrs, delta, M = 0, whiteNodes, byRes, ok, minPeriod},
      compSet = AssociationThread[comp -> True];
      v0 = comp[[1]];
      pos = <|v0 -> 0|>;
      queue = {v0};
      head = 1;
      While[head <= Length[queue],
        u = queue[[head]]; head++;
        delta = If[isWhiteAssoc[u], 1, 0];
        nbrs = Select[Lookup[adj, u, {}], KeyExistsQ[compSet, #] &];
        Do[
          If[!KeyExistsQ[pos, v],
            pos[v] = pos[u] + delta;
            AppendTo[queue, v],
            M = GCD[M, Abs[pos[u] + delta - pos[v]]]
          ],
          {v, nbrs}
        ]
      ];
      whiteNodes = Select[comp, isWhiteAssoc[#] &];
      If[M == 0,
        ok = True; minPeriod = 1,
        byRes = GroupBy[whiteNodes, Mod[pos[#], M] &];
        ok = AllTrue[Values[byRes], Length[Union[ bit0Assoc /@ # ]] <= 1 &];
        minPeriod = M
      ];
      If[!ok, allPass = False];
      <|"size" -> Length[comp], "M" -> M, "certified" -> ok|>
    ],
    {comp, recSCCs}
  ];
  <|"numRecSCCs" -> Length[recSCCs], "allCertified" -> allPass, "sccs" -> results|>
];

(* Build single-word phase-state graph at width K *)
testSingleWord[w_, K_] := Module[
  {P = Length[w], V, edges = {}, isWhite = <||>, bit0 = <||>, v, vNext0, vNext1},
  V = Range[0, P * 2^K - 1];
  Do[
    Do[
      v = phi * 2^K + s;
      isWhite[v] = (w[[phi + 1]] == 0);
      bit0[v] = BitGet[s, 0];
      vNext0 = Mod[phi + 1, P] * 2^K + stepRow[K, w[[phi + 1]], s];
      vNext1 = Mod[phi + 1, P] * 2^K + stepRow[K, w[[phi + 1]], s + 2^K];
      AppendTo[edges, {v, vNext0}];
      If[vNext1 != vNext0, AppendTo[edges, {v, vNext1}]],
      {s, 0, 2^K - 1}
    ],
    {phi, 0, P - 1}
  ];
  checkGraphCounterCert[V, edges, isWhite, bit0]
];

Print["=== Part 1: Single Short-Block Words & Mixed Words Counter-Cert Check ==="];
words = <|
  "0011" -> {0,0,1,1},
  "00011" -> {0,0,0,1,1},
  "00111" -> {0,0,1,1,1},
  "001100011" -> {0,0,1,1,0,0,0,1,1},
  "001100111" -> {0,0,1,1,0,0,1,1,1},
  "0001100111" -> {0,0,0,1,1,0,0,1,1,1}
|>;

Do[
  Do[
    res = testSingleWord[words[name], K];
    Print["Word=", name, " K=", K, " numRecSCCs=", res["numRecSCCs"],
      " allCertified=", res["allCertified"], " sccs=", res["sccs"]];
    If[res["allCertified"], Break[]],
    {K, 4, 8}
  ],
  {name, Keys[words]}
];

Print["\n=== Part 2: Bouquet Semigroup <0011, 00011, 00111> Counter-Cert Check ==="];
(* 12 driver phases:
   0..2: 0011 internal, 3: last 1 of 0011 (branches to {0, 4, 8})
   4..7: 00011 internal, 8: last 1 of 00011 (branches to {0, 4, 8})
   9..11: 00111 internal... wait: 0..3 is 4 phases, 4..8 is 5 phases, 9..13 is 5 phases -> 14 phases total! *)
driverBit = <|
  0->0, 1->0, 2->1, 3->1,
  4->0, 5->0, 6->0, 7->1, 8->1,
  9->0, 10->0, 11->1, 12->1, 13->1
|>;
nextPhases = <|
  0->{1}, 1->{2}, 2->{3}, 3->{0, 4, 9},
  4->{5}, 5->{6}, 6->{7}, 7->{8}, 8->{0, 4, 9},
  9->{10}, 10->{11}, 11->{12}, 12->{13}, 13->{0, 4, 9}
|>;

Do[
  V = Range[0, 14 * 2^K - 1];
  edges = {};
  isWhite = <||>;
  bit0 = <||>;
  Do[
    c = driverBit[phi];
    Do[
      v = phi * 2^K + s;
      isWhite[v] = (c == 0);
      bit0[v] = BitGet[s, 0];
      s0 = stepRow[K, c, s];
      s1 = stepRow[K, c, s + 2^K];
      Do[
        AppendTo[edges, {v, pNext * 2^K + s0}];
        If[s1 != s0, AppendTo[edges, {v, pNext * 2^K + s1}]],
        {pNext, nextPhases[phi]}
      ],
      {s, 0, 2^K - 1}
    ],
    {phi, 0, 13}
  ];
  resB = checkGraphCounterCert[V, edges, isWhite, bit0];
  Print["Bouquet <0011,00011,00111> K=", K, " numRecSCCs=", resB["numRecSCCs"],
    " allCertified=", resB["allCertified"], " sccs=", resB["sccs"]],
  {K, 4, 7}
];
