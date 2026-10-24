(* CheckQ01SubsetDFA_Sparse.wls
   Use sparse sorted integer lists for subsets S so we can push K = 12, 13, 14, 15, 16
   in seconds and watch the SCCs fracture and the entropy h_K drop!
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

buildSparseDFA[K_, maxStates_: 5000] := Module[
  {step0, step1, twoStepList, initS, visited, queue, edges = {},
   S, Sf, Sn, g, sccs, adjFull, rhoFull, maxCard = 0},

  step0 = Table[{step[K, 0, 0, r], step[K, 0, 1, r]}, {r, 0, 2^K - 1}];
  step1 = Table[{step[K, 1, 0, r], step[K, 1, 1, r]}, {r, 0, 2^K - 1}];
  twoStepList = Table[
    Union[Flatten[step1[[# + 1]] & /@ step0[[r + 1]]]],
    {r, 0, 2^K - 1}
  ];

  (* Note: at step 0, fullSet K transitions under b=0 (odd r) and b=1 (even r) *)
  initS = Range[0, 2^K - 1];
  visited = <|initS -> 1|>;
  queue = {initS};

  While[Length[queue] > 0 && Length[visited] < maxStates,
    S = First[queue]; queue = Rest[queue];
    If[Length[S] < 2^K, maxCard = Max[maxCard, Length[S]]];
    Do[
      (* b = 0 => BitGet[r, 0] == 1 (odd r); b = 1 => BitGet[r, 0] == 0 (even r) *)
      Sf = Select[S, BitAnd[#, 1] == (1 - b) &];
      If[Length[Sf] > 0,
        Sn = Union[Flatten[twoStepList[[# + 1]] & /@ Sf]];
        If[!KeyExistsQ[visited, Sn],
          visited[Sn] = Length[visited] + 1;
          AppendTo[queue, Sn];
        ];
        AppendTo[edges, {visited[S], visited[Sn], b}];
      ],
      {b, {0, 1}}
    ];
  ];

  g = Graph[Values[visited], DirectedEdge[#[[1]], #[[2]]] & /@ edges];
  sccs = Select[ConnectedComponents[g], Length[#] > 1 &];
  sccRhos = Sort[Table[
    Module[{sub = Subgraph[g, comp], adj},
      adj = Normal[AdjacencyMatrix[sub]];
      {Length[comp], Max[Abs[Eigenvalues[N[adj]]]]}
    ],
    {comp, sccs}
  ], #1[[2]] > #2[[2]] &];
  rhoFull = If[Length[sccRhos] > 0, sccRhos[[1, 2]], 1.0];
  Print["K = ", K, " | #DFA = ", Length[visited],
        " (max|S|=", maxCard, ")",
        " | #edges = ", Length[edges],
        " | rho_K = ", NumberForm[rhoFull, 6],
        " | h_K = ", NumberForm[Log2[rhoFull], 5],
        " | SCCs (size, rho) = ", Map[{#[[1]], NumberForm[#[[2]], 4]} &, sccRhos]];
];

Do[buildSparseDFA[K], {K, 10, 15}];
