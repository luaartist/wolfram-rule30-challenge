(* CheckQ01SubsetDFA.wls
   Compute the exact reachable DFA of subset states S under
   advanceS[S, 0] and advanceS[S, 1] starting from fullSet K!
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

buildSubsetDFA[K_] := Module[
  {step0, step1, twoStepMask, filterMask, advanceS, fullMask,
   visited, queue, edges = {}, S, S0, S1, g, sccs},

  step0 = Table[{step[K, 0, 0, r], step[K, 0, 1, r]}, {r, 0, 2^K - 1}];
  step1 = Table[{step[K, 1, 0, r], step[K, 1, 1, r]}, {r, 0, 2^K - 1}];
  twoStepMask = Table[
    Module[{m = 0, m1 = step0[[r + 1]]},
      Do[Do[m = BitSet[m, u], {u, step1[[v + 1]]}], {v, m1}]; m
    ],
    {r, 0, 2^K - 1}
  ];
  filterMask[0] = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];
  filterMask[1] = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, 2^K - 1}];

  advanceS[Sm_, b_] := Module[{Sf = BitAnd[Sm, filterMask[b]], out = 0},
    Do[If[BitGet[Sf, r] == 1, out = BitOr[out, twoStepMask[[r + 1]]]], {r, 0, 2^K - 1}];
    out
  ];

  fullMask = 2^(2^K) - 1;
  visited = <|fullMask -> 1|>;
  queue = {fullMask};

  While[Length[queue] > 0 && Length[visited] < 2000,
    S = First[queue]; queue = Rest[queue];
    Do[
      If[BitAnd[S, filterMask[b]] != 0,
        Sn = advanceS[S, b];
        If[!KeyExistsQ[visited, Sn],
          visited[Sn] = Length[visited] + 1;
          AppendTo[queue, Sn];
        ];
        AppendTo[edges, DirectedEdge[visited[S], visited[Sn], b]];
      ],
      {b, {0, 1}}
    ];
  ];

  g = Graph[Values[visited], DirectedEdge[#[[1]], #[[2]]] & /@ edges];
  sccs = Select[ConnectedComponents[g], Length[#] > 1 &];
  adjFull = Normal[AdjacencyMatrix[g]];
  rhoFull = Max[Abs[Eigenvalues[N[adjFull]]]];
  Print["K = ", K, " | #DFA states = ", Length[visited],
        " | #edges = ", Length[edges],
        " | spectral radius rho_K = ", NumberForm[rhoFull, 6],
        " | entropy h_K = ", NumberForm[Log2[rhoFull], 5],
        " | SCC sizes = ", Length /@ sccs];
];

Do[buildSubsetDFA[K], {K, 2, 12}];
