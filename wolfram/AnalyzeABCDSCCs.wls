(* AnalyzeABCDSCCs.wls
   Compute the Strongly Connected Components (SCCs) of the De Bruijn graph
   of allowed {A, B, C, D} block words under the forbidden words at K = 9 and K = 11!
*)

forbK9 = {"AB", "BA", "BC", "AAD", "ACA", "ACB", "ACC", "BDA", "BDC", "CDC", "DCB", "DCD", "DDC", "ADDA", "CCDA", "CCDDA"};
forbK11 = {"AB", "BA", "BC", "AAD", "ACA", "ACB", "ACC", "BDA", "BDC", "CDC", "DCB", "DCD", "DDC", "ADDA", "CCDA", "CCDB", "CDAC", "ADADD", "BBDDA", "CBDDA", "CCDDA", "DDDAC", "AACDDA", "ACDDDA", "BBDDDA", "BDBDDA", "CBDDDA", "CCDDDA", "CDDADD", "DCCAAC"};

alph = {"A", "B", "C", "D"};
validQ[forb_, w_] := !AnyTrue[forb, StringContainsQ[w, #] &];

(* Build De Bruijn graph on allowed words of length k *)
analyzeDeBruijn[forb_, k_] := Module[{verts, edges, g, sccs},
  verts = Select[StringJoin /@ Tuples[alph, k], validQ[forb, #] &];
  edges = Flatten[Table[
    Select[
      Table[
        If[validQ[forb, v <> s], DirectedEdge[v, StringDrop[v, 1] <> s], Nothing],
        {s, alph}
      ],
      # =!= Nothing &
    ],
    {v, verts}
  ]];
  g = Graph[verts, edges];
  sccs = ConnectedComponents[g]; (* Strongly connected components in Wolfram *)
  Print["De Bruijn order k = ", k, " | #verts = ", Length[verts], " | #edges = ", Length[edges]];
  Do[
    sub = Subgraph[g, comp];
    If[EdgeCount[sub] > 0,
      adj = Normal[AdjacencyMatrix[sub]];
      rho = Max[Abs[Eigenvalues[N[adj]]]];
      Print["  Non-trivial SCC (size=", Length[comp], ", edges=", EdgeCount[sub], ", spectral radius=", NumberForm[rho, 4], "): ", comp];
    ],
    {comp, sccs}
  ];
];

Print["=== K = 9 Forbidden Block Subshift ==="];
analyzeDeBruijn[forbK9, 3];
analyzeDeBruijn[forbK9, 4];

Print["\n=== K = 11 Forbidden Block Subshift ==="];
analyzeDeBruijn[forbK11, 5];
