(* ::Package:: *)
(* TestTriad27QutritCube.wls *)
(* Tests the 3 -> 9 -> 27 Triad Cube & Qutrit {0, 1, *} Color Grouping *)
(* and checks Leftward Triangle propagation + Cheeger/Holonomy Frustration *)

Print["=== 1. TRIAD OF 3 BLOCKS & 3 -> 9 -> 27 QUTRIT CUBE SKELETON ==="];

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

K = 6;
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);

(* Define the Triad of 3 elementary blocks of three separate lengths: *)
(* Triad A: B1 = {0,0,1,1} (len 4), B2 = {0,0,0,1,1} (len 5), B3 = {0,0,0,0,1,1} (len 6) *)
B1 = {0, 0, 1, 1};
B2 = {0, 0, 0, 1, 1};
B3 = {0, 0, 0, 0, 1, 1};
triad = {B1, B2, B3};

(* Build the 3-Bouquet graph at K=6 *)
(* Vertex: {blockIdx (1..3), phaseIdx (1..Length[B]), state (0..63)} *)
verts = Flatten[Table[{b, p, s}, {b, 1, 3}, {p, 1, Length[triad[[b]]]}, {s, 0, 2^K - 1}], 2];
edges = Flatten[Table[
  Module[{blk = triad[[b]], bit, nextS},
    bit = blk[[p]];
    nextS = If[bit == 1, imgB[[s + 1]], imgW[[s + 1]]];
    If[p < Length[blk],
      Table[DirectedEdge[{b, p, s}, {b, p + 1, ns}], {ns, nextS}],
      (* End of block: can transition to ANY of the 3 triad blocks bNext in {1,2,3}! *)
      Flatten[Table[DirectedEdge[{b, p, s}, {bNext, 1, ns}], {bNext, 1, 3}, {ns, nextS}], 1]
    ]
  ],
  {b, 1, 3}, {p, 1, Length[triad[[b]]]}, {s, 0, 2^K - 1}
]];

G = Graph[verts, edges];
sccs = Select[ConnectedComponents[G, "Weakly" -> False],
  Length[#] > 1 || MemberQ[edges, DirectedEdge[#[[1]], #[[1]]]] &];
sccs = SortBy[sccs, -Length[#] &];

Print["Triad {len 4, len 5, len 6} at K=", K, ": Total vertices = ", Length[verts], ", Recurrent SCC count = ", Length[sccs]];
Print["Recurrent SCC sizes: ", Length /@ sccs];

(* For each SCC, extract the Qutrit Color Grouping {0, 1, *} on Column 1 and Column -1! *)
(* Qutrit encoding: 0 -> locked 0, 1 -> locked 1, "*" -> wildcard {0,1} *)
Do[
  Module[{scc = sccs[[idx]], col1Pattern, colMinus1Skeleton},
    Print["\n--- Recurrent SCC #", idx, " (size ", Length[scc], ") ---"];
    Do[
      Module[{blk = triad[[b]], L = Length[triad[[b]]], c1s, cm1s},
        c1s = Table[
          Union[BitGet[#[[3]], 0] & /@ Select[scc, #[[1]] == b && #[[2]] == p &]],
          {p, 1, L}
        ];
        (* Left handle chiral formula: a_{t,-1} = a_{t+1,0} XOR (a_{t,0} OR a_{t,1}) *)
        (* Note: at phase p < L, a_{t+1,0} is blk[[p+1]]. At p == L, a_{t+1,0} is the first bit of the next block, which is 0 for all 3 blocks! *)
        cm1s = Table[
          Module[{a0 = blk[[p]], aNext0 = If[p < L, blk[[p + 1]], 0], a1Set = c1s[[p]], vals},
            vals = Union[BitXor[aNext0, BitOr[a0, #]] & /@ a1Set];
            If[Length[vals] == 1, vals[[1]], "*"]
          ],
          {p, 1, L}
        ];
        Print["  Block B", b, " ", blk, " (len ", L, "):"];
        Print["    Col +1 (right bit 0): ", c1s];
        Print["    Col -1 Qutrit Skeleton {0,1,*}: ", cm1s];
      ],
      {b, 1, 3}
    ];
  ],
  {idx, 1, Length[sccs]}
];

(* Now check the 27 Cube of 3-block words (3^3 = 27 words) under Leftward Qutrit Deduction ("Sherlock Holmes")! *)
(* If we know Col 0 (center) and Col -1 (qutrit skeleton in {0, 1, *}), what does Rule 30 force on Col -1 and Col -2? *)
(* Wait: Rule 30 at column -1 says: a_{t+1, -1} = a_{t, -2} XOR (a_{t, -1} OR a_{t, 0}) *)
(* So a_{t, -2} = a_{t+1, -1} XOR (a_{t, -1} OR a_{t, 0})! *)
(* Whenever BOTH a_{t, -1} and a_{t+1, -1} are deterministic (not "*"), OR whenever a_{t, 0} == 1 (which makes a_{t,-1} OR a_{t,0} == 1 EVEN IF a_{t,-1} is "*"!!), *)
(* wait: READ THAT AGAIN! *)
(* When a_{t, 0} == 1, (a_{t, -1} OR 1) == 1 REGARDLESS OF WHETHER a_{t, -1} IS "*" OR NOT!! *)
Print["\n=== 2. SHERLOCK HOLMES ABSORPTION LAW ON THE LEFT TRIANGLE ==="];
Print["Wait: In a_{t, -2} = a_{t+1, -1} XOR (a_{t, -1} OR a_{t, 0}):"];
Print["Whenever center bit a_{t, 0} == 1, the OR gate (a_{t, -1} OR 1) = 1 ABSORBS any wildcard '*' at a_{t, -1}!"];

(* Let's compute the exact Qutrit Skeleton for Columns 0, -1, -2, -3, -4 on the 3 blocks B1, B2, B3! *)
(* Since every block in {B1, B2, B3} starts with a_{t,0}=0 and a_{t,-1}='*', followed by deterministic bits, *)
(* let's trace how many wildcards '*' survive at Column -1, -2, -3 across the 27-cube! *)
qutritOr[x_, y_] := Which[x === 1 || y === 1, 1, x === 0 && y === 0, 0, True, "*"];
qutritXor[x_, y_] := Which[x === "*" || y === "*", "*", True, BitXor[x, y]];

stepLeftQutrit[colPrev_, colCurr_] := Module[{N = Length[colCurr]},
  Table[
    qutritXor[colCurr[[Mod[t, N] + 1]], qutritOr[colCurr[[t]], colPrev[[t]]]],
    {t, 1, N}
  ]
];

(* Test on all 27 words in {B1, B2, B3}^3! *)
cube27 = Tuples[{1, 2, 3}, 3];
skelFor[1] = {"*", 0, 0, 1};
skelFor[2] = {"*", 1, 0, 0, 1};
skelFor[3] = {"*", 1, 1, 0, 0, 1};

Print["\nTesting Leftward Qutrit Propagation across the 27 Cube (3^3 triad combinations):"];
Do[
  Module[{w = Flatten[triad[[#]] & /@ tup], c0, cm1, cm2, cm3, cm4},
    c0 = Flatten[triad[[#]] & /@ tup];
    cm1 = Flatten[skelFor /@ tup];
    cm2 = stepLeftQutrit[c0, cm1];
    cm3 = stepLeftQutrit[cm1, cm2];
    cm4 = stepLeftQutrit[cm2, cm3];
    If[MemberQ[{{1,1,1}, {2,2,2}, {3,3,3}, {1,2,3}, {1,2,1}}, tup],
      Print["Triad word ", tup, " (len ", Length[c0], "):"];
      Print["  Col  0: ", c0];
      Print["  Col -1: ", cm1, " (locked ratio: ", Count[cm1, _Integer], "/", Length[cm1], ")"];
      Print["  Col -2: ", cm2, " (locked ratio: ", Count[cm2, _Integer], "/", Length[cm2], ")"];
      Print["  Col -3: ", cm3, " (locked ratio: ", Count[cm3, _Integer], "/", Length[cm3], ")"];
    ]
  ],
  {tup, cube27}
];
