(* TestShortBlockSemigroup.wls:
   Uses the exact stripStepRight / imageW / imageB bitwise operators on K=8
   to test:
   1. Joint Semigroup Contraction of short blocks {0011, 00011, 00111}
   2. Larger short-block alphabet {011, 0011, 00011, 0111, 00111, 000111}
   3. Full Tube(0 -> 0) and S1 fixed-point structure for the 6 zeroSplit families
   4. Remaining 6 suffixes at K=8, 9: 111, 10101, 11001, 100001, 110001, 111101
*)

K = 8; NStates = 2^K;
stripStepRight[a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  NStates
];

WStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[0, 0, r]], BitShiftLeft[1, stripStepRight[0, 1, r]]], {r, 0, NStates - 1}];
BStepMask = Table[BitOr[BitShiftLeft[1, stripStepRight[1, 0, r]], BitShiftLeft[1, stripStepRight[1, 1, r]]], {r, 0, NStates - 1}];

imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
preW[S_Integer] := Sum[If[BitAnd[WStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
preB[S_Integer] := Sum[If[BitAnd[BStepMask[[r + 1]], S] != 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];
popCount[S_Integer] := DigitCount[S, 2, 1];
maskToList[S_Integer] := Select[Range[0, NStates - 1], BitGet[S, #] == 1 &];

bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;
colConstAny[S_Integer] := subsetB[S, bit0ZeroMask] || subsetB[S, bit0OneMask];

fullSet = 2^NStates - 1;
nonZeroSet = fullSet - 1;

Print["=== PART 1: JOINT SEMIGROUP CONTRACTION OF SHORT BLOCKS {0011, 00011, 00111} (K=8) ==="];
b1 = {0, 0, 1, 1};
b2 = {0, 0, 0, 1, 1};
b3 = {0, 0, 1, 1, 1};
blocks3 = {b1, b2, b3};

(* First check each individual block as a periodic word! *)
Do[
  s0 = Nest[applyWord[blk, #] &, fullSet, 10];
  s1 = applyWord[blk, s0];
  Print["Single block ", Row[blk], ": |S0| after 10 periods = ", popCount[s0],
    ", invariant? ", subsetB[s1, s0],
    ", states = ", maskToList[s0]];
  , {blk, blocks3}
];

(* Now explore the joint semigroup of subsets reachable from fullSet under arbitrary sequences of {b1, b2, b3} *)
queue = {fullSet};
visited = <|fullSet -> 0|>;
edges = {};

While[Length[queue] > 0 && Length[visited] < 1000,
  curr = First[queue];
  queue = Rest[queue];
  d = visited[curr];
  Do[
    nxt = applyWord[blk, curr];
    If[!KeyExistsQ[visited, nxt],
      visited[nxt] = d + 1;
      AppendTo[queue, nxt];
    ];
    AppendTo[edges, curr -> nxt],
    {blk, blocks3}
  ];
];

allSets = Keys[visited];
Print["Total distinct subsets reachable from fullSet under {0011, 00011, 00111}: ", Length[allSets]];
Print["Subset popCount distribution: ", Tally[popCount /@ allSets] // Sort];

gSub = Graph[allSets, DeleteDuplicates[edges]];
sccs = ConnectedComponents[gSub, "Strong"];
termSCCs = Select[sccs, Module[{comp = #},
  AllTrue[comp, Function[u, AllTrue[AdjacencyList[gSub, u], MemberQ[comp, #] &]]]
] &];

Print["Terminal SCCs count: ", Length[termSCCs], ", sizes: ", Length /@ termSCCs];
If[Length[termSCCs] > 0,
  comp = First[termSCCs];
  unionMask = BitOr @@ comp;
  interMask = BitAnd @@ comp;
  Print["  Terminal SCC subset popCounts: ", Tally[popCount /@ comp] // Sort];
  Print["  Union of all subsets in Terminal SCC has size: ", popCount[unionMask], " -> ", maskToList[unionMask]];
  Print["  Intersection of all subsets in Terminal SCC has size: ", popCount[interMask], " -> ", maskToList[interMask]];
  (* Check internal phases across all subsets in the terminal SCC *)
  phaseMasks = Union @@ Table[
    Most[FoldList[If[#2 == 1, imageB[#1], imageW[#1]] &, s, blk]],
    {s, comp}, {blk, blocks3}
  ];
  Print["  Total internal phase masks in Terminal SCC: ", Length[phaseMasks],
    ", colConst count: ", Count[phaseMasks, _?colConstAny], "/", Length[phaseMasks]];
];

Print["\n=== PART 2: WHAT IF WE REMOVE {0} (nonZeroSet) OR INTERSECT THE JOINT ATTRACTOR? ==="];
If[Length[termSCCs] > 0,
  comp = First[termSCCs];
  unionMask = BitOr @@ comp;
  (* Build the joint transition graph on the 256 states under b1, b2, b3 *)
  Do[
    blkName = StringJoin[ToString /@ blk];
    (* For each state r in unionMask, what are its transitions under blk inside unionMask? *)
    inUnion = maskToList[unionMask];
    gBlk = Graph[inUnion, Flatten[Table[
      r -> # & /@ Select[maskToList[applyWord[blk, BitShiftLeft[1, r]]], MemberQ[inUnion, #] &],
      {r, inUnion}
    ]]];
    rec = Select[ConnectedComponents[gBlk, "Strong"], Length[#] > 1 || EdgeQ[gBlk, First[#] -> First[#]] &];
    Print["  Block ", blkName, " recurrent SCCs inside joint union: ", rec];
    , {blk, blocks3}
  ];
];

Print["\n=== PART 3: CHECKING FIXED-POINT STRUCTURE OF nonZeroSet FOR THE 6 zeroSplit FAMILIES ==="];
W13nz = Nest[imageW, nonZeroSet, 13];
Print["Is W13(nonZeroSet) equal to W13(fullSet)? ", W13nz == Nest[imageW, fullSet, 13]];
Do[
  uStr = StringJoin[ToString /@ u];
  w22 = Join[ConstantArray[0, 22], u];
  (* Wait: after 1 period of w_q on fullSet, we get S1(u) = applyWord[u, W13].
     Then we remove state 0 from S1(u): S1nz = BitAnd[S1(u), nonZeroSet].
     What is iterWhite 8 22 S1nz? Is it a fixed point of imageW?! *)
  W13 = Nest[imageW, fullSet, 13];
  S1 = applyWord[u, W13];
  S1nz = BitAnd[S1, nonZeroSet];
  W22nz = Nest[imageW, S1nz, 22];
  S0nz = applyWord[u, W22nz];
  W22S0nz = Nest[imageW, S0nz, 22];
  (* Also check backward preimage from {0} (mask 1) under u and then preW *)
  bwdU = Fold[If[#2 == 1, preB[#1], preW[#1]] &, 1, Reverse[u]];
  bwdW13 = Nest[preW, bwdU, 13];
  Print["u = ", uStr,
    ": imageW(W22nz)==W22nz? ", imageW[W22nz] == W22nz,
    ", subsetB(S0nz, nonZeroSet)? ", subsetB[S0nz, nonZeroSet],
    ", W22(S0nz)==W22nz? ", W22S0nz == W22nz,
    ", popCount(S0nz)=", popCount[S0nz],
    ", popCount(bwdU)=", popCount[bwdU],
    ", preW^8(1)=", maskToList[Nest[preW, 1, 8]]];
  , {u, {{1, 0, 1}, {1, 1, 1, 1}, {1, 0, 0, 0, 1}, {1, 1, 1, 0, 1}, {1, 1, 1, 1, 1}, {1, 0, 1, 1, 0, 1}}}
];
