(* ::Package:: *)
(* Exact Wolfram implementation of Rule30StripCertificates.lean:
   stripStep, image, applyWord, iterW, subsetB, colConst, stripCert *)

K = 8;
NStates = 2^K; (* 256 strip states r in {0..255} *)

(* Exact Lean definition (line 119 of Rule30StripCertificates.lean):
   def stripStep (K : Nat) (a z : Bool) (r : Nat) : Nat :=
     (((r <<< 1) ||| a.toNat) ^^^ (r ||| (r >>> 1) ||| (z.toNat <<< (K - 1)))) % 2 ^ K *)
stripStep[K_, a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  2^K
];

(* Precompute image transition tables for W (a=0) and B (a=1) *)
WStepMask = Table[
  BitOr[BitShiftLeft[1, stripStep[K, 0, 0, r]], BitShiftLeft[1, stripStep[K, 0, 1, r]]],
  {r, 0, NStates - 1}
];
BStepMask = Table[
  BitOr[BitShiftLeft[1, stripStep[K, 1, 0, r]], BitShiftLeft[1, stripStep[K, 1, 1, r]]],
  {r, 0, NStates - 1}
];

imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];
imageB[S_Integer] := If[S == 0, 0, BitOr @@ Pick[BStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];

applyWord[u_List, S_Integer] := Fold[If[#2 == 1, imageB[#1], imageW[#1]] &, S, u];
iterW[w_List, k_Integer, S_Integer] := Nest[applyWord[w, #] &, S, k];

fullSet = 2^NStates - 1;
subsetB[S_Integer, Sp_Integer] := BitAnd[S, BitNot[Sp]] == 0;

(* Mask of states r in 0..255 with bit 0 == 0 vs bit 0 == 1 *)
bit0ZeroMask = Sum[If[BitGet[r, 0] == 0, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];
bit0OneMask  = Sum[If[BitGet[r, 0] == 1, BitShiftLeft[1, r], 0], {r, 0, NStates - 1}];

colConst[S_Integer, 0] := subsetB[S, bit0ZeroMask];
colConst[S_Integer, 1] := subsetB[S, bit0OneMask];
colConstAny[S_Integer] := colConst[S, 0] || colConst[S, 1];

stripCert[w_List, k_Integer] := Module[{S0, cur, ok = True},
  S0 = iterW[w, k, fullSet];
  If[!subsetB[applyWord[w, S0], S0], Return[False]];
  cur = S0;
  Do[
    If[w[[phi]] == 0 && !colConstAny[cur], ok = False; Break[]];
    cur = If[w[[phi]] == 1, imageB[cur], imageW[cur]],
    {phi, 1, Length[w]}
  ];
  ok
];

(* 1. Verify the semigroup orbit W^q(B(S)) on the full semigroup of 8-strip subsets *)
Print["=== 1. VERIFYING W^26 == W^22 ON 8-CELL STRIP SUBSETS ==="];
sStart = imageB[fullSet];
wOrbit = NestList[imageW, sStart, 30];
Do[
  For[prev = 0, prev < q, prev++,
    If[wOrbit[[q + 1]] == wOrbit[[prev + 1]],
      Print["From B(fullSet): W^", q, " == W^", prev, " (tail = ", prev, ", period = ", q - prev, ")"];
      Break[];
    ]
  ],
  {q, 1, 30}
];

(* 2. Verify stripCert(0^q ++ {1}, k=2) for q = 10..26 *)
Print["\n=== 2. VERIFYING stripCert(0^q ++ {1}, K=8, k=2) FOR q = 10..26 ==="];
For[q = 10, q <= 26, q++,
  w = Join[ConstantArray[0, q], {1}];
  cert = stripCert[w, 2];
  Print["q = ", q, " (word 0^", q, " 1, period P = ", q + 1, "): stripCert(K=8, k=2) = ", cert];
];

(* 3. Discover NEW infinite families 0^q ++ u (for all q >= q0) where W^26 = W^22 closes the induction! *)
Print["\n=== 3. DISCOVERING NEW INFINITE FAMILIES 0^q ++ u EXCLUDED FOR ALL q >= 22 ==="];
(* Generate candidate binary suffixes u of length 1..6 starting and ending with 1 *)
candidateU = Flatten[Table[
  Select[Tuples[{0, 1}, len], First[#] == 1 && Last[#] == 1 &],
  {len, 1, 6}
], 1];

verifiedInfiniteFamilies = {};
Do[
  (* Check if stripCert(0^q ++ u, k=2) or k=3 holds for all 4 residue classes q in {22, 23, 24, 25} *)
  For[kWarm = 2, kWarm <= 3, kWarm++,
    If[AllTrue[{22, 23, 24, 25}, stripCert[Join[ConstantArray[0, #], u], kWarm] &],
      (* Also find minimum q0 <= 22 such that all q in q0..25 pass *)
      q0 = 22;
      While[q0 > 1 && stripCert[Join[ConstantArray[0, q0 - 1], u], kWarm], q0--];
      AppendTo[verifiedInfiniteFamilies, <|"u" -> StringJoin[ToString /@ u], "lenU" -> Length[u], "k" -> kWarm, "q0" -> q0|>];
      Print["FOUND INFINITE FAMILY: 0^q ++ ", StringJoin[ToString /@ u],
            " excluded for ALL q >= ", q0, " (warmup k = ", kWarm, ", K = 8)"];
      Break[];
    ]
  ],
  {u, candidateU}
];

Print["\nTotal infinite families 0^q ++ u discovered at K=8: ", Length[verifiedInfiniteFamilies]];
