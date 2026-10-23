(* ::Package:: *)
K = 8;
NStates = 2^K;
stripStep[K_, a_, z_, r_] := Mod[
  BitXor[
    BitOr[BitShiftLeft[r, 1], a],
    BitOr[r, BitShiftRight[r, 1], BitShiftLeft[z, K - 1]]
  ],
  2^K
];
WStepMask = Table[
  BitOr[BitShiftLeft[1, stripStep[K, 0, 0, r]], BitShiftLeft[1, stripStep[K, 0, 1, r]]],
  {r, 0, NStates - 1}
];
imageW[S_Integer] := If[S == 0, 0, BitOr @@ Pick[WStepMask, IntegerDigits[S, 2, NStates] // Reverse, 1]];

(* Check basis states 1 << r for r in 0..255 *)
basis22 = Table[Nest[imageW, BitShiftLeft[1, r], 22], {r, 0, NStates - 1}];
basis26 = Table[Nest[imageW, BitShiftLeft[1, r], 26], {r, 0, NStates - 1}];
Print["Universal basis identity W^26(1<<r) == W^22(1<<r) for all 256 states r: ", basis22 == basis26];

(* Find minimal tail a0 and period p0 such that W^(a0+p0)(1<<r) == W^a0(1<<r) for all r in 0..255 *)
basisOrbits = Table[NestList[imageW, BitShiftLeft[1, r], 30], {r, 0, NStates - 1}];
For[a = 1, a <= 25, a++,
  For[p = 1, a + p <= 30, p++,
    If[AllTrue[Range[NStates], basisOrbits[[#, a + p + 1]] == basisOrbits[[#, a + 1]] &],
      Print["Minimal universal relation on K=8: W^", a + p, " == W^", a, " (tail a = ", a, ", period p = ", p, ")"];
      Break[];
    ]
  ]
];
