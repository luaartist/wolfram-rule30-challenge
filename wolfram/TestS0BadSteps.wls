rule[l_, c_, r_] := BitXor[l, BitOr[c, r]];
step[K_, a_, z_, r_] := Module[{bits = IntegerDigits[r, 2, K], ext, nxt},
  ext = Join[{a}, Reverse[bits], {z}];
  nxt = Table[rule[ext[[i]], ext[[i+1]], ext[[i+2]]], {i, 1, K}];
  FromDigits[Reverse[nxt], 2]
];
appC[K_, a_, S_] := Union @@ (({step[K, a, 0, #], step[K, a, 1, #]} &) /@ S);
appW[K_, u_, S_] := Fold[appC[K, #2, #1] &, S, u];

s26 = {{1},{1,1},{1,0,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,1,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,1,1}};
s32 = Join[s26, {{1,1,0,0,1},{1,0,0,0,0,1},{1,1,1,1,0,1},{1,1,1},{1,1,0,0,0,1},{1,0,1,0,1}}];

For[K = 8, K <= 10, K += 2,
  q0 = If[K == 8, 25, 36];
  Winit = Nest[appC[K, 0, #] &, Range[1, 2^K - 1], q0];
  S0all = Union @@ (appW[K, #, Winit] & /@ If[K == 8, s26, s32]);
  badSteps = Select[Range[0, q0], Length[Union[BitAnd[#, 1] & /@ Nest[appC[K, 0, #] &, S0all, #]]] > 1 &];
  Print["K=", K, " badSteps on S0all: ", badSteps];
  For[uIdx = 1, uIdx <= Length[s32], uIdx++,
    u = s32[[uIdx]];
    S0u = appW[K, u, Winit];
    bits = Table[Union[BitAnd[#, 1] & /@ Nest[appC[K, 0, #] &, S0u, i]], {i, 0, 5}];
    If[bits[[1]] != {0}, Print["  K=", K, " u=", u, " has step 0 bit=", bits[[1]], " steps 0..5=", bits]];
  ];
];
