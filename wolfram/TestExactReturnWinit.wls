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
  Wfull = Nest[appC[K, 0, #] &, Range[0, 2^K - 1], q0];
  exactReturn = Select[s32, Function[u,
    S0 = appW[K, u, Winit];
    Nest[appC[K, 0, #] &, S0, q0] === Winit
  ]];
  kill0 = Select[s32, Function[u, !MemberQ[appW[K, u, Wfull], 0]]];
  notKill0 = Complement[s32, kill0];
  Print["K=", K, " exactReturn to Winit: ", Length[exactReturn], "/32"];
  Print["K=", K, " kill0 count: ", Length[kill0], "/32; notKill0: ", notKill0];
];
