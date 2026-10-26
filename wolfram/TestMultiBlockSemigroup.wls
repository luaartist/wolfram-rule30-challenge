rule[l_, c_, r_] := BitXor[l, BitOr[c, r]];
step[K_, a_, z_, r_] := Module[{bits = IntegerDigits[r, 2, K], ext, nxt},
  ext = Join[{a}, Reverse[bits], {z}];
  nxt = Table[rule[ext[[i]], ext[[i+1]], ext[[i+2]]], {i, 1, K}];
  FromDigits[Reverse[nxt], 2]
];
appC[K_, a_, S_] := Union @@ (({step[K, a, 0, #], step[K, a, 1, #]} &) /@ S);
appW[K_, u_, S_] := Fold[appC[K, #2, #1] &, S, u];
colConst[S_] := Length[Union[BitAnd[#, 1] & /@ S]] <= 1;

s26 = {{1},{1,1},{1,0,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,1,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,1,1}};
s32 = Join[s26, {{1,1,0,0,1},{1,0,0,0,0,1},{1,1,1,1,0,1},{1,1,1},{1,1,0,0,0,1},{1,0,1,0,1}}];

For[K = 8, K <= 12, K++,
  q0 = If[K == 8, 25, 36];
  Winit = Nest[appC[K, 0, #] &, Range[1, 2^K - 1], q0];
  Wfull = Nest[appC[K, 0, #] &, Range[0, 2^K - 1], q0];
  okWinit = Select[s32, Function[u,
    S0 = appW[K, u, Winit];
    !MemberQ[S0, 0] &&
    AllTrue[Range[0, q0], colConst[Nest[appC[K, 0, #] &, S0, #]] &] &&
    AllTrue[Range[0, Length[u]-1], u[[#+1]] == 1 || colConst[appW[K, Take[u, #], Winit]] &]
  ]];
  okKill0 = Select[s32, Function[u, !MemberQ[appW[K, u, Wfull], 0]]];
  Print["K=", K, " |Winit|=", Length[Winit], " okWinit=", Length[okWinit], "/32 okKill0=", Length[okKill0], "/32"];
  If[Length[okWinit] < 32, Print["  Missing Winit at K=", K, ": ", Complement[s32, okWinit]]];
  If[K == 8, Print["  okWinit in s26 at K=8: ", Length[Intersection[okWinit, s26]], "/26"]];
];
