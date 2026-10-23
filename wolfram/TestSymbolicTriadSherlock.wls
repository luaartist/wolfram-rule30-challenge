(* ::Package:: *)
(* TestSymbolicTriadSherlock.wls *)
(* Exact Boolean / Algebraic Normal Form (ANF over GF(2)) left-triangle propagation *)
(* Tests the user's Villarceau angle / 4-Triangle / Triad {3, 9, 27} Sherlock Holmes deduction *)

Print["=== SYMBOLIC BOOLEAN ('SHERLOCK HOLMES') TRIAD PROPAGATION OVER GF(2) ==="];

(* Represent Boolean polynomials over {x[1], x[2], ...} in Algebraic Normal Form (XOR of ANDs, mod 2) *)
(* In GF(2):
   OR(a, b)  = a + b + a*b (mod 2)
   XOR(a, b) = a + b       (mod 2)
   Idempotence: x[k]^2 -> x[k] *)

gf2Reduce[expr_] := Module[{e},
  e = Expand[expr];
  e = e //. {Power[x_[i_], n_ /; n >= 2] :> x[i]};
  PolynomialMod[e, 2]
];

bOr[a_, b_] := gf2Reduce[a + b + a * b];
bXor[a_, b_] := gf2Reduce[a + b];

stepLeftSymbolic[colPrev_, colCurr_] := Module[{N = Length[colCurr]},
  Table[
    bXor[colCurr[[Mod[t, N] + 1]], bOr[colCurr[[t]], colPrev[[t]]]],
    {t, 1, N}
  ]
];

(* Triad of 3 separate lengths: B1 = 0011 (len 4), B2 = 00011 (len 5), B3 = 000011 (len 6) *)
B1 = {0, 0, 1, 1};
B2 = {0, 0, 0, 1, 1};
B3 = {0, 0, 0, 0, 1, 1};
triad = {B1, B2, B3};

skelSymbolic[1, k_] := {x[k], 0, 0, 1};
skelSymbolic[2, k_] := {x[k], 1, 0, 0, 1};
skelSymbolic[3, k_] := {x[k], 1, 1, 0, 0, 1};

(* Test on a general 3-block Triad word (b1, b2, b3) from the 27-Cube! *)
analyzeTriadWord[tup_] := Module[{c0, cm1, cols, N},
  c0 = Flatten[triad[[#]] & /@ tup];
  cm1 = Flatten[Table[skelSymbolic[tup[[k]], k], {k, 1, Length[tup]}]];
  N = Length[c0];
  cols = NestList[
    Function[pair, {pair[[2]], stepLeftSymbolic[pair[[1]], pair[[2]]]}],
    {c0, cm1},
    12
  ][[All, 2]];
  Print["\n======================================================="];
  Print["Triad Word tup = ", tup, " (Total Period P = ", N, ")"];
  Print["Col  0: ", c0];
  Do[
    Print["Col -", d, " (constants=", Count[cols[[d]], _Integer], "/", N, "): ", cols[[d]]];
    ,
    {d, 1, 12}
  ];
];

analyzeTriadWord[{1, 1, 1}];
analyzeTriadWord[{2, 2, 2}];
analyzeTriadWord[{3, 3, 3}];
analyzeTriadWord[{1, 2, 3}];
analyzeTriadWord[{1, 2, 1}];

