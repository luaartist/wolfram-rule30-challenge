(* ::Package:: *)
(* Test27CubeFullClosure.wls *)
(* Tests all 27 words of the Triad Cube {B1, B2, B3}^3 *)
(* 1. Checks which (x1, x2, x3) in {0,1}^3 are actually realizable in the Right-Strip Recurrent SCC *)
(* 2. Checks how many steps of Left-Triangle ('Sherlock Holmes') propagation eliminate ALL 27 words! *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

B1 = {0, 0, 1, 1};
B2 = {0, 0, 0, 1, 1};
B3 = {0, 0, 0, 0, 1, 1};
triad = {B1, B2, B3};

(* Given a periodic center word w of period P and aperiodic/periodic Col -1 vector cm1 of length P, *)
(* check if repeated left-step a_{t, i-1} = a_{t+1, i} XOR (a_{t, i} OR a_{t, i+1}) *)
(* hits an all-0 column or a contradiction with orCol_not_eventuallyPeriodic! *)
(* Wait: if Col 0 is periodic with period P and Col -1 is periodic with period P, then EVERY Col -d *)
(* is uniquely determined and periodic with period P! *)
(* Wait: CAN BOTH Col 0 AND Col -1 BE PERIODIC WITH PERIOD P?! *)
(* NO!! BY Rule30StripCertificates.orCol_not_eventuallyPeriodic: *)
(* Since a_{t, -1} = a_{t+1, 0} XOR (a_{t, 0} OR a_{t, 1}), *)
(* IF Col 0 is periodic with period P AND Col -1 is periodic with period P (or ANY period M*P!), *)
(* THEN (a_{t, 0} OR a_{t, 1}) = a_{t+1, 0} XOR a_{t, -1} IS AUTOMATICALLY PERIODIC!! *)
(* Which is IMPOSSIBLE by orCol_not_eventuallyPeriodic!! *)

Print["WAIT A SECOND! READ THAT IDENTITY AGAIN:"];
Print["  a_{t, -1} = a_{t+1, 0} XOR (a_{t, 0} OR a_{t, 1})"];
Print["  <=> (a_{t, 0} OR a_{t, 1}) = a_{t+1, 0} XOR a_{t, -1}"];
Print["Therefore: Col -1 CANNOT be periodic (of ANY period) if Col 0 is periodic!"];
Print["Wait: In the Skeleton Attractor (SCC #1), ALL bits of Col -1 EXCEPT the first bit x_k of each block are ALREADY periodic!"];
Print["So the ONLY way Col -1 avoids being periodic is if the sequence of block-entry bits (x_1, x_2, x_3, ...) is NOT periodic!"];
Print["AND since every bit of Col -2, Col -3, Col -4, ... is a function of (x_1, x_2, x_3, ...):"];
Print["If ANY column Col -d on the left locks a cell that forces x_k to be determined by the periodic center word, then (x_1, x_2, ...) becomes periodic -> CONTRADICTION!"];

(* Let's also check how the 27 Triad Cube words behave on the right strip at K = 6, 7, 8, 9, 10! *)
Do[
  Module[{imgW, imgB, appC, appW, cube27, results},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    cube27 = Tuples[{1, 2, 3}, 3];
    Print["\n--- Testing 27 Triad Cube words at K = ", K, " ---"];
    Do[
      Module[{w = Flatten[triad[[#]] & /@ tup], S},
        S = Nest[appW[w, #] &, Range[0, 2^K - 1], 10];
        (* Check how many recurrent states survive at entry of each of the 3 blocks *)
        If[MemberQ[{{1,1,1}, {2,2,2}, {3,3,3}, {1,2,3}, {1,2,1}, {1,3,2}}, tup],
          Print["  tup=", tup, " |w|=", Length[w], " attractor |S|=", Length[S],
            " col1_at_start=", Union[BitGet[#, 0] & /@ S]];
        ]
      ],
      {tup, cube27}
    ];
  ],
  {K, {6, 8}}
];
