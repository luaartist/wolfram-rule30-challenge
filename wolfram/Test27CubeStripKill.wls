(* ::Package:: *)
(* Test27CubeStripKill.wls *)
(* Tests the 3 -> 9 -> 27 Triad Cube of {B1=0011, B2=00011, B3=000011} *)
(* Checks which of the 3, 9, and 27 words are killed outright by the Right Strip / Split-SCC *)
(* vs. whether ONLY B1 (1 of the 3!) connects back to the Ether! *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

B1 = {0, 0, 1, 1};       (* length 4 *)
B2 = {0, 0, 0, 1, 1};    (* length 5 *)
B3 = {0, 0, 0, 0, 1, 1}; (* length 6 *)
triad = {B1, B2, B3};

checkWordStrip[K_, w_] := Module[
  {imgW, imgB, appC, appW, P, S, lockedWhitePhases, allWhitePhases},
  imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
  imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
  appC[c_, set_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ set);
  appW[word_, set_] := Fold[appC[#2, #1] &, set, word];
  P = Length[w];
  S = FixedPoint[appW[w, #] &, Range[0, 2^K - 1]];
  allWhitePhases = Flatten[Position[w, 0]] - 1;
  lockedWhitePhases = Select[allWhitePhases,
    Length[Union[BitGet[#, 0] & /@ appW[Take[w, #], S]]] <= 1 &
  ];
  <|
    "AttractorSize" -> Length[S],
    "WhitePhases" -> Length[allWhitePhases],
    "LockedWhitePhases" -> Length[lockedWhitePhases],
    "UnlockedWhiteCount" -> Length[allWhitePhases] - Length[lockedWhitePhases],
    "KilledByStrip" -> (Length[lockedWhitePhases] == Length[allWhitePhases])
  |>
];

For[K = 5, K <= 8, K++,
  Print["\n======================================================="];
  Print["STRIP WIDTH K = ", K];
  Print["--- Level 1: Triad of 3 (3^1 = 3 words) ---"];
  Do[
    res = checkWordStrip[K, triad[[i]]];
    Print["  B", i, " (len ", Length[triad[[i]]], "): Killed=", res["KilledByStrip"],
      " UnlockedWhite=", res["UnlockedWhiteCount"], "/", res["WhitePhases"],
      " |S|=", res["AttractorSize"]],
    {i, 1, 3}
  ];

  Print["--- Level 2: Nonad of 9 (3^2 = 9 words) ---"];
  killed9 = 0;
  Do[
    w = Flatten[triad[[#]] & /@ tup];
    res = checkWordStrip[K, w];
    If[res["KilledByStrip"], killed9++];
    If[!res["KilledByStrip"],
      Print["  SURVIVOR in 9: ", tup, " UnlockedWhite=", res["UnlockedWhiteCount"], "/", res["WhitePhases"], " |S|=", res["AttractorSize"]]
    ],
    {tup, Tuples[{1, 2, 3}, 2]}
  ];
  Print["  Level 2 Summary: Killed ", killed9, " / 9 words!"];

  Print["--- Level 3: Qutrit Cube of 27 (3^3 = 27 words) ---"];
  killed27 = 0;
  survivors27 = {};
  Do[
    w = Flatten[triad[[#]] & /@ tup];
    res = checkWordStrip[K, w];
    If[res["KilledByStrip"],
      killed27++,
      AppendTo[survivors27, {tup, res["UnlockedWhiteCount"], res["WhitePhases"], res["AttractorSize"]}]
    ],
    {tup, Tuples[{1, 2, 3}, 3]}
  ];
  Print["  Level 3 Summary: Killed ", killed27, " / 27 words! Survivors = ", Length[survivors27]];
  Do[Print["    Survivor: ", s[[1]], " UnlockedWhite=", s[[2]], "/", s[[3]], " |S|=", s[[4]]], {s, survivors27}];
];
