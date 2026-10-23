(* ::Package:: *)
(* Generate exact trajectory witnesses for K=9..12 families so Lean kernel checks flat 1-step transitions *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
toMask[states_] := Total[BitShiftLeft[1, states]];
toHex[n_] := "0x" <> IntegerString[n, 16];
toHexList[list_] := "[" <> StringRiffle[toHex /@ list, ", "] <> "]";

buildTables[K_] := Module[{imgW, imgB, preW, preB},
  imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
  imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
  preW = Table[{}, {2^K}];
  preB = Table[{}, {2^K}];
  Do[
    Do[AppendTo[preW[[y + 1]], x], {y, imgW[[x + 1]]}];
    Do[AppendTo[preB[[y + 1]], x], {y, imgB[[x + 1]]}],
    {x, 0, 2^K - 1}
  ];
  <|"imgW" -> imgW, "imgB" -> imgB, "preW" -> preW, "preB" -> preB|>
];

whiteTraj[tab_, q_, startStates_] := Module[{imgW = tab["imgW"], cur = startStates, res = {}},
  Do[
    cur = Union @@ (imgW[[# + 1]] & /@ cur);
    AppendTo[res, toMask[cur]],
    {q}
  ];
  res
];

wordStates[tab_, u_, startStates_] := Module[{imgW = tab["imgW"], imgB = tab["imgB"], cur = startStates},
  Do[
    cur = Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ cur),
    {c, u}
  ];
  cur
];

preWordStates[tab_, u_, endStates_] := Module[{preW = tab["preW"], preB = tab["preB"], cur = endStates},
  Do[
    cur = Union @@ (If[c == 1, preB, preW][[# + 1]] & /@ cur),
    {c, Reverse[u]}
  ];
  cur
];

preWhiteTraj[tab_, b_, startStates_] := Module[{preW = tab["preW"], cur = startStates, res = {}},
  Do[
    cur = Union @@ (preW[[# + 1]] & /@ cur);
    AppendTo[res, toMask[cur]],
    {b}
  ];
  res
];

lines = {};

(* 1. K=9, q0=24, u=11001 (whiteFamily) *)
tab9 = buildTables[9];
trInit9 = whiteTraj[tab9, 24, Range[0, 2^9 - 1]];
Winit9 = Nest[Function[s, Union @@ (tab9["imgW"][[# + 1]] & /@ s)], Range[0, 2^9 - 1], 24];
S0_9 = wordStates[tab9, {1,1,0,0,1}, Winit9];
trS0_9 = whiteTraj[tab9, 24, S0_9];
AppendTo[lines, "def trInit_K9 : List Nat := " <> toHexList[trInit9]];
AppendTo[lines, "def S0_K9_11001 : Nat := " <> toHex[toMask[S0_9]]];
AppendTo[lines, "def trS0_K9_11001 : List Nat := " <> toHexList[trS0_9]];

(* 2. K=10, q0=36, b=17, u=100001 and 111101 *)
tab10 = buildTables[10];
trInit10 = whiteTraj[tab10, 36, Range[1, 2^10 - 1]];
trW0_10 = whiteTraj[tab10, 36 - 17, {0}];
Winit10 = Nest[Function[s, Union @@ (tab10["imgW"][[# + 1]] & /@ s)], Range[1, 2^10 - 1], 36];
AppendTo[lines, "def trInit_K10 : List Nat := " <> toHexList[trInit10]];
AppendTo[lines, "def trW0_K10 : List Nat := " <> toHexList[trW0_10]];

ForEachU10[name_, u_] := Module[{S0, trS0, bwdU, trPre},
  S0 = wordStates[tab10, u, Winit10];
  trS0 = whiteTraj[tab10, 36, S0];
  bwdU = preWordStates[tab10, u, {0}];
  trPre = preWhiteTraj[tab10, 17, bwdU];
  AppendTo[lines, "def S0_K10_" <> name <> " : Nat := " <> toHex[toMask[S0]]];
  AppendTo[lines, "def trS0_K10_" <> name <> " : List Nat := " <> toHexList[trS0]];
  AppendTo[lines, "def bwdU_K10_" <> name <> " : Nat := " <> toHex[toMask[bwdU]]];
  AppendTo[lines, "def trPre_K10_" <> name <> " : List Nat := " <> toHexList[trPre]];
];
ForEachU10["100001", {1,0,0,0,0,1}];
ForEachU10["111101", {1,1,1,1,0,1}];

(* 3. K=11, q0=43, b=20, u=111 *)
tab11 = buildTables[11];
trInit11 = whiteTraj[tab11, 43, Range[1, 2^11 - 1]];
trW0_11 = whiteTraj[tab11, 43 - 20, {0}];
Winit11 = Nest[Function[s, Union @@ (tab11["imgW"][[# + 1]] & /@ s)], Range[1, 2^11 - 1], 43];
S0_11 = wordStates[tab11, {1,1,1}, Winit11];
trS0_11 = whiteTraj[tab11, 43, S0_11];
bwdU_11 = preWordStates[tab11, {1,1,1}, {0}];
trPre_11 = preWhiteTraj[tab11, 20, bwdU_11];
AppendTo[lines, "def trInit_K11 : List Nat := " <> toHexList[trInit11]];
AppendTo[lines, "def trW0_K11 : List Nat := " <> toHexList[trW0_11]];
AppendTo[lines, "def S0_K11_111 : Nat := " <> toHex[toMask[S0_11]]];
AppendTo[lines, "def trS0_K11_111 : List Nat := " <> toHexList[trS0_11]];
AppendTo[lines, "def bwdU_K11_111 : Nat := " <> toHex[toMask[bwdU_11]]];
AppendTo[lines, "def trPre_K11_111 : List Nat := " <> toHexList[trPre_11]];

(* 4. K=12, q0=42, b=17, u=110001 *)
tab12 = buildTables[12];
trInit12 = whiteTraj[tab12, 42, Range[1, 2^12 - 1]];
trW0_12 = whiteTraj[tab12, 42 - 17, {0}];
Winit12 = Nest[Function[s, Union @@ (tab12["imgW"][[# + 1]] & /@ s)], Range[1, 2^12 - 1], 42];
S0_12 = wordStates[tab12, {1,1,0,0,0,1}, Winit12];
trS0_12 = whiteTraj[tab12, 42, S0_12];
bwdU_12 = preWordStates[tab12, {1,1,0,0,0,1}, {0}];
trPre_12 = preWhiteTraj[tab12, 17, bwdU_12];
AppendTo[lines, "def trInit_K12 : List Nat := " <> toHexList[trInit12]];
AppendTo[lines, "def trW0_K12 : List Nat := " <> toHexList[trW0_12]];
AppendTo[lines, "def S0_K12_110001 : Nat := " <> toHex[toMask[S0_12]]];
AppendTo[lines, "def trS0_K12_110001 : List Nat := " <> toHexList[trS0_12]];
AppendTo[lines, "def bwdU_K12_110001 : Nat := " <> toHex[toMask[bwdU_12]]];
AppendTo[lines, "def trPre_K12_110001 : List Nat := " <> toHexList[trPre_12]];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\artifacts\\witness_trajectories.lean", StringRiffle[lines, "\n"], "Text"];
Print["Generated witness_trajectories.lean successfully!"];
