#!/usr/bin/env wolframscript
(* ::Package:: *)

rule30[a_Integer, b_Integer, c_Integer] := BitXor[a, BitOr[b, c]];
stepRight[K_Integer, c0_Integer, s_Integer] := Module[{bits, next0, next1},
  bits = IntegerDigits[s, 2, K];
  next0 = Table[rule30[If[j == 1, c0, bits[[j - 1]]], bits[[j]], If[j == K, 0, bits[[j + 1]]]], {j, 1, K}];
  next1 = Table[rule30[If[j == 1, c0, bits[[j - 1]]], bits[[j]], If[j == K, 1, bits[[j + 1]]]], {j, 1, K}];
  Union[{FromDigits[next0, 2], FromDigits[next1, 2]}]
];
col1Bit[K_Integer, s_Integer] := BitAnd[BitShiftRight[s, K - 1], 1];

For[K = 4, K <= 10, K++,
  Module[{trans0, trans1, appR, full, W1, U1, W2, U2, q0 = 36},
    trans0 = Table[stepRight[K, 0, s], {s, 0, 2^K - 1}];
    trans1 = Table[stepRight[K, 1, s], {s, 0, 2^K - 1}];
    appR[0, S_] := Union @@ trans0[[S + 1]];
    appR[1, S_] := Union @@ trans1[[S + 1]];
    full = Range[0, 2^K - 1]; (* INCLUDES 0! *)
    (* Period 1: 0^q0 then 10101 *)
    W1 = Nest[appR[0, #] &, full, q0];
    U1 = Fold[appR[#2, #1] &, W1, {1, 0, 1, 0, 1}];
    (* Period 2: 0^q0 then 10101 *)
    W2 = Nest[appR[0, #] &, U1, q0];
    U2 = Fold[appR[#2, #1] &, W2, {1, 0, 1, 0, 1}];
    Print["K = ", K, ": |W1|=", Length[W1], " |U1|=", Length[U1],
      " |W2|=", Length[W2], " (0 in W2? ", MemberQ[W2, 0], ")",
      " |U2|=", Length[U2],
      " | U2 == U1? ", U2 == U1,
      " | W2 fixed under 0? ", appR[0, W2] == W2,
      " | col1 bits on W2: ", Union[col1Bit[K, #] & /@ W2],
      " | col1 bits on U2: ", Union[col1Bit[K, #] & /@ U2]];
  ];
];
