#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

K = 10;
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
(* Non-zero white step: 0 cannot spawn 2^(K-1) if we forbid visiting 0, or wait: what if 0 is removed? *)
imgWnz = ReplacePart[imgW, 1 -> {}];
appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
appCnz[S_] := If[S === {}, {}, Union @@ (imgWnz[[# + 1]] & /@ S)];
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];

WinitNz = Nest[appCnz, Range[1, 2^K - 1], 36];
Print["K = 10 WinitNz: ", WinitNz];
after10101 = appW[u10101, WinitNz];
Print["after 10101 from WinitNz: ", after10101];
Print["Is 0 in after10101? ", MemberQ[after10101, 0]];
Print["after10101 \\ {0}: ", Complement[after10101, {0}]];
Print["After 36 nz white steps from (after10101 \\ {0}): ", Nest[appCnz, Complement[after10101, {0}], 36]];
