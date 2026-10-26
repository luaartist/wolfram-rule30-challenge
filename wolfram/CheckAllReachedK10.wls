K = 10; q0 = 36;
rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == K, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[a, 0, s]]; res = BitSet[res, step[a, 1, s]]], {s, 0, 2^K - 1}]; res];
applyWord[u_, S_] := Fold[img[#2, #1] &, S, u];
iterWhite[q_, S_] := Nest[img[0, #] &, S, q];
Winit10 = iterWhite[36, 2^10 - 2];
suffixes = {{1},{1,1},{1,0,1},{1,1,1},{1,0,0,1},{1,0,1,1},{1,1,0,1},{1,1,1,1},{1,0,0,0,1},{1,0,0,1,1},{1,0,1,0,1},{1,0,1,1,1},{1,1,0,0,1},{1,1,0,1,1},{1,1,1,0,1},{1,1,1,1,1},{1,0,0,0,0,1},{1,0,0,0,1,1},{1,0,0,1,0,1},{1,0,0,1,1,1},{1,0,1,0,0,1},{1,0,1,0,1,1},{1,0,1,1,0,1},{1,0,1,1,1,1},{1,1,0,0,0,1},{1,1,0,0,1,1},{1,1,0,1,0,1},{1,1,0,1,1,1},{1,1,1,0,0,1},{1,1,1,0,1,1},{1,1,1,1,0,1},{1,1,1,1,1,1}};

allReached = DeleteDuplicates[Flatten[Table[
  S0 = applyWord[u, Winit10];
  Join[
    Table[applyWord[Take[u, j], Winit10], {j, 0, Length[u]}],
    Table[iterWhite[i, S0], {i, 0, 36}]
  ],
  {u, suffixes}]]];
Print["Total distinct bitmasks reached across all 32 suffixes and all steps: ", Length[allReached]];
maxPop = Max[DigitCount[#, 2, 1] & /@ allReached];
Print["Max popcount of any reached bitmask: ", maxPop];
allChair = AllTrue[allReached, (Length[DeleteDuplicates[Mod[Select[Range[0, 1023], BitGet[#, s] == 1 &], 128]]] <= 1) &];
Print["Every reached bitmask has a single mod-128 residue: ", allChair];
