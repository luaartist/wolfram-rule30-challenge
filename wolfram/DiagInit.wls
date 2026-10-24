(* DiagInit.wls - which starting set reproduces the Lean-certified chair? *)
rule30[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, K_, x_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[x, k - 1]]; q = BitGet[x, k];
    rv = If[k + 1 == K, z, BitGet[x, k + 1]];
    If[rule30[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[K_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[a, 0, K, s]];
    res = BitSet[res, step[a, 1, K, s]]], {s, 0, 2^K - 1}]; res];
bitsOf[W_] := Select[Range[0, 2000], BitGet[W, #] == 1 &];

Do[
  K = kk;
  Print["---- K = ", K, " ----"];
  starts = {2^(2^K) - 2, 2^K - 2, 2^(2^K) - 1};
  names = {"2^(2^K)-2 (eraseZero fullSet)", "2^K-2 (allButTopState)", "2^(2^K)-1 (fullSet)"};
  Do[
    Wn = Nest[img[K, 0, #] &, starts[[si]], 40];
    Wf = FixedPoint[img[K, 0, #] &, starts[[si]], 300];
    Print[names[[si]], ": Nest40 bits = ", bitsOf[Wn], " | FixedPoint bits = ", bitsOf[Wf]],
    {si, Length[starts]}],
  {kk, {8, 10}}];

Print["target K=10 (Lean-certified): {85, 213, 341, 597, 725, 853, 981}"];
Print["target K=8 literal bits: "];
W8lit = 16^^20000000200000002000000020000000000000002000000020000000200000;
Print[bitsOf[W8lit]];