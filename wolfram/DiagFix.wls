(* DiagFix.wls - decisive: does my img fix the Lean-certified chairs? *)
rule30[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, K_, x_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[x, k - 1]]; q = BitGet[x, k];
    rv = If[k + 1 == K, z, BitGet[x, k + 1]];
    If[rule30[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[K_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1,
    res = BitSet[res, step[a, 0, K, s]];
    res = BitSet[res, step[a, 1, K, s]]], {s, 0, 2^K - 1}]; res];
bitsOf[W_] := Select[Range[0, 2600], BitGet[W, #] == 1 &];

W8chair = 16^^20000000200000002000000020000000000000002000000020000000200000;
W10chair = 16^^2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000;

Print["W8chair bits: ", bitsOf[W8chair]];
Print["img[8,0,W8chair] == W8chair: ", img[8, 0, W8chair] == W8chair];
Print["img[10,0,W10chair] == W10chair: ", img[10, 0, W10chair] == W10chair];

(* trace the first 6 iterations from eraseZero(fullSet 8) *)
S = 2^(2^8) - 2;
Do[
  S = img[8, 0, S];
  Print["iter ", i, ": |S|=", IntegerDigitCount[S, 2] + If[IntegerLength[S, 2] > 0, 0, 0], " bits=", bitsOf[S]],
  {i, 1, 6}];
Print["popcounts per iter printed above; now converge:"];
Sf = FixedPoint[img[8, 0, #] &, 2^(2^8) - 2, 300];
Print["final bits: ", bitsOf[Sf]];
Print["closed check img(final)==final: ", img[8, 0, Sf] == Sf];