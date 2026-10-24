(* DiagMicro.wls - isolate the bug: test step and img on singletons *)
rule30[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, K_, x_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[x, k - 1]]; q = BitGet[x, k];
    rv = If[k + 1 == K, z, BitGet[x, k + 1]];
    If[rule30[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];

Print["step[0,0,8,1] (expect 3): ", step[0, 0, 8, 1]];
Print["step[0,1,8,1] (expect 131): ", step[0, 1, 8, 1]];
Print["step[0,0,8,21] (expect 53): ", step[0, 0, 8, 21]];
Print["step[0,1,8,21] (expect 181): ", step[0, 1, 8, 21]];

img[K_, a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1,
    res = BitSet[res, step[a, 0, K, s]];
    res = BitSet[res, step[a, 1, K, s]]], {s, 0, 2^K - 1}]; res];

Print["img[8,0,2^1] bits (expect {3,131}): ",
  Select[Range[0, 260], BitGet[img[8, 0, 2^1], #] == 1 &]];
Print["img[8,0,2^21] bits (expect {53,181}): ",
  Select[Range[0, 260], BitGet[img[8, 0, 2^21], #] == 1 &]];
Print["img[8,0,2^1+2^21] bits (expect {3,53,131,181}): ",
  Select[Range[0, 260], BitGet[img[8, 0, 2^1 + 2^21], #] == 1 &]];
Sfull = 2^(2^8) - 2;
Print["BitGet[Sfull,1] (expect 1): ", BitGet[Sfull, 1]];
Print["BitGet[Sfull,131] (expect 1): ", BitGet[Sfull, 131]];
imgfull = img[8, 0, Sfull];
Print["img[8,0,fullMinus0] bitcount: ", DigitCount[imgfull, 2, 1]];
Print["img[8,0,fullMinus0] has 131? ", BitGet[imgfull, 131]];
Print["img[8,0,fullMinus0] bits>7 count: ",
  Length[Select[Range[8, 255], BitGet[imgfull, #] == 1 &]]];
Print["img[8,0,fullMinus0] high bits sample: ",
  Select[Range[0, 255], BitGet[imgfull, #] == 1 &][[1 ;; 20]]];