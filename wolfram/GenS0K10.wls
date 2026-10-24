K = 10;
rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == K, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[a, 0, s]]; res = BitSet[res, step[a, 1, s]]], {s, 0, 2^K - 1}]; res];
applyWord[u_, S_] := Fold[img[#2, #1] &, S, u];
iterWhite[q_, S_] := Nest[img[0, #] &, S, q];
Winit10 = iterWhite[36, 2^K - 2];
dali32 = {
  {1}, {1,1}, {1,0,0,1}, {1,0,1,1}, {1,1,0,1}, {1,0,0,1,1}, {1,0,1,1,1}, {1,1,0,1,1},
  {1,0,0,0,1,1}, {1,0,0,1,0,1}, {1,0,0,1,1,1}, {1,0,1,0,0,1}, {1,0,1,0,1,1}, {1,0,1,1,1,1},
  {1,1,0,0,1,1}, {1,1,0,1,0,1}, {1,1,0,1,1,1}, {1,1,1,0,0,1}, {1,1,1,0,1,1}, {1,1,1,1,1,1},
  {1,0,1}, {1,1,1,1}, {1,0,0,0,1}, {1,1,1,0,1}, {1,1,1,1,1}, {1,0,1,1,0,1},
  {1,1,0,0,1}, {1,0,0,0,0,1}, {1,1,1,1,0,1}, {1,1,1}, {1,1,0,0,0,1},
  {1,0,1,0,1}
};
hex[n_] := "0x" <> IntegerString[n, 16];
boolList[u_] := "[" <> StringRiffle[If[# == 1, "true", "false"] & /@ u, ", "] <> "]";
lines = Table["  (" <> boolList[u] <> ", " <> hex[applyWord[u, Winit10]] <> ")", {u, dali32}];
out = "def daliCross32S0K10 : List (List Bool × Nat) := [\n" <> StringRiffle[lines, ",\n"] <> "\n]\n";
Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\s0K10.lean", out, "Text", CharacterEncoding -> "UTF-8"];
Print["ok"];
