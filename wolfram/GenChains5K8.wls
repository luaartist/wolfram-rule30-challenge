K = 8;
rule[p_, q_, r_] := BitXor[p, BitOr[q, r]];
step[a_, z_, r_] := Module[{res = 0, p, q, rv},
  Do[p = If[k == 0, a, BitGet[r, k - 1]]; q = BitGet[r, k];
    rv = If[k + 1 == K, z, BitGet[r, k + 1]];
    If[rule[p, q, rv] == 1, res = BitSet[res, k]], {k, 0, K - 1}]; res];
img[a_, S_] := Module[{res = 0},
  Do[If[BitGet[S, s] == 1, res = BitSet[res, step[a, 0, s]]; res = BitSet[res, step[a, 1, s]]], {s, 0, 2^K - 1}]; res];
applyWord[u_, S_] := Fold[img[#2, #1] &, S, u];
iterWhite[q_, S_] := Nest[img[0, #] &, S, q];
Winit8 = iterWhite[25, 2^(2^K) - 2];

dali26 = {
  {1}, {1,1}, {1,0,0,1}, {1,0,1,1}, {1,1,0,1}, {1,0,0,1,1}, {1,0,1,1,1}, {1,1,0,1,1},
  {1,0,0,0,1,1}, {1,0,0,1,0,1}, {1,0,0,1,1,1}, {1,0,1,0,0,1}, {1,0,1,0,1,1}, {1,0,1,1,1,1},
  {1,1,0,0,1,1}, {1,1,0,1,0,1}, {1,1,0,1,1,1}, {1,1,1,0,0,1}, {1,1,1,0,1,1}, {1,1,1,1,1,1},
  {1,0,1}, {1,1,1,1}, {1,0,0,0,1}, {1,1,1,0,1}, {1,1,1,1,1}, {1,0,1,1,0,1}
};

hex[n_] := "0x" <> IntegerString[n, 16];
boolList[u_] := "[" <> StringRiffle[If[# == 1, "true", "false"] & /@ u, ", "] <> "]";

lines = Table[
  S0 = applyWord[u, Winit8];
  kMax = SelectFirst[Range[0, 5], iterWhite[5 * #, S0] == Winit8 &];
  Ss = Table[iterWhite[5 * j, S0], {j, 1, kMax}];
  "  (" <> boolList[u] <> ", " <> hex[S0] <> ", [" <> StringRiffle[hex /@ Ss, ", "] <> "])",
  {u, dali26}];

out = "def W_init_K8 : Nat := " <> hex[Winit8] <> "\n\ndef daliCross26Chains5K8 : List (Prod (List Bool) (Prod Nat (List Nat))) := [\n" <> StringRiffle[lines, ",\n"] <> "\n]\n";
Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\chains5K8.lean", out, "Text"];
Print["Winit8 = ", hex[Winit8]];
Print["Wfull8 = ", hex[iterWhite[25, 2^(2^K) - 1]]];
Print["Exported chains5K8.lean, byte length: ", StringLength[out]];
