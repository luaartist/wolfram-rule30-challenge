(* EtherDump.wls - extract the full spacetime crystal for p4_0011 and p2_01
   from the transducer's best right seeds. If rows repeat with temporal period
   4 (resp 2) and spatial period 7, this IS the Rule 30 ether crystal. *)

buildGrid[c_List, rInit_List] := Module[
  {T = Length[c] - 1, g, i, t},
  g = ConstantArray[0, {T + 1, 2 T + 2}];
  Do[If[i <= Length[rInit], g[[1, T + 1 + i]] = rInit[[i]]], {i, 1, T}];
  Do[g[[t + 1, T + 1]] = c[[t + 1]], {t, 0, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t, T + i]], BitOr[g[[t, T + 1 + i]], g[[t, T + 2 + i]]]],
      {i, 1, T - t}], {t, 1, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t + 2, T + 2 + i]],
        BitOr[g[[t + 1, T + 2 + i]], g[[t + 1, T + 3 + i]]]],
      {t, 0, T + i}], {i, -1, -T, -1}];
  g];

T = 28;
p4c = Table[{0, 0, 1, 1}[[Mod[t, 4] + 1]], {t, 0, T}];
p2c = Table[Mod[t, 2], {t, 0, T}];

Print["=== ETHER CRYSTAL for 0011 (R = single 1 at +2, w = 14) ==="];
g4 = buildGrid[p4c, IntegerDigits[4096, 2, 14]];
Do[
  row = g4[[t + 1, 18 ;; 43]]; (* x = -14 .. +14 *)
  Print["t=", t, "  center=", p4c[[t + 1]], "  row[-14..14]= ", row],
  {t, 0, 7}];
Print["row4 == row0: ", g4[[5, 18 ;; 43]] == g4[[1, 18 ;; 43]]];
Print["row5 == row1: ", g4[[6, 18 ;; 43]] == g4[[2, 18 ;; 43]]];

Print[""];
Print["=== ETHER CRYSTAL for 01 (R = 512 at w = 15) ==="];
g2 = buildGrid[p2c, IntegerDigits[512, 2, 15]];
Do[
  row = g2[[t + 1, 18 ;; 44]];
  Print["t=", t, "  center=", p2c[[t + 1]], "  row[-14..15]= ", row],
  {t, 0, 5}];
Print["row2 == row0: ", g2[[3, 18 ;; 44]] == g2[[1, 18 ;; 44]]];