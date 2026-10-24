(* TestSidewaysZone4Sawtooth.wls - THE DISCRIMINATING EXPERIMENT
   A (absolute cap) vs B (crystal sawtooth): run w = 12..15, T = 28.
   Predictions (falsifiable, written before running):
     const1  w=12..15: 14, 14, 16, 16   (sawtooth period 2, grows as w+2)
     p4_0011 w=12..15: 19, 19, 19, 19   (B: phase-2 crystal 1 at -19)
                          vs 16, 16, 16, 16 (A: absolute cap)
     p3_001  w=12..15: 18, 18, 18, 21   (B) vs 15, 15, 15, 15 (A)
     p2_01   w=12..15: >17 each         (B) vs 17 flat (A) *)

reconstructLeftSeed[c_List, rInit_List] := Module[
  {T = Length[c] - 1, g, i, t},
  g = ConstantArray[0, {T + 1, 2 T + 2}];
  Do[If[i <= Length[rInit], g[[1, T + 1 + i]] = rInit[[i]]], {i, 1, T}];
  Do[g[[t + 1, T + 1]] = c[[t + 1]], {t, 0, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t, T + i]],
        BitOr[g[[t, T + 1 + i]], g[[t, T + 2 + i]]]
      ],
      {i, 1, T - t}],
    {t, 1, T}];
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t + 2, T + 2 + i]],
        BitOr[g[[t + 1, T + 2 + i]], g[[t + 1, T + 3 + i]]]
      ],
      {t, 0, T + i}],
    {i, -1, -T, -1}];
  Table[g[[1, T + 1 - k]], {k, 1, T}]
];

maxHorizonForWidth[c_List, w_Integer] := Module[
  {T = Length[c] - 1, best = 0, bestR = 0, bestLeft = {}, rBits, leftTail, firstOne, surv},
  Do[
    rBits = IntegerDigits[R, 2, w];
    If[R == 0, rBits = ConstantArray[0, w]];
    leftTail = reconstructLeftSeed[c, rBits];
    firstOne = SelectFirst[Range[w + 1, T], leftTail[[#]] == 1 &, T + 1];
    surv = firstOne;
    If[surv > best, best = surv; bestR = R; bestLeft = leftTail],
    {R, 0, 2^w - 1}];
  {best, bestR, bestLeft}
];

Tmax = 28;
patts = {
  {"const1",  Table[1, {Tmax + 1}]},
  {"p2_01",   Table[Mod[t, 2], {t, 0, Tmax}]},
  {"p3_001",  Table[If[Mod[t, 3] == 2, 1, 0], {t, 0, Tmax}]},
  {"p4_0011", Table[{0, 0, 1, 1}[[Mod[t, 4] + 1]], {t, 0, Tmax}]}
};

Print["=== SAWTOOTH vs CAP: w = 12..15, T = 28 ==="];
out = {"=== SAWTOOTH vs CAP DISCRIMINATOR: w = 12..15, T = 28 ===",
  "Prior data: const1 6,8,8,10,10,12,12 | p2 9,10,10,15,17,17,17 |",
  " p3 9,9,12,12,15,15,15 | p4 12,12,12,12,16,16,16 (w = 5..11)"};
Do[
  {nm, c} = p;
  Print["--- Pattern: ", nm, " ---"];
  AppendTo[out, "--- Pattern: " <> nm <> " ---"];
  Do[
    {best, bestR, bestLeft} = maxHorizonForWidth[c, w];
    ones = Select[Range[Length[bestLeft]], bestLeft[[#]] == 1 &];
    line = nm <> " w=" <> ToString[w] <> ": maxSurvival=" <> ToString[best] <>
      " (w+2=" <> ToString[w + 2] <> ") bestRightR=" <> ToString[bestR] <>
      " forcedLeft1sAt=" <> ToString[ones];
    Print[line];
    AppendTo[out, line],
    {w, 12, 15}],
  {p, patts}];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\SidewaysZone4Sawtooth_RESULTS.md", StringRiffle[out, "\n"], "Text"];
Print["Saved SidewaysZone4Sawtooth_RESULTS.md"];