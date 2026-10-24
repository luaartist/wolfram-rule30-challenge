(* TestSidewaysZone4Fast.wls - CORRECTED
   Sideways inverse transducer Psi_omega(R): left-permutive Rule 30 means the
   center trace + right half-seed uniquely force the entire left half-plane.
   O(2^w) instead of O(2^(2w+1)) - 4096x faster at w = 11.
   FIX vs draft: reconstruction must read OR(x_{i+1}^t, x_{i+2}^t), i.e.
   grid cells [t+1, T+2+i] and [t+1, T+3+i] (the draft read the stale cell
   being written). Inversion: x_i^t = x_{i+1}^(t+1) XOR (x_{i+1}^t OR x_{i+2}^t). *)

reconstructLeftSeed[c_List, rInit_List] := Module[
  {T = Length[c] - 1, g, i, t},
  g = ConstantArray[0, {T + 1, 2 T + 2}];
  Do[If[i <= Length[rInit], g[[1, T + 1 + i]] = rInit[[i]]], {i, 1, T}];
  Do[g[[t + 1, T + 1]] = c[[t + 1]], {t, 0, T}];
  (* 1. forward-evolve right half-plane (i >= 1) *)
  Do[
    Do[
      g[[t + 1, T + 1 + i]] = BitXor[
        g[[t, T + i]],
        BitOr[g[[t, T + 1 + i]], g[[t, T + 2 + i]]]
      ],
      {i, 1, T - t}],
    {t, 1, T}];
  (* 2. reconstruct left half-plane: x_i^t = x_{i+1}^(t+1) XOR (x_{i+1}^t OR x_{i+2}^t) *)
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
    If[surv > best, best = surv; bestR = R; bestLeft = Take[leftTail, Min[20, T]]],
    {R, 0, 2^w - 1}];
  {best, bestR, bestLeft}
];

Tmax = 32;
patts = {
  {"const1",  Table[1, {Tmax + 1}]},
  {"p2_01",   Table[Mod[t, 2], {t, 0, Tmax}]},
  {"p3_001",  Table[If[Mod[t, 3] == 2, 1, 0], {t, 0, Tmax}]},
  {"p4_0011", Table[{0, 0, 1, 1}[[Mod[t, 4] + 1]], {t, 0, Tmax}]}
};

Print["=== FAST SIDEWAYS PSI_OMEGA HORIZON SWEEP (w = 5..11), T = 32 ==="];
Print["(calibration: brute-force Part 4 gave const1: 6,8,8 | p2_01: 9,10,10 |"];
Print[" p3_001: 9,9,12 | p4_0011: 12,12,12 at w = 5,6,7)"];
out = {"=== FAST SIDEWAYS PSI_OMEGA HORIZON SWEEP (w = 5..11) ===",
  "CALIBRATION (brute force at w=5,6,7): const1 6,8,8 | p2_01 9,10,10 | p3_001 9,9,12 | p4_0011 12,12,12"};
Do[
  {nm, c} = p;
  Print["--- Pattern: ", nm, " ---"];
  AppendTo[out, "--- Pattern: " <> nm <> " ---"];
  Do[
    {best, bestR, bestLeft} = maxHorizonForWidth[c, w];
    line = nm <> " w=" <> ToString[w] <> ": maxSurvival=" <> ToString[best] <>
      " (w+2=" <> ToString[w + 2] <> ") bestRightR=" <> ToString[bestR] <>
      " forcedLeft[1..16]=" <> ToString[Take[bestLeft, Min[16, Length[bestLeft]]]];
    Print[line];
    AppendTo[out, line],
    {w, 5, 11}],
  {p, patts}];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\SidewaysZone4Fast_RESULTS.md", StringRiffle[out, "\n"], "Text"];
Print["Saved SidewaysZone4Fast_RESULTS.md"];