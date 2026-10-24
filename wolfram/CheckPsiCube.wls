(* CheckPsiCube.wls - Zone-4 bridge probe: chair / 2-adic structure of the white attractor ladder *)
(*
  Questions answered with DATA (not vibes):
  1. Attractor ladder: for K = 4..13, the white attractor W_init_K, its state count,
     its 2-adic single-residue class (radius r, residue), and its chunk census over
     2^(K-3)-blocks (always 8 blocks). Expected at K=10: r=7, residue 85,
     chunks {0,1,2,4,5,6,7}, missing {3}.
  2. CHILD SUBSTITUTION (the "K10 is the multiplier" test): is every state of
     W_init_(K+1) congruent mod 2^K to a state of W_init_K? Which of the 8 child
     indices j (parent + j*2^K) actually occur per parent?
  3. WHY IS THE CORNER MISSING (the "corner 3" test): for each missing-chunk state,
     count its white-step PREIMAGES. Count 0 = Garden of Eden = structurally
     forbidden = the chair's missing corner is forced. Present states get the same
     census for contrast.
  4. FINITE-SEED SURVIVAL of short-period center patterns (const 1, const 0,
     01, 001, 0011) for widths w = 5,6,7: max steps any finite seed keeps the
     center column on pattern. Condrey's period-1 bound w+2 is the calibration.
  Nothing is deleted: all output is ALSO exported to CheckPsiCube_RESULTS.md.
*)

rule30[p_, q_, r_] := BitXor[p, BitOr[q, r]];

step[a_, z_, K_, x_] := Module[{res = 0, p, q, rv},
  Do[
    p = If[k == 0, a, BitGet[x, k - 1]];
    q = BitGet[x, k];
    rv = If[k + 1 == K, z, BitGet[x, k + 1]];
    If[rule30[p, q, rv] == 1, res = BitSet[res, k]],
    {k, 0, K - 1}];
  res];

img[K_, a_, S_] := Module[{res = 0},
  Do[
    If[BitGet[S, s] == 1,
      res = BitSet[res, step[a, 0, K, s]];
      res = BitSet[res, step[a, 1, K, s]]],
    {s, 0, 2^K - 1}];
  res];

whiteAttractor[K_] := FixedPoint[img[K, 0, #] &, 2^(2^K) - 2, 300];

statesOf[W_, K_] := Select[Range[0, 2^K - 1], BitGet[W, #] == 1 &];

out = {};
emit[s_] := (Print[s]; out = Append[out, s]);

emit["=== PART 1: white attractor ladder K = 4..13 ==="];
emit["K | nStates | convQ | adicR | residue | chunksPresent | chunksMissing"];
att = Association[];
Do[
  W = whiteAttractor[K];
  convQ = (img[K, 0, W] == W);
  sts = statesOf[W, K];
  att[K] = sts;
  If[Length[sts] == 0,
    emit[ToString[K] <> " | 0 | " <> ToString[convQ] <> " | - | - | {} | {}"];
    Continue[]];
  r = 0; res = 0;
  Do[
    If[Length[Union[Mod[sts, 2^rr]]] == 1, r = rr; res = Mod[sts[[1]], 2^rr]],
    {rr, 1, K}];
  chunk = 2^(K - 3);
  blocks = Union[Quotient[#, chunk] & /@ sts];
  missing = Complement[Range[0, 7], blocks];
  emit[ToString[K] <> " | " <> ToString[Length[sts]] <> " | " <> ToString[convQ] <>
    " | " <> ToString[r] <> " | " <> ToString[res] <>
    " | {" <> StringRiffle[ToString /@ blocks, ","] <> "}" <>
    " | {" <> StringRiffle[ToString /@ missing, ","] <> "}"],
  {K, 4, 13}];

emit[""];
emit["=== PART 2: K-ladder child substitution (does K+1 MULTIPLY out of K?) ==="];
Do[
  parents = att[K]; children = att[K + 1];
  projOK = And @@ (MemberQ[parents, Mod[#, 2^K]] & /@ children);
  childRows = {};
  Do[
    js = Select[Range[0, 7], MemberQ[children, t + #*2^K] &];
    childRows = Append[childRows, "(" <> ToString[t] <> "->{" <> StringRiffle[ToString /@ js, ","] <> "})"],
    {t, parents}];
  emit["K=" <> ToString[K] <> " to K=" <> ToString[K + 1] <>
    ": projOK=" <> ToString[projOK] <>
    " |children|=" <> ToString[Length[children]] <>
    " parent->childIndices: " <> StringRiffle[childRows, " "]],
  {K, 4, 12}];

emit[""];
emit["=== PART 3: why is the corner missing? preimage census ==="];
emit["(preimage count 0 = GARDEN OF EDEN: no white step can ever produce it)"];
Do[
  sts = att[K]; chunk = 2^(K - 3);
  r = 0; res = 0;
  Do[If[Length[Union[Mod[sts, 2^rr]]] == 1, r = rr; res = Mod[sts[[1]], 2^rr]], {rr, 1, K}];
  If[Length[sts] == 0, Continue[]];
  Do[
    s0 = m*chunk + res;
    If[s0 >= 2^K, Continue[]];
    If[MemberQ[sts, s0], Continue[]];
    pre = Select[Range[0, 2^K - 1],
      MemberQ[{step[0, 0, K, #], step[0, 1, K, #]}, s0] &];
    emit["K=" <> ToString[K] <> " missing state " <> ToString[s0] <>
      " (chunk " <> ToString[m] <> ", adicR=" <> ToString[r] <>
      "): preimageCount=" <> ToString[Length[pre]] <>
      If[Length[pre] == 0, "  <-- GARDEN OF EDEN", ""]],
    {m, 0, 7}],
  {K, 8, 12}];
emit["K=10 PRESENT-state preimage counts for contrast:"];
Do[
  pre = Select[Range[0, 1023],
    MemberQ[{step[0, 0, 10, #], step[0, 1, 10, #]}, s] &];
  emit["  state " <> ToString[s] <> " (chunk " <> ToString[Quotient[s, 128]] <>
    "): preimageCount=" <> ToString[Length[pre]]],
  {s, att[10]}];

emit[""];
emit["=== PART 4: finite-seed survival of short-period center patterns ==="];
emit["(Tmax=64; w+2 is Condrey's period-1 bound, used here as calibration)"];
emit["(FREE evolution: rows grow 1 cell leftward per step; center = bit w+t)"];
emit["(v5 note: the pinned-left variant of the row update equals the white strip operator)"];
freeNext[r_] := BitXor[BitShiftLeft[r, 2], BitOr[BitShiftLeft[r, 1], r]];
patts = {
  {"const1", Table[1, {64}]},
  {"const0", Table[0, {64}]},
  {"p2_01", Table[Mod[t, 2], {t, 0, 63}]},
  {"p3_001", Table[If[Mod[t, 3] == 2, 1, 0], {t, 0, 63}]},
  {"p4_0011", Table[{0, 0, 1, 1}[[Mod[t, 4] + 1]], {t, 0, 63}]}};
Do[
  {nm, pp} = patts[[pi]];
  Do[
    best = -1; bestSeed = -1;
    Do[
      cnt = 0; row = s; t = 0;
      While[t < 64 && BitGet[row, w + t] == pp[[t + 1]],
        cnt++; row = freeNext[row]; t++];
      If[cnt > best, best = cnt; bestSeed = s],
      {s, 0, 2^(2 w + 1) - 1}];
    emit[nm <> " w=" <> ToString[w] <> ": maxSurvival=" <> ToString[best] <>
      " (w+2=" <> ToString[w + 2] <> ") bestSeed=" <> ToString[bestSeed]],
    {w, {5, 6, 7}}],
  {pi, Length[patts]}];

emit[""];
emit["=== PART 5: R44 echo table (OBSERVATION, not a proof) ==="];
emit["R44 (einstein-tile-proof/six-birds-tiles THEOREM.md):"];
emit["  7-cube chair; 8 child poses partition 2P; substitution N=3;"];
emit["  modular-coincidence depth M=3 at a=(0,0,2) label 78; 2-adic internal"];
emit["  space (Lee-Moody cut-and-project) gives limit-periodicity."];
emit["Rule 30 (Parts 1-3 above): attractor census per K, 2-adic residue radius,"];
emit["  chunk structure, Garden-of-Eden corners, child-substitution ladder."];
emit["Compare the two tables yourself: the numbers are the data."];

Export["C:\\Users\\walla\\source\\repos\\wolfram-rule30-challenge\\wolfram\\CheckPsiCube_RESULTS.md",
  StringRiffle[out, "\n"], "Text"];
Print["Exported CheckPsiCube_RESULTS.md, lines = " <> ToString[Length[out]]];
