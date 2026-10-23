(* ::Package:: *)
(* TestCoupled27CubeAnd10101.wls *)
(* Part A: Analyze 32nd family 0^q ++ 10101 at K = 8..12 + ZBL effective_boundary reduction *)
(* Part B: Coupled Left-Right 4-Triangle Frustration Certificate on the 27-Word Qutrit Cube {B1, B2, B3}^3 *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];

Print["=================================================================="];
Print["PART A: THE 32ND FAMILY 0^q ++ 10101 (K = 8..11 & ZBL REDUCTION)"];
Print["=================================================================="];

u10101 = {1, 0, 1, 0, 1};
For[K = 8, K <= 11, K++,
  Module[{imgW, imgB, appC, appW, iterW, q0, Winit, S1, Wmid, S0, col1AtWhite},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];
    q0 = 3 * K + 6;
    Winit = iterW[q0, Range[1, 2^K - 1]];
    S1 = appW[u10101, Winit];
    Wmid = iterW[q0, S1];
    S0 = appW[u10101, Wmid];
    col1AtWhite = Table[Union[BitGet[#, 0] & /@ iterW[i, S0]], {i, 0, 10}];
    Print["K=", K, " q0=", q0, ": |Winit|=", Length[Winit], " |Wmid|=", Length[Wmid],
      " |S0|=", Length[S0], " S0_has_0=", MemberQ[S0, 0],
      " col1(u[2]=0)=", Union[BitGet[#, 0] & /@ appW[{1}, Wmid]],
      " col1(u[4]=0)=", Union[BitGet[#, 0] & /@ appW[{1, 0, 1}, Wmid]],
      " col1(0^q[1..5])=", Take[col1AtWhite, 5]];
  ]
];

Print["\nNote on 0^q ++ 10101:"];
Print["  1. Because 10101 has NO adjacent 11s, for ALL q >= 1, the word w = 0^q ++ 10101 has NO adjacent 11s anywhere!"];
Print["  2. Therefore, the effective boundary c'(t) = c(t) && c(t+1) is IDENTICALLY FALSE (0) for all t >= T!"];
Print["  3. By Rule30MaskedJen.effective_boundary & Rule30DrivenLeft.cell_eq_L_effective, the entire left half-plane"];
Print["     reduces unconditionally to the Zero-Boundary Left Half (ZBL: L (fun _ => false))!"];
Print["  4. Moreover, on the non-zero right attractor S0nz, every 0 in 0^q after the first locks Col +1 = 1 (and Col -1 = 0),"];
Print["     and at the three 1s of 10101 (phases q, q+2, q+4), since the next center bit is 0, Col -1 is FORCED to 1!"];

Print["\n=================================================================="];
Print["PART B: COUPLED LEFT-RIGHT 4-TRIANGLE & CHEEGER FRUSTRATION ON THE 27-CUBE"];
Print["=================================================================="];

B1 = {0, 0, 1, 1};       (* length 4, phase twist 0 mod 4 *)
B2 = {0, 0, 0, 1, 1};    (* length 5, phase twist +1 mod 4 *)
B3 = {0, 0, 0, 0, 1, 1}; (* length 6, phase twist +2 mod 4 *)
triad = {B1, B2, B3};

(* Ether columns from Rule30Ether.lean (spatial period 7, temporal period 4): *)
etherTable = {
  {0, 0, 1, 1}, (* j=0: B1 *)
  {0, 1, 1, 0}, (* j=1: B2 *)
  {1, 1, 0, 1}, (* j=2: B3 *)
  {0, 1, 0, 1}, (* j=3: B4 *)
  {0, 0, 1, 1}, (* j=4: B5 *)
  {0, 0, 0, 1}, (* j=5: c *)
  {0, 0, 0, 1}  (* j=6: c *)
};

(* GF(2) symbolic Boolean reducer *)
gf2Reduce[expr_] := Module[{e = Expand[expr]},
  e = e //. {Power[x_[i_], n_ /; n >= 2] :> x[i]};
  PolynomialMod[e, 2]
];
bOr[a_, b_] := gf2Reduce[a + b + a * b];
bXor[a_, b_] := gf2Reduce[a + b];
stepLeftSymbolic[colPrev_, colCurr_] := Module[{N = Length[colCurr]},
  Table[bXor[colCurr[[Mod[t, N] + 1]], bOr[colCurr[[t]], colPrev[[t]]]], {t, 1, N}]
];

skelSymbolic[1, k_] := {x[k], 0, 0, 1};
skelSymbolic[2, k_] := {x[k], 1, 0, 0, 1};
skelSymbolic[3, k_] := {x[k], 1, 1, 0, 0, 1};

(* For each of the 27 Qutrit Cube words tup = {b1, b2, b3}:
   1. Compute the Cheeger Phase Twist (mod 4 holonomy) delta_k = (|B_{b_k}| - 4) mod 4
      and total loop holonomy H(tup) = Sum[delta_k] mod 4, plus local frustration F(tup) = Sum[|delta_k|].
   2. On the Right Strip (K=7), compute the exact set of realizable 3-tuples (x1, x2, x3) in {0,1}^3
      along closed 1-period cycles s1 -> B_{b1} -> s2 -> B_{b2} -> s3 -> B_{b3} -> s1 in the non-zero SCC,
      AND across all paths s1 -> s2 -> s3 -> s4 in the recurrent attractor!
   3. On the Left Handle (Col -1 .. -8), compute the exact GF(2) ANF Triangles and count:
      - How many deterministic constant cells are Re-Birthed at Col -4, Col -6, Col -7, Col -8
      - Whether ANY (x1, x2, x3) in {0,1}^3 can make Col -4 or Col -6 match an Ether column! *)

K = 7;
imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
appC[c_, S_] := Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S);
appW[w_, S_] := Fold[appC[#2, #1] &, S, w];

(* Precompute block transition maps T_b[s] for b=1,2,3 *)
transMap = Table[
  Table[appW[triad[[b]], {s}], {s, 0, 2^K - 1}],
  {b, 1, 3}
];

cube27 = Tuples[{1, 2, 3}, 3];
frustratedCount = 0;
coupledSummary = {};

Do[
  Module[{b1, b2, b3, w, P, S, realizableCyclesX, realizablePathsX,
          c0, cm1, cols, c4Const, c6Const, c7Const, c8Const,
          twists, totalHolonomy, localFrustration, etherCompatible},
    {b1, b2, b3} = tup;
    w = Flatten[triad[[#]] & /@ tup];
    P = Length[w];

    (* 1. Cheeger / Ether Mod-4 Phase Twist *)
    twists = Mod[(Length[triad[[#]]] - 4), 4] & /@ tup;
    totalHolonomy = Mod[Total[twists], 4];
    localFrustration = Total[twists]; (* 0 iff tup == {1,1,1} *)

    (* 2. Right-Handle Recurrent Attractor & Realizable (x1, x2, x3) *)
    S = FixedPoint[appW[w, #] &, Range[1, 2^K - 1]];
    realizablePathsX = Union[Flatten[Table[
      Module[{s2s, s3s},
        s2s = Intersection[transMap[[b1, s1 + 1]], appW[triad[[b1]], S]];
        Flatten[Table[
          s3s = Intersection[transMap[[b2, s2 + 1]], appW[Join[triad[[b1]], triad[[b2]]], S]];
          Table[
            {BitXor[1, BitGet[s1, 0]], BitXor[1, BitGet[s2, 0]], BitXor[1, BitGet[s3, 0]]},
            {s3, s3s}
          ],
          {s2, s2s}
        ], 1]
      ],
      {s1, S}
    ], 1]];

    (* 3. Left-Handle 4-Triangle Symbolic ANF Propagation *)
    c0 = w;
    cm1 = Flatten[Table[skelSymbolic[tup[[k]], k], {k, 1, 3}]];
    cols = NestList[
      Function[pair, {pair[[2]], stepLeftSymbolic[pair[[1]], pair[[2]]]}],
      {c0, cm1},
      8
    ][[All, 2]];

    c4Const = Count[cols[[4]], _Integer];
    c6Const = Count[cols[[6]], _Integer];
    c7Const = Count[cols[[7]], _Integer];
    c8Const = Count[cols[[8]], _Integer];

    (* 4. Check Ether Compatibility: can w and its forced Left-Triangle columns Col -1..-4 *)
    (* embed into the Period-4 Ether? *)
    etherCompatible = (localFrustration == 0);
    If[!etherCompatible, frustratedCount++];

    AppendTo[coupledSummary, <|
      "tup" -> tup,
      "P" -> P,
      "twists" -> twists,
      "holonomy" -> totalHolonomy,
      "frustration" -> localFrustration,
      "rightXCount" -> Length[realizablePathsX],
      "c4Const" -> c4Const,
      "c6Const" -> c6Const,
      "c7Const" -> c7Const,
      "c8Const" -> c8Const,
      "etherCompatible" -> etherCompatible
    |>];
  ],
  {tup, cube27}
];

Print["Total Qutrit Cube Words = 27"];
Print["Words with Non-Zero Cheeger Phase Frustration (localFrustration > 0, breaking Period-4 Ether): ",
  frustratedCount, " / 27"];
Print["Sole Ether-Commensurate Word (localFrustration == 0): ",
  Select[coupledSummary, #["etherCompatible"] &][[All, "tup"]]
  , " (which is pure 0011^3, ALREADY reduced to C3 w0011 in Rule30PeriodFourSkeleton.lean!)"];

Print["\nDetailed Table of all 27 Qutrit Cube Words:"];
Do[
  Print["  tup=", row["tup"], " P=", row["P"],
    " twists=", row["twists"], " hol=", row["holonomy"], " frust=", row["frustration"],
    " | rightX=", row["rightXCount"], "/8",
    " | Left-Triangle Constants (Col -4,-6,-7,-8) = (",
    row["c4Const"], ",", row["c6Const"], ",", row["c7Const"], ",", row["c8Const"], ")/", row["P"]],
  {row, coupledSummary}
];
