#!/usr/bin/env wolframscript
(* ::Package:: *)

stepCell[x_, k_, c_] := BitXor[If[k == 0, c, BitGet[x, k - 1]], BitOr[BitGet[x, k], BitGet[x, k + 1]]];
stepRow[K_, c_, x_] := Sum[stepCell[x, k, c] * 2^k, {k, 0, K - 1}];
u10101 = {1, 0, 1, 0, 1};

(* Wait: look at Rule30Submission.lean!
   Why did we use zeroSplitFamilyCert or tubeSplitFamilyCert for the other families,
   and why did 10101 fail zeroSplitFamilyCert at K = 8..11?
   Let's check what happens inside Tube(0 -> 0) for 10101 at K = 8..12! *)

For[K = 8, K <= 11, K++,
  Module[{imgW, imgB, appC, appW, iterW, q0 = 3 * K + 6, WinitNz, S0nz, tube0, pre0InW},
    imgW = Table[Union[{stepRow[K, 0, x], stepRow[K, 0, x + 2^K]}], {x, 0, 2^K - 1}];
    imgB = Table[Union[{stepRow[K, 1, x], stepRow[K, 1, x + 2^K]}], {x, 0, 2^K - 1}];
    appC[c_, S_] := If[S === {}, {}, Union @@ (If[c == 1, imgB, imgW][[# + 1]] & /@ S)];
    appW[w_, S_] := Fold[appC[#2, #1] &, S, w];
    iterW[q_, S_] := Nest[appC[0, #] &, S, q];

    (* All states at the end of 0^q reachable from {0}: *)
    Wfrom0 = iterW[q0, {0}];
    (* Which states in Wfrom0 can reach {0} after u = 10101? *)
    pre0InW = Select[Wfrom0, MemberQ[appW[u10101, {#}], 0] &];
    Print["K = ", K, ": |Wfrom0| = ", Length[Wfrom0],
      " | |pre0InW| (states at end of 0^q that reach 0 after 10101) = ", Length[pre0InW]];
    Print["   pre0InW states (binary, LSB=col 1 on right): ", IntegerString[#, 2, K] & /@ pre0InW];
    (* For all states in pre0InW, what are col 1 at the two white steps of 10101 (after {1} and after {1,0,1})? *)
    Print["   col 1 on pre0InW at phase q-1 (end of 0^q): ", Union[BitGet[#, 0] & /@ pre0InW]];
    (* Wait: on ANY path from pre0InW to 0 through 10101, what are the intermediate states at step 1 ({1}), step 2 ({1,0}), step 3 ({1,0,1}), step 4 ({1,0,1,0}) that can still reach 0 at step 5?! *)
    Module[{s5 = {0}, s4, s3, s2, s1, s0},
      s4 = Select[Range[0, 2^K - 1], IntersectingQ[imgB[[# + 1]], s5] &];
      s3 = Select[Range[0, 2^K - 1], IntersectingQ[imgW[[# + 1]], s4] &];
      s2 = Select[Range[0, 2^K - 1], IntersectingQ[imgB[[# + 1]], s3] &];
      s1 = Select[Range[0, 2^K - 1], IntersectingQ[imgW[[# + 1]], s2] &];
      s0 = Select[Wfrom0, IntersectingQ[imgB[[# + 1]], s1] &];
      (* Now filter forward from s0 within the backward cone! *)
      s1 = Intersection[s1, appC[1, s0]];
      s2 = Intersection[s2, appC[0, s1]];
      s3 = Intersection[s3, appC[1, s2]];
      s4 = Intersection[s4, appC[0, s3]];
      Print["   Exact 0 -> 0 Tube sizes through 10101: |s0|=", Length[s0],
        " |s1|=", Length[s1], " |s2|=", Length[s2], " |s3|=", Length[s3], " |s4|=", Length[s4], " |s5|=1"];
      Print["   col 1 bits along Tube(0->0) at white steps:"];
      Print["     phase q-1 (s0, c=0): ", Union[BitGet[#, 0] & /@ s0]];
      Print["     phase q+1 (s1, c=0): ", Union[BitGet[#, 0] & /@ s1]];
      Print["     phase q+3 (s3, c=0): ", Union[BitGet[#, 0] & /@ s3]];
    ];
  ];
];
