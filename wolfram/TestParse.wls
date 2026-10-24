(* TestParse.wls - bisect the Part 4 note lines *)
emit[s_] := Print[s];
emit[""];
emit["=== PART 4: finite-seed survival of short-period center patterns ==="];
emit["(Tmax=64; w+2 is Condrey's period-1 bound, used here as calibration)"];
emit["(FREE evolution: rows grow 1 cell leftward per step; center = bit w+t)"];
emit["(NOTE: the pinned-left variant BitShiftLeft[x,1] XOR ... is exactly the"];
emit[" white strip operator image K false - it made seed rows follow the chair"];
emit[" ladder (85->213->341->853->1365...). Kept as a discovery, see notes.)"];
freeNext[r_] := BitXor[BitShiftLeft[r, 2], BitOr[BitShiftLeft[r, 1], r]];
Print["PARSE-OK, freeNext(85) = ", freeNext[85]];