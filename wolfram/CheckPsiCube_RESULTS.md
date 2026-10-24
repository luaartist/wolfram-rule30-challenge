=== PART 1: white attractor ladder K = 4..13 ===
K | nStates | convQ | adicR | residue | chunksPresent | chunksMissing
4 | 7 | True | 1 | 1 | {0,1,2,4,5,6,7} | {3}
5 | 12 | True | 1 | 1 | {0,1,2,3,4,5,6,7} | {}
6 | 7 | True | 3 | 5 | {0,1,2,4,5,6,7} | {3}
7 | 12 | True | 3 | 5 | {0,1,2,3,4,5,6,7} | {}
8 | 7 | True | 5 | 21 | {0,1,2,4,5,6,7} | {3}
9 | 12 | True | 5 | 21 | {0,1,2,3,4,5,6,7} | {}
10 | 7 | True | 7 | 85 | {0,1,2,4,5,6,7} | {3}
11 | 12 | True | 7 | 85 | {0,1,2,3,4,5,6,7} | {}
12 | 7 | True | 9 | 341 | {0,1,2,4,5,6,7} | {3}
13 | 12 | True | 9 | 341 | {0,1,2,3,4,5,6,7} | {}

=== PART 2: K-ladder child substitution (does K+1 MULTIPLY out of K?) ===
K=4 to K=5: projOK=True |children|=12 parent->childIndices: (1->{0,1}) (3->{0,1}) (5->{0,1}) (9->{0}) (11->{1}) (13->{0,1}) (15->{0,1})
K=5 to K=6: projOK=True |children|=7 parent->childIndices: (1->{}) (3->{}) (5->{0,1}) (9->{}) (13->{0,1}) (15->{}) (17->{}) (19->{}) (21->{0,1}) (27->{}) (29->{1}) (31->{})
K=6 to K=7: projOK=True |children|=12 parent->childIndices: (5->{0,1}) (13->{0,1}) (21->{0,1}) (37->{0}) (45->{1}) (53->{0,1}) (61->{0,1})
K=7 to K=8: projOK=True |children|=7 parent->childIndices: (5->{}) (13->{}) (21->{0,1}) (37->{}) (53->{0,1}) (61->{}) (69->{}) (77->{}) (85->{0,1}) (109->{}) (117->{1}) (125->{})
K=8 to K=9: projOK=True |children|=12 parent->childIndices: (21->{0,1}) (53->{0,1}) (85->{0,1}) (149->{0}) (181->{1}) (213->{0,1}) (245->{0,1})
K=9 to K=10: projOK=True |children|=7 parent->childIndices: (21->{}) (53->{}) (85->{0,1}) (149->{}) (213->{0,1}) (245->{}) (277->{}) (309->{}) (341->{0,1}) (437->{}) (469->{1}) (501->{})
K=10 to K=11: projOK=True |children|=12 parent->childIndices: (85->{0,1}) (213->{0,1}) (341->{0,1}) (597->{0}) (725->{1}) (853->{0,1}) (981->{0,1})
K=11 to K=12: projOK=True |children|=7 parent->childIndices: (85->{}) (213->{}) (341->{0,1}) (597->{}) (853->{0,1}) (981->{}) (1109->{}) (1237->{}) (1365->{0,1}) (1749->{}) (1877->{1}) (2005->{})
K=12 to K=13: projOK=True |children|=12 parent->childIndices: (341->{0,1}) (853->{0,1}) (1365->{0,1}) (2389->{0}) (2901->{1}) (3413->{0,1}) (3925->{0,1})

=== PART 3: why is the corner missing? preimage census ===
(preimage count 0 = GARDEN OF EDEN: no white step can ever produce it)
K=8 missing state 117 (chunk 3, adicR=5): preimageCount=3
K=9 missing state 405 (chunk 6, adicR=5): preimageCount=3
K=10 missing state 469 (chunk 3, adicR=7): preimageCount=3
K=11 missing state 1621 (chunk 6, adicR=7): preimageCount=3
K=12 missing state 1877 (chunk 3, adicR=9): preimageCount=3
K=10 PRESENT-state preimage counts for contrast:
  state 85 (chunk 0): preimageCount=3
  state 213 (chunk 1): preimageCount=3
  state 341 (chunk 2): preimageCount=3
  state 597 (chunk 4): preimageCount=3
  state 725 (chunk 5): preimageCount=3
  state 853 (chunk 6): preimageCount=3
  state 981 (chunk 7): preimageCount=3

=== PART 4: finite-seed survival of short-period center patterns ===
(Tmax=64; w+2 is Condrey's period-1 bound, used here as calibration)
(FREE evolution: rows grow 1 cell leftward per step; center = bit w+t)
(v5 note: the pinned-left variant of the row update equals the white strip operator)
const1 w=5: maxSurvival=6 (w+2=7) bestSeed=42
const1 w=6: maxSurvival=8 (w+2=8) bestSeed=85
const1 w=7: maxSurvival=8 (w+2=9) bestSeed=170
const0 w=5: maxSurvival=64 (w+2=7) bestSeed=0
const0 w=6: maxSurvival=64 (w+2=8) bestSeed=0
const0 w=7: maxSurvival=64 (w+2=9) bestSeed=0
p2_01 w=5: maxSurvival=9 (w+2=7) bestSeed=277
p2_01 w=6: maxSurvival=10 (w+2=8) bestSeed=297
p2_01 w=7: maxSurvival=10 (w+2=9) bestSeed=309
p3_001 w=5: maxSurvival=9 (w+2=7) bestSeed=986
p3_001 w=6: maxSurvival=9 (w+2=8) bestSeed=543
p3_001 w=7: maxSurvival=12 (w+2=9) bestSeed=16435
p4_0011 w=5: maxSurvival=12 (w+2=7) bestSeed=129
p4_0011 w=6: maxSurvival=12 (w+2=8) bestSeed=258
p4_0011 w=7: maxSurvival=12 (w+2=9) bestSeed=516

=== PART 5: R44 echo table (OBSERVATION, not a proof) ===
R44 (einstein-tile-proof/six-birds-tiles THEOREM.md):
  7-cube chair; 8 child poses partition 2P; substitution N=3;
  modular-coincidence depth M=3 at a=(0,0,2) label 78; 2-adic internal
  space (Lee-Moody cut-and-project) gives limit-periodicity.
Rule 30 (Parts 1-3 above): attractor census per K, 2-adic residue radius,
  chunk structure, Garden-of-Eden corners, child-substitution ladder.
Compare the two tables yourself: the numbers are the data.