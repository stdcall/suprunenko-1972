# Exact finite witnesses for lem:nilpotent-absolutely-irreducible-enlargement
# and th:locally-nilpotent-maximal-prime-power-factors.
# GF(5), degree1: these refute omitted boundary restrictions, not general proofs.
F := GF(5);;
I := IdentityMat(1,F);;
trivialGroup := Group([I]);;
scalarGroup := Group([[[Z(5)]]]);;
if NilpotencyClassOfGroup(trivialGroup) <> 0 then Error("trivial class"); fi;
if NilpotencyClassOfGroup(scalarGroup) <> 1 then Error("scalar class"); fi;
if UpperCentralSeriesOfGroup(scalarGroup)[1] <> scalarGroup then Error("scalar center"); fi;
if Size(scalarGroup) <> 4 or Size(trivialGroup) <> 1 then Error("empty product mismatch"); fi;
Print("ok degree-one: trivial class0, nontrivial scalar class1, scalar order4 vs empty product order1\n");
QUIT;
