# § 10: exact finite exceptions and several permitted projective groups.
# Normal subgroup calculations cover only the groups listed below.
for q in [2, 3] do
    g := GL(2, q);
    sl := SL(2, q);
    n := DerivedSubgroup(sl);
    if not IsNormal(g, n) or IsSubset(Centre(g), n) or IsSubset(n, sl) then
        Error("the printed low-field exception was not reproduced");
    fi;
    if q = 2 and Size(n) <> 3 then Error("expected C3 in GL(2,2)"); fi;
    if q = 3 and Size(n) <> 8 then Error("expected Q8 in GL(2,3)"); fi;
    if IsSimpleGroup(PSL(2, q)) then Error("unexpected simple exception"); fi;
od;
for q in [4, 5, 7] do
    g := GL(2, q);
    sl := SL(2, q);
    for n in NormalSubgroups(g) do
        if not IsSubset(n, sl) and not IsSubset(Centre(g), n) then
            Error("normal subgroup dichotomy failed");
        fi;
    od;
    if not IsSimpleGroup(PSL(2, q)) then Error("projective group not simple"); fi;
od;
if not IsSimpleGroup(PSL(3, 2)) then Error("PSL(3,2) not simple"); fi;
Print("ok § 10: exceptions GL(2,2), GL(2,3); normal subgroups q=4,5,7; PSL(3,2)\n");
QUIT;
