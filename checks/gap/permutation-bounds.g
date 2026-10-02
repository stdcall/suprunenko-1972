# Boundary cases for § 3 theorem 2 and § 5's corollary on N-groups.
# These exact computations refute the printed statements without bounds.
# They are not proofs of the corrected universal statements.

trivial := Group(());
onePoint := [1];
stabilizer := Stabilizer(trivial, 1);
# In the book's definition there is no nontrivial block on a singleton.
bookPrimitive := Length(Filtered(Combinations(onePoint),
    b -> Length(b) > 1 and Length(b) < Length(onePoint))) = 0;
maximalStabilizer := stabilizer in MaximalSubgroups(trivial);
Assert(0, bookPrimitive);
Assert(0, not maximalStabilizer);
Assert(0, stabilizer = trivial);

normalizerCondition := function(g)
    local classes;
    classes := ConjugacyClassesSubgroups(g);
    return ForAll(classes, function(c)
        local h;
        h := Representative(c);
        return h = g or Size(Normalizer(g, h)) > Size(h);
    end);
end;

two := Group((1,2));
distinctPairs := [[1,2], [2,1]];
Assert(0, IsTransitive(two, distinctPairs, OnTuples));
Assert(0, normalizerCondition(two));
Assert(0, Size(two) = 2);

# In degree 3 the point stabilizer of S3 is a proper self-normalizing
# subgroup, giving the obstruction used in the corrected argument.
three := SymmetricGroup(3);
Assert(0, IsTransitive(three,
    Filtered(Tuples([1..3],2), t -> t[1] <> t[2]), OnTuples));
h := Stabilizer(three, 1);
Assert(0, h <> three and Normalizer(three, h) = h);
Assert(0, not normalizerCondition(three));
Print("ok permutation-bounds: singleton maximality and degree-two N-group counterexamples\n");
QUIT;
