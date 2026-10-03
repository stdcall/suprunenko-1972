"""§ 7, point 3: scalar units need not act faithfully on a module.

For R=Z/4 and M=Z/2, both central units give the identity map. On M=R,
the same two units act distinctly. These exact finite examples disprove
the unqualified isomorphism claim; they do not prove a general theorem.
"""
from sage.all import Zmod

R = Zmod(4)
units = tuple(a for a in R if a.is_unit())
assert len(units) == 2
assert set(units) == {R(1), R(3)}

M = Zmod(2)
torsion_actions = {tuple(M(int(a)) * x for x in M) for a in units}
assert torsion_actions == {tuple(M)}
assert len(torsion_actions) == 1

free_actions = {tuple(a * x for x in R) for a in units}
assert len(free_actions) == len(units)
assert all(action[1] == a for a, action in
           ((a, tuple(a * x for x in R)) for a in units))
print("ok homotheties: distinct central units coincide on Z/2 and differ on Z/4")
