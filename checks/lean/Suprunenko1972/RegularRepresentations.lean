import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Function.Defs

/-!
§ 1, Theorems 3 and 4: regular representations of a semigroup with identity.
The book's A is M, σ_a is left a, τ_a is right a; multiplication of maps
is composition, with the map on the right applied first. Monoid gives
exactly the associativity and identity assumptions used here.

The centralizer assertions are expressed pointwise, without an assumption
that its members are bijections. The last theorem proves equivalence of
the two regular representations using a bijection of their underlying set.
No finiteness, cancellation, or invertibility of arbitrary elements of M
is assumed. These proofs do not address later group-theoretic results.
-/

namespace Suprunenko1972

variable {M : Type*} [Monoid M]

def left (a : M) : M → M := fun x => a * x
def right (a : M) : M → M := fun x => x * a

theorem left_faithful : Function.Injective (left (M := M)) := by
  intro a b h
  have h1 := congrFun h 1
  simpa only [left, mul_one] using h1

theorem right_faithful : Function.Injective (right (M := M)) := by
  intro a b h
  have h1 := congrFun h 1
  simpa only [right, one_mul] using h1

theorem left_composition (a b : M) :
    (fun x => left a (left b x)) = left (a * b) := by
  funext x
  exact (mul_assoc a b x).symm

theorem right_composition (a b : M) :
    (fun x => right b (right a x)) = right (a * b) := by
  funext x
  exact mul_assoc x a b

theorem centralizer_of_left (f : M → M) :
    (∀ a x, f (a * x) = a * f x) ↔ ∃ c, f = right c := by
  constructor
  · intro h
    refine ⟨f 1, ?_⟩
    funext x
    simpa only [right, mul_one] using h x 1
  · rintro ⟨c, rfl⟩ a x
    exact mul_assoc a x c

theorem centralizer_of_right (f : M → M) :
    (∀ a x, f (x * a) = f x * a) ↔ ∃ c, f = left c := by
  constructor
  · intro h
    refine ⟨f 1, ?_⟩
    funext x
    simpa only [left, one_mul] using h x 1
  · rintro ⟨c, rfl⟩ a x
    exact (mul_assoc c x a).symm

theorem regular_equivalence_iff_commutative :
    (∃ f : M → M, Function.Bijective f ∧
      ∀ a x, f (a * x) = f x * a) ↔
    ∀ a b : M, a * b = b * a := by
  constructor
  · rintro ⟨f, ⟨hinj, _⟩, h⟩ a b
    have hf : ∀ x, f x = f 1 * x := by
      intro x
      simpa only [mul_one] using h x 1
    apply hinj
    calc
      f (a * b) = f b * a := h a b
      _ = (f 1 * b) * a := by rw [hf b]
      _ = f 1 * (b * a) := mul_assoc (f 1) b a
      _ = f (b * a) := (hf (b * a)).symm
  · intro h
    refine ⟨(fun x => x), ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      exact hab
    · intro x
      exact ⟨x, rfl⟩
    · intro a x
      exact h a x

end Suprunenko1972

#print axioms Suprunenko1972.left_faithful
#print axioms Suprunenko1972.right_faithful
#print axioms Suprunenko1972.left_composition
#print axioms Suprunenko1972.right_composition
#print axioms Suprunenko1972.centralizer_of_left
#print axioms Suprunenko1972.centralizer_of_right
#print axioms Suprunenko1972.regular_equivalence_iff_commutative
