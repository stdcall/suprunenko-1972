import Mathlib.Algebra.Module.Prod
import Mathlib.Logic.Function.Defs

/-!
§ 7, theorem 1: shears of a module with a free cyclic complement.
Write M=P×R and τ_q(p,r)=(p+r•q,r). Left-module notation is used;
the book's right Δ-modules are left modules over the opposite ring.
No commutativity of R, freeness of P, or finiteness is assumed.

Classification applies to every additive R-linear function that fixes
P×{0} pointwise and acts identically on the quotient. It proves that
all and only the parameters q∈P occur, with addition as composition.
The choice of an isomorphism M≃P⊕Δ from the stated direct sum is not
formalized, nor are the later centralizer assertions of theorem 2.
-/
namespace Suprunenko1972

variable {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]

def shear (q : P) (x : P × R) : P × R := (x.1 + x.2 • q, x.2)

theorem shear_add (q : P) (x y : P × R) :
    shear q (x + y) = shear q x + shear q y := by
  apply Prod.ext
  · change (x.1 + y.1) + (x.2 + y.2) • q =
      (x.1 + x.2 • q) + (y.1 + y.2 • q)
    rw [add_smul, add_add_add_comm]
  · rfl

theorem shear_smul (q : P) (a : R) (x : P × R) :
    shear q (a • x) = a • shear q x := by
  apply Prod.ext
  · change a • x.1 + (a * x.2) • q = a • (x.1 + x.2 • q)
    rw [mul_smul, smul_add]
  · rfl

theorem shear_composition (q r : P) :
    (fun x : P × R => shear q (shear r x)) = shear (q + r) := by
  funext x
  apply Prod.ext
  · change (x.1 + x.2 • r) + x.2 • q = x.1 + x.2 • (q + r)
    rw [smul_add, add_assoc, add_comm (x.2 • r) (x.2 • q)]
  · rfl

theorem shear_parameter_injective : Function.Injective (shear (R := R) (P := P)) := by
  intro q r h
  have hh := congrArg Prod.fst (congrFun h (0, 1))
  simpa only [shear, one_smul, zero_add] using hh

theorem shear_bijective (q : P) : Function.Bijective (shear (R := R) q) := by
  constructor
  · intro x y h
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simp only [shear] at h1 h2
    apply Prod.ext
    · rw [h2] at h1
      exact add_right_cancel h1
    · exact h2
  · intro x
    refine ⟨(x.1 - x.2 • q, x.2), ?_⟩
    apply Prod.ext
    · simp only [shear, sub_add_cancel]
    · rfl

theorem shear_classification (f : P × R → P × R)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : R) x, f (a • x) = a • f x)
    (hfix : ∀ p, f (p, 0) = (p, 0))
    (hquot : ∀ x, (f x).2 = x.2) :
    ∃ q : P, f = shear q := by
  let q := (f (0, 1)).1
  have hv : f (0, 1) = (q, 1) := Prod.ext rfl (hquot (0, 1))
  refine ⟨q, ?_⟩
  funext x
  have hx : x = (x.1, 0) + x.2 • (0, (1 : R)) := by
    apply Prod.ext <;> simp
  calc
    f x = f ((x.1, 0) + x.2 • (0, (1 : R))) := congrArg f hx
    _ = f (x.1, 0) + f (x.2 • (0, (1 : R))) := hadd _ _
    _ = (x.1, 0) + x.2 • (q, 1) := by rw [hfix, hsmul, hv]
    _ = shear q x := by apply Prod.ext <;> simp [shear]

end Suprunenko1972

#print axioms Suprunenko1972.shear_add
#print axioms Suprunenko1972.shear_smul
#print axioms Suprunenko1972.shear_composition
#print axioms Suprunenko1972.shear_parameter_injective
#print axioms Suprunenko1972.shear_bijective
#print axioms Suprunenko1972.shear_classification
