/-
Paper 5, Proposition A. A comparison is a real number for every two preparations, the same from either side, additive, and never negative for anything with itself.
What compares as nothing with itself compares as nothing with everything. So it can be counted as nothing, and every operation that has a reverse in the
comparison can be read on what is left.
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace PaperFive

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {s : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}

theorem nothing_with_itself (sym : ∀ x y, s x y = s y x) (pos : ∀ x, 0 ≤ s x x) (v : W) : s v v = 0 ↔ ∀ y, s v y = 0 := by
  refine ⟨fun h y => ?_, fun h => h v⟩
  by_contra ne
  have key : ∀ t : ℝ, 0 ≤ 2 * t * s v y + s y y := fun t => by
    have := pos (t • v + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h, sym y v] at this
    linarith
  have := key (-(s y y + 1) / (2 * s v y))
  have e : 2 * (-(s y y + 1) / (2 * s v y)) * s v y = -(s y y + 1) := by field_simp
  linarith

/-- An operation with a reverse takes what compares as nothing to what compares as nothing. -/
theorem nothing_goes_to_nothing (sym : ∀ x y, s x y = s y x) (pos : ∀ x, 0 ≤ s x x) {a b : W →ₗ[ℝ] W} (rev : ∀ x y, s (a x) y = s x (b y)) (v : W) (h : s v v = 0) :
    s (a v) (a v) = 0 := by
  rw [rev]; exact (nothing_with_itself sym pos v).1 h _

end PaperFive

#print axioms PaperFive.nothing_goes_to_nothing
