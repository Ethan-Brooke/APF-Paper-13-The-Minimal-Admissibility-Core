/-
Paper 5, the general theorem, third part. Every algebra of complex matrices that holds the reverse of each of its members, and the number `i`, meets the
conditions, so the conditions describe such systems and nothing else. And the strips of Paper 50 are an example, with the step of all strips together
for the quarter turn.
-/
import AQuarterTurnIsEnough
import TheTraceRule
import MinimalStages

set_option autoImplicit false

open Complex LinearMap Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PaperFive

variable {n : ℕ}

/-- `n` complex numbers, with the real part of their inner product for the score. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

instance finite : FiniteDimensional ℝ (Space n) :=
  have : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  Module.Finite.trans ℂ (Space n)

theorem score_is (x y : Space n) : ⟪x, y⟫_ℝ = (star x.ofLp ⬝ᵥ y.ofLp).re := by
  rw [PiLp.inner_apply, dotProduct, re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.inner, mul_comm]; rfl

/-- What a matrix does. -/
noncomputable def does (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] (Space n →ₗ[ℝ] Space n) where
  toFun M := { toFun := fun x => WithLp.toLp 2 (M *ᵥ x.ofLp), map_add' := fun x y => by simp [mulVec_add]
               map_smul' := fun r x => by simp [mulVec_smul] }
  map_one' := by ext x : 1; simp
  map_mul' M N := by ext x : 1; simp [mulVec_mulVec]
  map_zero' := by ext x : 1; simp
  map_add' M N := by ext x : 1; simp [add_mulVec]
  commutes' r := by ext x : 1; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]

theorem does_is (M : Matrix (Fin n) (Fin n) ℂ) (x : Space n) : does n M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

theorem does_back (M : Matrix (Fin n) (Fin n) ℂ) : adjoint (does n M) = does n Mᴴ := by
  symm; rw [eq_adjoint_iff]; intro x y
  rw [score_is, score_is, does_is, does_is, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- **Theorem 3. And back.** Any algebra of complex matrices that holds the reverse of each of its members, and the number `i`, meets the conditions. -/
theorem and_back (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (h : ∀ M ∈ B, Mᴴ ∈ B) (i : I • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ B) :
    QuarterTurn (B.map (does n)) (does n (I • 1)) where
  back := by rintro _ ⟨M, hM, rfl⟩; exact ⟨Mᴴ, h M hM, (does_back M).symm⟩
  asked := ⟨_, i, rfl⟩
  twice := by
    rw [← map_mul, smul_mul_smul_comm, I_mul_I, one_mul, neg_smul, one_smul, map_neg, map_one]
  goes := by rintro _ ⟨M, hM, rfl⟩; rw [RingHom.coe_coe, ← map_mul, ← map_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

open Minimal.Stages in
/-- **Theorem 9. The strips are an example.** Take `n` strips of which every two can be exchanged, and what their runs do.
(a) The score of two settings is half the score of the space. (b) What the runs do, with real weights, is every complex matrix. (c) The step of all strips
together is the quarter turn, and the conditions hold. (d) So chances of the answers on the strips that are never negative, sum to one and are additive are
given by one density matrix. -/
theorem the_strips [Movers] (n : ℕ) :
    (∀ (e x : Reading n) (u : Run n), (score e u x : ℝ) = ⟪(WithLp.toLp 2 (vec e) : Space n), does n (mat1 u) (WithLp.toLp 2 (vec x))⟫_ℝ / 2) ∧
    Submodule.span ℝ (Set.range (mat1 (n := n))) = ⊤ ∧
    (does n (mat1 (knock n)) = does n (I • 1) ∧ QuarterTurn ((⊤ : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)).map (does n)) (does n (mat1 (knock n)))) ∧
    ∀ p : Matrix (Fin n) (Fin n) ℂ → ℝ, Chances ⊤ p → ∃! R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef ∧ R.trace = 1 ∧ ∀ E : Matrix (Fin n) (Fin n) ℂ, E.PosSemidef → (1 - E).PosSemidef → p E = (R * E).trace.re := by
  refine ⟨fun e x u => ?_, span_runs n, ⟨by rw [mat1_knock], ?_⟩, fun p c => ?_⟩
  · rw [score_eq, score_is, does_is]
  · rw [mat1_knock]; exact and_back ⊤ (fun _ _ => trivial) trivial
  · obtain ⟨R, -, h1, h2, h3, h4⟩ := trace_rule c
    refine ⟨R, ⟨h1, h2, fun E a b => h3 E ⟨trivial, a, b⟩⟩, fun R' h => h4 R' trivial h.1.1 fun E a => h.2.2 E a.2.1 a.2.2⟩

end PaperFive

#print axioms PaperFive.complex_matrices
#print axioms PaperFive.the_strips
