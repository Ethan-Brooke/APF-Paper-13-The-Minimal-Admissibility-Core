/-
Paper 5, Proposition B. If one answer is sure, and it asks for a single direction of the space, the density matrix is that answer itself. So the chance of
every other answer is known: it is what the answer leaves of the direction.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

variable {n : ℕ}

/-- a positive matrix is a product of a matrix with its reverse -/
theorem a_root {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) : ∃ B : Matrix (Fin n) (Fin n) ℂ, R = Bᴴ * B := by
  classical
  let W := (hR.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let d : Fin n → ℂ := fun i => ((√(hR.1.eigenvalues i) : ℝ) : ℂ)
  have sp : R = W * diagonal (fun i => (hR.1.eigenvalues i : ℂ)) * star W := hR.1.spectral_theorem
  refine ⟨diagonal d * star W, ?_⟩
  have hd : (diagonal d)ᴴ = diagonal d := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact conj_ofReal _
  rw [conjTranspose_mul, hd, star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  conv_lhs => rw [sp]
  congr 3; funext i
  rw [← ofReal_mul, Real.mul_self_sqrt (hR.eigenvalues_nonneg i)]

/-- **Proposition B.** -/
theorem a_sure_answer {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (one : R.trace = 1) {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1)
    (sure : (R * vecMulVec v (star v)).trace = 1) : R = vecMulVec v (star v) ∧ ∀ E : Matrix (Fin n) (Fin n) ℂ, (R * E).trace = star v ⬝ᵥ E *ᵥ v := by
  classical
  set P := vecMulVec v (star v) with hP
  have PP : P * P = P := by rw [hP, vecMulVec_mul_vecMulVec, hv, one_smul]
  have Ph : Pᴴ = P := by rw [hP, conjTranspose_vecMulVec, star_star]
  have r : R = P := by
    obtain ⟨B, hB⟩ := a_root hR
    have z : ((B * (1 - P))ᴴ * (B * (1 - P))).trace = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← hB, trace_mul_comm, Matrix.mul_assoc, conjTranspose_sub, conjTranspose_one, Ph]
      have : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, sub_mul, one_mul, PP, sub_self, sub_zero]
      rw [this, mul_sub, mul_one, trace_sub, one, sure, sub_self]
    have b : B = B * P := by
      have := trace_conjTranspose_mul_self_eq_zero_iff.1 z
      rwa [mul_sub, mul_one, sub_eq_zero] at this
    have rp : R = R * P := by rw [hB, Matrix.mul_assoc, ← b]
    have pr : R = P * R := by
      have := congrArg conjTranspose rp
      rwa [conjTranspose_mul, Ph, hR.1.eq] at this
    have c : P * R * P = (R * P).trace • P := by
      rw [hP, Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm, vecMulVec_smul]
    rw [sure, one_smul, ← pr, ← rp] at c
    exact c
  refine ⟨r, fun E => ?_⟩
  rw [r, hP, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

end PaperFive

#print axioms PaperFive.a_sure_answer
