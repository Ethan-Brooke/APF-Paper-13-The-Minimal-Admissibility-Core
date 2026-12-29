/-
Paper 5, Theorem 8. What is done to a system is a linear map of what it can be in. If the map gives no negative chance when a copy of the system stands beside it, untouched, then it has
the form of Choi and Kraus. The other way round holds as well. Turning a matrix over its diagonal shows that the copy can't be left out.
The theorem is Choi's (1975). The proof here is by the eigenvectors of his matrix.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basis

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

variable {n m : ℕ}

/-- what is done to a system, with a copy beside it that is left alone. The first index is the copy's -/
def beside (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  fun p q => Φ (fun k l => X (p.1, k) (q.1, l)) p.2 q.2

/-- the copy and the system in perfect agreement -/
def agree (n : ℕ) : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem agree_slice (i j : Fin n) : (fun k l => vecMulVec (agree n) (star (agree n)) (i, k) (j, l)) = single i j (1 : ℂ) := by
  funext k l
  simp only [vecMulVec_apply, agree, Pi.star_apply, single_apply]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- **Theorem 8.** -/
theorem with_a_copy (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    (∀ X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, X.PosSemidef → (beside Φ X).PosSemidef) ↔
    ∃ K : Fin n × Fin m → Matrix (Fin m) (Fin n) ℂ, ∀ X, Φ X = ∑ z, K z * X * (K z)ᴴ := by
  classical
  constructor
  · intro h
    have pc := h _ (posSemidef_vecMulVec_self_star (agree n))
    set C := beside Φ (vecMulVec (agree n) (star (agree n))) with hC
    have c : ∀ i j a b, C (i, a) (j, b) = Φ (single i j 1) a b := fun i j a b => by
      rw [hC]; simp only [beside]; rw [agree_slice]
    let W := (pc.1.eigenvectorUnitary : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    have sp : ∀ p q, C p q = ∑ z, W p z * (pc.1.eigenvalues z : ℂ) * star (W q z) := fun p q => by
      have : C = W * diagonal (fun z => (pc.1.eigenvalues z : ℂ)) * star W := pc.1.spectral_theorem
      conv_lhs => rw [this]
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_diagonal, star_apply]
    let K : Fin n × Fin m → Matrix (Fin m) (Fin n) ℂ := fun z a i => ((√(pc.1.eigenvalues z) : ℝ) : ℂ) * W (i, a) z
    refine ⟨K, fun X => ?_⟩
    ext a b
    have l : Φ X a b = ∑ i, ∑ j, X i j * C (i, a) (j, b) := by
      conv_lhs => rw [matrix_eq_sum_single X]
      simp only [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show single i j (X i j) = X i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul, c]
    rw [l, Matrix.sum_apply]
    have root : ∀ z, ((√(pc.1.eigenvalues z) : ℝ) : ℂ) * (√(pc.1.eigenvalues z) : ℝ) = pc.1.eigenvalues z := fun z => by
      rw [← ofReal_mul, Real.mul_self_sqrt (pc.eigenvalues_nonneg z)]
    have r : ∀ z, (K z * X * (K z)ᴴ) a b =
        ∑ i, ∑ j, X i j * (W (i, a) z * (pc.1.eigenvalues z : ℂ) * star (W (j, b) z)) := fun z => by
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply]; change _ * _ * star (((√(pc.1.eigenvalues z) : ℝ) : ℂ) * W (j, b) z) = _
      rw [star_mul', ← root z, show star (((√(pc.1.eigenvalues z) : ℝ) : ℂ)) = ((√(pc.1.eigenvalues z) : ℝ) : ℂ) from conj_ofReal _]; change ((√(pc.1.eigenvalues z) : ℝ) : ℂ) * W (i, a) z * _ * _ = _; ring
    simp only [r, sp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
  · rintro ⟨K, hK⟩ X hX
    let L : Fin n × Fin m → Matrix (Fin n × Fin m) (Fin n × Fin n) ℂ := fun z p q => if p.1 = q.1 then K z p.2 q.2 else 0
    have on : ∀ z i a k, L z (i, a) (i, k) = K z a k := fun z i a k => if_pos rfl
    have off : ∀ z i i' a k, i' ≠ i → L z (i, a) (i', k) = 0 := fun z i i' a k h => if_neg (Ne.symm h)
    have e : beside Φ X = ∑ z, L z * X * (L z)ᴴ := by
      ext ⟨i, a⟩ ⟨j, b⟩
      refine (congrFun (congrFun (hK (Matrix.of fun k l => X (i, k) (j, l))) a) b).trans ?_
      rw [Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have r1 : (L z * X * (L z)ᴴ) (i, a) (j, b) = ∑ l, (L z * X) (i, a) (j, l) * star (K z b l) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
        · exact Finset.sum_congr rfl fun l _ => by rw [conjTranspose_apply, on]
        · intro j' _ h; exact Finset.sum_eq_zero fun l _ => by rw [conjTranspose_apply, off _ _ _ _ _ h, star_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      have r2 : ∀ l, (L z * X) (i, a) (j, l) = ∑ k, K z a k * X (i, k) (j, l) := fun l => by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun k _ => by rw [on]
        · intro i' _ h; exact Finset.sum_eq_zero fun k _ => by rw [off _ _ _ _ _ h, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [r1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [r2, Matrix.mul_apply, conjTranspose_apply]; rfl
    rw [e]
    exact posSemidef_sum _ fun z _ => hX.mul_mul_conjTranspose_same _

/-- Such a map keeps the whole of the chances exactly when the branches make up one. -/
theorem keeps_the_whole {κ : Type*} [Fintype κ] (K : κ → Matrix (Fin m) (Fin n) ℂ) : (∀ X, (∑ z, K z * X * (K z)ᴴ).trace = X.trace) ↔ ∑ z, (K z)ᴴ * K z = 1 := by
  have e : ∀ X, (∑ z, K z * X * (K z)ᴴ).trace = ((∑ z, (K z)ᴴ * K z) * X).trace := fun X => by
    rw [trace_sum, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [trace_mul_comm, ← Matrix.mul_assoc]
  refine ⟨fun h => ?_, fun h X => by rw [e, h, one_mul]⟩
  ext i j
  have := h (single j i 1)
  rw [e] at this
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at this
  rw [this, Matrix.one_apply]; simp [trace, single_apply, ite_and]

/-- turning a matrix over its diagonal -/
def over (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ

/-- **The copy can't be left out.** Turning over the diagonal keeps every positive matrix positive, and with a copy beside it, it doesn't. -/
theorem the_copy_is_needed : (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.PosSemidef → (over 2 X).PosSemidef) ∧
    ¬ ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X.PosSemidef → (beside (over 2) X).PosSemidef := by
  refine ⟨fun X h => h.transpose, fun h => ?_⟩
  have := (h _ (posSemidef_vecMulVec_self_star (agree 2))).re_dotProduct_nonneg fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  simp [dotProduct, mulVec, Fintype.sum_prod_type, beside, vecMulVec_apply, agree] at this
  change 0 ≤ (0 : ℂ).re + -(1 : ℂ).re + ((0 : ℂ).re + -(1 : ℂ).re) at this
  norm_num at this

end PaperFive

#print axioms PaperFive.with_a_copy
#print axioms PaperFive.the_copy_is_needed
