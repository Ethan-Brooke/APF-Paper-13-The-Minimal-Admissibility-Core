/-
Paper 5, the general theorem, first part. A finite system is given by a real space `V` with a positive score, and by the operators `A` that can be
asked of it. If one of them is a quarter turn that goes with all the others, the system is a system of complex matrices. No circle is needed.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module

set_option autoImplicit false

open Complex LinearMap
open scoped InnerProductSpace ComplexConjugate

namespace PaperFive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A quarter turn that goes with everything: `J` twice is the inversion, and `J` goes with every operator that can be asked. The operators that
can be asked are closed under reversal, that is, under the adjoint for the score. -/
structure QuarterTurn (A : Subalgebra ℝ (V →ₗ[ℝ] V)) (J : V →ₗ[ℝ] V) : Prop where
  back : ∀ a ∈ A, adjoint a ∈ A
  asked : J ∈ A
  twice : J * J = -1
  goes : ∀ a ∈ A, J * a = a * J

variable {A : Subalgebra ℝ (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem twice_at (h : J * J = -1) (x : V) : J (J x) = -x := by
  have := congrArg (fun f : V →ₗ[ℝ] V => f x) h
  simpa using this

/-- **Theorem 1. Such a quarter turn keeps the score.** This is not put in: it follows from its going with its own reverse. -/
theorem keeps_the_score (q : QuarterTurn A J) : adjoint J = -J ∧ ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have go : ∀ x, J (adjoint J x) = adjoint J (J x) := fun x => congrArg (fun f : V →ₗ[ℝ] V => f x) (q.goes _ (q.back J q.asked))
  have two := twice_at q.twice
  have two' : ∀ x, adjoint J (adjoint J x) = -x := fun x => ext_inner_right ℝ fun y => by
    rw [adjoint_inner_left, adjoint_inner_left, two, inner_neg_right, inner_neg_left]
  have one : ∀ x, adjoint J (J x) = x := by
    intro x
    set y := adjoint J (J x) - x with hy
    have k : adjoint J (J y) = -y := by
      rw [hy, map_sub, map_sub, go (J x), two, map_neg, map_neg, two', neg_neg, neg_sub]
    have : ⟪J y, J y⟫_ℝ = -⟪y, y⟫_ℝ := by rw [← adjoint_inner_left, k, inner_neg_left]
    have z : y = 0 := by
      have a := real_inner_self_nonneg (x := J y); have b := real_inner_self_nonneg (x := y)
      exact inner_self_eq_zero.1 (le_antisymm (by linarith) b)
    exact sub_eq_zero.1 z
  refine ⟨LinearMap.ext fun x => ?_, fun x y => by rw [← adjoint_inner_left, one]⟩
  have := one (J x)
  rw [two, map_neg] at this
  rw [LinearMap.neg_apply, ← this, neg_neg]

/-! ## The complex pairing -/

/-- The pairing with its second part: the score, and the score after a quarter turn. -/
def pairing (J : V →ₗ[ℝ] V) (x y : V) : ℂ := ⟪x, y⟫_ℝ + ⟪J x, y⟫_ℝ * I

theorem turned_against_itself (q : QuarterTurn A J) (x : V) : ⟪J x, x⟫_ℝ = 0 := by
  have : ⟪J x, x⟫_ℝ = -⟪J x, x⟫_ℝ := by
    conv_lhs => rw [real_inner_comm, ← adjoint_inner_left, (keeps_the_score q).1, LinearMap.neg_apply, inner_neg_left]
  linarith

/-- **The score is the real part of a complex inner product,** in which `J` is the number `i`, and every operator that can be asked has the same
reverse as before. -/
theorem the_complex_pairing (q : QuarterTurn A J) :
    (∀ x y, (pairing J x y).re = ⟪x, y⟫_ℝ) ∧ (∀ x y, pairing J y x = conj (pairing J x y)) ∧ (∀ x y z, pairing J x (y + z) = pairing J x y + pairing J x z) ∧
    (∀ x y, pairing J x (J y) = I * pairing J x y) ∧ (∀ x, pairing J x x = (⟪x, x⟫_ℝ : ℝ)) ∧ ∀ a ∈ A, ∀ x y, pairing J (a x) y = pairing J x (adjoint a y) := by
  obtain ⟨h1, h2⟩ := keeps_the_score q
  have sw : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ := fun x y => by rw [← adjoint_inner_right, h1, LinearMap.neg_apply, inner_neg_right]
  refine ⟨fun x y => by simp [pairing], fun x y => ?_, fun x y z => ?_, fun x y => ?_, fun x => ?_, fun a ha x y => ?_⟩
  · simp only [pairing, map_add, map_mul, conj_ofReal, conj_I]
    rw [real_inner_comm x y, sw y x, real_inner_comm (J x) y]; push_cast; ring
  · simp only [pairing, inner_add_right]; push_cast; ring
  · simp only [pairing, h2]
    rw [sw x y]; push_cast
    linear_combination (⟪x, J y⟫_ℝ : ℂ) * I_mul_I
  · simp [pairing, turned_against_itself q x]
  · simp only [pairing]
    rw [adjoint_inner_right, adjoint_inner_right]
    have : J (a x) = a (J x) := congrArg (fun f : V →ₗ[ℝ] V => f x) (q.goes a ha)
    rw [this]

/-! ## The space as a complex space -/

/-- `a + b i` acts as `a + b J`. -/
def times (J : V →ₗ[ℝ] V) (z : ℂ) (x : V) : V := z.re • x + z.im • J x

omit [FiniteDimensional ℝ V] in
theorem times_facts (h : J * J = -1) : (∀ x, times J 1 x = x) ∧ (∀ z w x, times J (z * w) x = times J z (times J w x)) ∧ (∀ z, times J z 0 = 0) ∧
    (∀ z x y, times J z (x + y) = times J z x + times J z y) ∧ (∀ z w x, times J (z + w) x = times J z x + times J w x) ∧ (∀ x, times J 0 x = 0) := by
  refine ⟨fun x => by simp [times], fun z w x => ?_, fun z => by simp [times], fun z x y => ?_, fun z w x => ?_, fun x => by simp [times]⟩
  · simp only [times, mul_re, mul_im, map_add, map_smul, twice_at h]; module
  · simp only [times, map_add]; module
  · simp only [times, add_re, add_im]; module

theorem pairing_times (q : QuarterTurn A J) (z : ℂ) (x y : V) : pairing J (times J z x) y = conj z * pairing J x y := by
  simp only [pairing, times, map_add, map_smul, twice_at q.twice, inner_add_left, inner_smul_left, inner_neg_left, conj_trivial]
  apply Complex.ext <;> simp

/-- The same space, to be read as a complex one. -/
def Cx (_ : QuarterTurn A J) : Type _ := V

noncomputable section

variable (q : QuarterTurn A J)

instance : AddCommGroup (Cx q) := inferInstanceAs (AddCommGroup V)

instance : SMul ℂ (Cx q) := ⟨fun z x => times (V := V) J z x⟩

theorem smul_is (z : ℂ) (x : V) : ((z • (show Cx q from x) : Cx q) : V) = times J z x := rfl

instance : Module ℂ (Cx q) where
  one_smul x := (times_facts q.twice).1 x
  mul_smul z w x := (times_facts q.twice).2.1 z w x
  smul_zero z := (times_facts q.twice).2.2.1 z
  smul_add z x y := (times_facts q.twice).2.2.2.1 z x y
  add_smul z w x := (times_facts q.twice).2.2.2.2.1 z w x
  zero_smul x := (times_facts q.twice).2.2.2.2.2 x

omit [FiniteDimensional ℝ V] in
theorem pairing_add_left (x y z : V) : pairing J (x + y) z = pairing J x z + pairing J y z := by
  simp only [pairing, map_add, inner_add_left]; push_cast; ring

/-- The inner product of the complex space. -/
@[instance_reducible] def core : InnerProductSpace.Core ℂ (Cx q) where
  inner x y := pairing J x y
  conj_inner_symm x y := ((the_complex_pairing q).2.1 y x).symm
  re_inner_nonneg x := (((the_complex_pairing q).1 x x).symm ▸ real_inner_self_nonneg : 0 ≤ (pairing J x x).re)
  add_left x y z := pairing_add_left (V := V) x y z
  smul_left x y z := pairing_times q z x y
  definite x h := (inner_self_eq_zero (𝕜 := ℝ) (E := V)).1 (by exact_mod_cast ((the_complex_pairing q).2.2.2.2.1 x).symm.trans h)

instance : NormedAddCommGroup (Cx q) := (core q).toNormedAddCommGroup
instance : InnerProductSpace ℂ (Cx q) := InnerProductSpace.ofCore (core q).toCore

/-- The step from the one reading to the other. It changes nothing. -/
def same : V ≃ₗ[ℝ] Cx q where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    change r • x = times J (r : ℂ) x
    simp [times]
  left_inv _ := rfl
  right_inv _ := rfl

theorem same_turn (x : V) : same q (J x) = I • same q x := by
  change J x = times J I x
  simp [times]
theorem same_inner (x y : V) : ⟪same q x, same q y⟫_ℂ = pairing J x y := rfl

instance : FiniteDimensional ℂ (Cx q) :=
  have : FiniteDimensional ℝ (Cx q) := (same q).finiteDimensional
  Module.Finite.of_restrictScalars_finite ℝ ℂ (Cx q)

theorem goes_with_times {a : V →ₗ[ℝ] V} (q : QuarterTurn A J) (ha : a ∈ A) (z : ℂ) (x : V) : a (times J z x) = times J z (a x) := by
  have : a (J x) = J (a x) := (congrArg (fun f : V →ₗ[ℝ] V => f x) (q.goes a ha)).symm
  simp only [times, map_add, map_smul, this]

/-- Every operator that can be asked is a complex linear map of the complex space. -/
def linear : A →ₐ[ℝ] (Cx q →ₗ[ℂ] Cx q) where
  toFun a := { toFun := fun x => same q (a.1 ((same q).symm x)), map_add' := fun x y => by simp
               map_smul' := fun z x => goes_with_times q a.2 z x }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := LinearMap.ext fun x => by
    change r • ((same q).symm x) = times J (r : ℂ) x
    simp [times]; rfl

theorem linear_reverse (a : A) : linear q ⟨adjoint a.1, q.back a a.2⟩ = adjoint (linear q a) := by
  rw [eq_adjoint_iff]
  intro x y
  have := (the_complex_pairing q).2.2.2.2.2 (adjoint a.1) (q.back a a.2) x y
  rw [adjoint_adjoint] at this
  exact this

end

/-- **Theorem 2. The system is a system of complex matrices.** There are coordinates, `n` complex numbers for each vector of the space, in which the
quarter turn is multiplication by `i`, the score is the real part of the usual inner product, every operator that can be asked is a complex
matrix, products of operators are products of matrices, and the reverse of an operator is the conjugate transpose. -/
theorem complex_matrices (q : QuarterTurn A J) : ∃ (n : ℕ) (e : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n)) (M : A →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ),
    (∀ x, e (J x) = I • e x) ∧ (∀ x y, ⟪x, y⟫_ℝ = (⟪e x, e y⟫_ℂ).re) ∧ (∀ (a : A) x, e (a.1 x) = WithLp.toLp 2 ((M a).mulVec (e x).ofLp)) ∧
    M ⟨J, q.asked⟩ = I • 1 ∧ (∀ a : A, M ⟨adjoint a.1, q.back a a.2⟩ = (M a).conjTranspose) ∧ Function.Injective M := by
  classical
  let b := stdOrthonormalBasis ℂ (Cx q)
  let e : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin _) := (same q).trans (b.repr.toLinearEquiv.restrictScalars ℝ)
  let M : A →ₐ[ℝ] Matrix (Fin _) (Fin _) ℂ := ((LinearMap.toMatrixAlgEquiv b.toBasis).toAlgHom.restrictScalars ℝ).comp (linear q)
  have he : ∀ x, e x = b.repr (same q x) := fun _ => rfl
  have hM : ∀ a, M a = LinearMap.toMatrix b.toBasis b.toBasis (linear q a) := fun _ => rfl
  refine ⟨_, e, M, fun x => ?_, fun x y => ?_, fun a x => ?_, ?_, fun a => ?_, fun a a' h => ?_⟩
  · rw [he, same_turn, map_smul, he]
  · rw [he, he, LinearIsometryEquiv.inner_map_map, same_inner, (the_complex_pairing q).1]
  · have := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (linear q a) (same q x)
    rw [← hM] at this
    refine WithLp.ofLp_injective 2 ?_
    funext i
    exact (congrFun this i).symm
  · have : linear q ⟨J, q.asked⟩ = I • 1 := LinearMap.ext fun x => same_turn q x
    rw [hM, this, map_smul]
    congr 1
    exact LinearMap.toMatrix_one _
  · rw [hM, hM, linear_reverse, LinearMap.toMatrix_adjoint]
  · have := (LinearMap.toMatrix b.toBasis b.toBasis).injective (h : LinearMap.toMatrix _ _ _ = LinearMap.toMatrix _ _ _)
    exact Subtype.ext (LinearMap.ext fun x => congrArg (fun f : Cx q →ₗ[ℂ] Cx q => f x) this)

end PaperFive
