/-
Paper 13, Theorem 1. The nineteen assumptions hold together.

One family of systems satisfies all of them: `n` strips, the model of Paper 50. Its records are those
of Paper 1, and its operators are the complex matrices with `n` rows.
-/
import WhatFollows
import TheStripsMeetIt
import TheStripsAreAnExample
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder Kronecker

namespace Paper13

/-! ## Records -/

section Records
open Minimal
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- The records of `n` strips cost 1 each, and there is room for `2 n`. -/
theorem records_of_the_strips : Budget (Paper1.flat n 1) (fun P : Page n => P.book) (2 * n) ∧
    LeastCost (Paper1.flat n 1) (2 * n) 1 ∧ Persistence (Paper1.crossed (m := m) σ) (fun P : Page n => P.book) ∧
    Return (Paper1.crossed (m := m) σ) fun P : Page n => P.book :=
  ⟨fun P => by simpa using Paper1.the_budget (n := n) zero_le_one P.book, ⟨one_pos, (Paper1.the_floor n _ 1).1⟩,
    (Paper1.kept_and_reversible σ).1, (Paper1.kept_and_reversible σ).2⟩

end Records

/-! ## Comparison -/

section Comparison
variable {n : ℕ}

/-- The comparison of two lists of `n` complex numbers: the real part of their inner product. -/
noncomputable def usual (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (star x ⬝ᵥ y).re) (by intros; simp [add_dotProduct]) (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])

/-- What a matrix does to a list. -/
def acts (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] ((Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) where
  toFun M := { toFun := fun x => M *ᵥ x, map_add' := mulVec_add M, map_smul' := fun r x => by simp [mulVec_smul] }
  map_one' := LinearMap.ext fun x => one_mulVec x
  map_mul' M N := LinearMap.ext fun x => (mulVec_mulVec x M N).symm
  map_zero' := LinearMap.ext fun x => zero_mulVec x
  map_add' M N := LinearMap.ext fun x => add_mulVec M N x
  commutes' r := LinearMap.ext fun x => by
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) r) *ᵥ x = r • x
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

theorem acts_injective (n : ℕ) : Function.Injective (acts n) := fun M N h => by
  ext i j
  have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [acts] using this

/-- All complex matrices together satisfy the four conditions. -/
theorem comparison_of_the_strips (n : ℕ) : Comparison (usual n) ∧ Finiteness (usual n) ∧
    Adjoints (usual n) (acts n).range ∧ HasQuarterTurn (usual n) (acts n).range := by
  let E := AlgEquiv.ofInjective (acts n) (acts_injective n)
  refine from_complex_matrices _ _ ⟨n, LinearMap.id, E.symm.toAlgHom, Function.surjective_id, fun _ _ => rfl, fun a x => ?_,
    fun a => ⟨E (E.symm a)ᴴ, E.symm_apply_apply _⟩, ⟨E (I • 1), E.symm_apply_apply _⟩⟩
  obtain ⟨M, rfl⟩ := E.surjective a
  change acts n M x = (E.symm (E M)) *ᵥ x
  rw [E.symm_apply_apply]; rfl

/-- The operators of a classical system with `n` states: each state is multiplied by a number of its own. -/
noncomputable def classical (n : ℕ) : (Fin n → ℂ) →ₐ[ℝ] ((Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) := (acts n).comp (diagonalAlgHom ℝ)

/-- **A classical system satisfies the four conditions too.** All its operators commute. -/
theorem a_classical_system_too (n : ℕ) : (Comparison (usual n) ∧ Finiteness (usual n) ∧
    Adjoints (usual n) (classical n).range ∧ HasQuarterTurn (usual n) (classical n).range) ∧
    ∀ a ∈ (classical n).range, ∀ b ∈ (classical n).range, a * b = b * a := by
  refine ⟨?_, ?_⟩
  · have inj : Function.Injective (classical n) := (acts_injective n).comp fun _ _ h => diagonal_injective h
    let E := AlgEquiv.ofInjective (classical n) inj
    refine from_complex_matrices _ _ ⟨n, LinearMap.id, (diagonalAlgHom ℝ).comp E.symm.toAlgHom, Function.surjective_id, fun _ _ => rfl, fun a x => ?_,
      fun a => ⟨E (star (E.symm a)), ?_⟩, ⟨E fun _ => I, ?_⟩⟩
    · obtain ⟨d, rfl⟩ := E.surjective a
      change acts n (diagonal d) x = diagonal (E.symm (E d)) *ᵥ x
      rw [E.symm_apply_apply]; rfl
    · change diagonal (E.symm (E (star (E.symm a)))) = (diagonal (E.symm a))ᴴ
      rw [E.symm_apply_apply, diagonal_conjTranspose]
    · change diagonal (E.symm (E fun _ => I)) = _
      rw [E.symm_apply_apply, smul_one_eq_diagonal]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

open Minimal.Stages in
/-- This is the comparison of the strips: the overlap of a setting with the result of a run is half of
it. And the runs of the strips, combined with real numbers, are all matrices. -/
theorem overlaps_of_the_strips [Movers] (n : ℕ) :
    (∀ (e x : Reading n) (u : Run n), (score e u x : ℝ) = usual n (vec e) (acts n (mat1 u) (vec x)) / 2) ∧
    Submodule.span ℝ (Set.range (mat1 (n := n))) = ⊤ := by
  obtain ⟨h1, h2, -, -⟩ := PaperFive.the_strips n
  refine ⟨fun e x u => ?_, h2⟩
  rw [h1, PaperFive.score_is]; rfl

end Comparison

/-! ## Pairs -/

section Pairs
variable {n₁ n₂ : ℕ}

/-- The operators of the first part of a pair. -/
def first (n₁ n₂ : ℕ) : Matrix (Fin n₁) (Fin n₁) ℂ →ₐ[ℝ] Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ where
  toFun a := a ⊗ₖ 1
  map_one' := one_kronecker_one
  map_mul' a b := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' a b := add_kronecker _ _ _
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]

/-- The operators of the second part of a pair. -/
def second (n₁ n₂ : ℕ) : Matrix (Fin n₂) (Fin n₂) ℂ →ₐ[ℝ] Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ where
  toFun b := 1 ⊗ₖ b
  map_one' := one_kronecker_one
  map_mul' a b := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' a b := kronecker_add _ _ _
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]

theorem pairs_of_the_strips (n₁ n₂ : ℕ) : PartsCommute (first n₁ n₂).range (second n₁ n₂).range ∧
    OneTurn (first n₁ n₂).range (second n₁ n₂).range ∧ MakeThePair (first n₁ n₂).range (second n₁ n₂).range := by
  refine ⟨?_, ⟨I • 1, ⟨I • 1, ?_⟩, ⟨I • 1, ?_⟩, by simp [smul_smul], fun c => by simp⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change (a ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) * ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ b) = (1 ⊗ₖ b) * (a ⊗ₖ 1)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · change (I • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ) = _
    rw [smul_kronecker, one_kronecker_one]
  · change (1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ (I • (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) = _
    rw [kronecker_smul, one_kronecker_one]
  · rw [MakeThePair, eq_top_iff]; intro X _
    rw [matrix_eq_sum_single X]
    refine sum_mem fun p _ => sum_mem fun q _ => ?_
    have : single p q (X p q) = first n₁ n₂ (single p.1 q.1 (X p q)) * second n₁ n₂ (single p.2 q.2 1) := by
      change _ = (single p.1 q.1 (X p q) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) * ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ single p.2 q.2 1)
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [kroneckerMap_apply, single_apply, Prod.ext_iff]
      by_cases h1 : p.1 = i <;> by_cases h2 : p.2 = j <;> by_cases h3 : q.1 = k <;> by_cases h4 : q.2 = l <;> simp [h1, h2, h3, h4]
    rw [this]
    exact mul_mem ((le_sup_left : (first n₁ n₂).range ≤ _) ⟨_, rfl⟩) ((le_sup_right : (second n₁ n₂).range ≤ _) ⟨_, rfl⟩)

end Pairs

/-! ## Copies -/

/-- What a matrix does to a state. -/
def carries {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem copies_of_the_strips {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Copies (carries U) := by
  rw [copies_group]
  by_cases h : Nonempty (Fin n)
  · obtain ⟨i⟩ := h
    refine ⟨fun z => if z = (i, i) then U else 0, fun X => ?_⟩
    rw [Finset.sum_eq_single (i, i)]
    · simp [carries]
    · intro z _ hz; simp [hz]
    · simp
  · refine ⟨fun _ => 0, fun X => ?_⟩
    ext a; exact absurd ⟨a⟩ h

/-! ## The theorem -/

/-- All effects of the system of `n` strips. -/
def effects (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {E | IsEffect ⊤ E}

/-- **Theorem 1. All nineteen hold together.** For `n + 1` strips: the four conditions on records, the
four on comparison, the four on answers with every effect as an answer, additive chances and the rule
of the squares, the three conditions on pairs of such systems, and the condition on copies for
whatever a matrix does. -/
theorem all_together (n k : ℕ) {m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1 + 1))) :
    (Budget (Paper1.flat (n + 1) 1) (fun P : Minimal.Page (n + 1) => P.book) (2 * (n + 1 : ℕ)) ∧
      LeastCost (Paper1.flat (n + 1) 1) (2 * (n + 1 : ℕ)) 1 ∧
      Persistence (Paper1.crossed (m := m) σ) (fun P : Minimal.Page (n + 1) => P.book) ∧
      Return (Paper1.crossed (m := m) σ) fun P : Minimal.Page (n + 1) => P.book) ∧
    (Comparison (usual (n + 1)) ∧ Finiteness (usual (n + 1)) ∧ Adjoints (usual (n + 1)) (acts (n + 1)).range ∧
      HasQuarterTurn (usual (n + 1)) (acts (n + 1)).range) ∧
    ((∀ E ∈ effects (n + 1), IsEffect ⊤ E) ∧ Negations (effects (n + 1)) ∧ Parts (effects (n + 1)) ∧
      Sums (effects (n + 1)) ∧ Enough ⊤ (effects (n + 1))) ∧
    (Additive ⊤ (fun E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => (E 0 0).re) ∧ Names squares ∧ ∀ M, Division M squares) ∧
    (PartsCommute (first (n + 1) k).range (second (n + 1) k).range ∧ OneTurn (first (n + 1) k).range (second (n + 1) k).range ∧
      MakeThePair (first (n + 1) k).range (second (n + 1) k).range) ∧
    ∀ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Copies (carries U) := by
  refine ⟨records_of_the_strips σ, comparison_of_the_strips _, (answers_group ⊤ _).2 rfl, ⟨?_, squares_satisfy_both⟩,
    pairs_of_the_strips _ _, copies_of_the_strips⟩
  rw [additive_group]
  refine ⟨single 0 0 1, Algebra.mem_top, ?_, by simp [Matrix.trace_single_eq_same], fun E _ => ?_⟩
  · have := posSemidef_vecMulVec_self_star (Pi.single (0 : Fin (n + 1)) (1 : ℂ))
    convert this using 1
    ext i j; simp [vecMulVec_apply, single_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp_all
  · rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]; simp

/-! ## One page for the records and for the comparison -/

section OnePage
open Minimal Minimal.Stages

/-- **The records and the runs belong to one and the same page.** Take `n` strips and a reference, and
let every exchange be available. The run `u` on the strips is carried out on this page, beginning with
nothing recorded and leaving the reference as it is. The overlap of `e` with the readings that the page
then has is half of the comparison of `e` with the result of the matrix of `u`. The real sums of these
matrices are all complex matrices. -/
theorem one_page_for_both (n : ℕ) :
    letI : Movers := aMoverForEachTwo
    (∀ (e x : Reading n) (u : Run n),
      (Simple.score e (Minimal.run (everyExchange (n + 1)) (u.map (onPage fun i => finProdFinEquiv
        ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ))) (blank x)).reads : ℝ) =
        usual n (vec e) (acts n (mat1 u) (vec x)) / 2) ∧
    Submodule.span ℝ (Set.range (mat1 (n := n))) = ⊤ := by
  let _ : Movers := aMoverForEachTwo
  refine ⟨fun e x u => ?_, (overlaps_of_the_strips n).2⟩
  have h : (Minimal.run (everyExchange (n + 1)) (u.map (onPage fun i => finProdFinEquiv
      ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ))) (blank x)).reads = Minimal.Stages.run u x :=
    (the_page_has_the_form n).2 u x
  rw [h]
  exact (overlaps_of_the_strips n).1 e x u

end OnePage

end Paper13
