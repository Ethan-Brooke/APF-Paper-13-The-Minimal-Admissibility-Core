/-
Paper 13, Theorem 2. None of the nineteen assumptions follows from the others of its group.

For each of them there is a system in which the others of its group hold and this one fails. The
definitions are those of `TheAssumptions.lean`.
-/
import TheAssumptions
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Finsupp.Supported

set_option autoImplicit false

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

namespace Paper13

/-! ## Group 1. Records -/

section Records
open Finset

/-- one step leads from each number to the next, and nothing leads back -/
def next (x y : ℕ) : Prop := y = x + 1

theorem it_only_grows {x y : ℕ} (h : Reached next x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => rw [s]; omega

theorem no_way_back (x : ℕ) : ¬ Reached next (x + 1) x := fun h => by have := it_only_grows h; omega

/-- the price is the number of records -/
def count (A : Finset ℕ) : ℝ := A.card

theorem count_floor (C : ℝ) : LeastCost count C 1 := ⟨one_pos, fun A r h _ => by simp [count, card_insert_of_notMem h]⟩

theorem range_keeps : Persistence next range := fun x y s => by rw [s]; exact range_subset_range.2 (Nat.le_succ x)

theorem range_returns : Return next range := fun x y s h => by rw [s] at h; exact absurd (congrArg card h) (by simp)

/-- **The budget is needed.** Ever more records are made, and no step can be undone. -/
theorem without_the_budget : (¬ ∃ C, Budget count range C) ∧ (∀ C, LeastCost count C 1) ∧
    Persistence next range ∧ Return next range ∧ ∀ x, ¬ Reached next (x + 1) x := by
  refine ⟨?_, count_floor, range_keeps, range_returns, no_way_back⟩
  rintro ⟨C, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have := h n
  simp [count] at this; linarith

/-- the `i`th record costs half as much as the one before -/
noncomputable def halves (A : Finset ℕ) : ℝ := ∑ i ∈ A, (1 / 2 : ℝ) ^ (i + 1)

theorem halves_range (n : ℕ) : halves (range n) = 1 - (1 / 2 : ℝ) ^ n := by
  unfold halves
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- **The least cost is needed.** Every record has a cost, the budget is 1, and no step can be undone. -/
theorem without_the_least_cost : Budget halves range 1 ∧ (¬ ∃ ε, LeastCost halves 1 ε) ∧
    Persistence next range ∧ Return next range ∧ ∀ x, ¬ Reached next (x + 1) x := by
  have b : ∀ x, halves (range x) ≤ 1 := fun x => by
    rw [halves_range]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) x]
  refine ⟨b, ?_, range_keeps, range_returns, no_way_back⟩
  rintro ⟨ε, pos, h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℝ) < 1)
  have e : insert n (range n) = range (n + 1) := range_add_one.symm
  have k := h (range n) n (by simp) (by rw [e]; exact b _)
  rw [e, halves_range, halves_range, pow_succ] at k
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  linarith

/-- a mark that is made and removed again -/
def toggles (x y : Bool) : Prop := y = !x
/-- there is a record while the mark is there -/
def marked (x : Bool) : Finset ℕ := if x then {0} else ∅

/-- **Persistence is needed.** A record is made, and the change can be undone. -/
theorem without_persistence : Budget count marked 1 ∧ LeastCost count 1 1 ∧ (¬ Persistence toggles marked) ∧
    Return toggles marked ∧ marked true ≠ marked false ∧ Reached toggles false true ∧ Reached toggles true false := by
  have s : ∀ x, toggles x (!x) := fun x => rfl
  refine ⟨fun x => by cases x <;> simp [count, marked], count_floor 1, fun k => ?_, fun x y h _ => ?_,
    by simp [marked], Relation.ReflTransGen.single (s false), Relation.ReflTransGen.single (s true)⟩
  · have := k true false (s true); simp [marked] at this
  · rw [h]; exact Relation.ReflTransGen.single (by simp [toggles])

/-- nothing is ever recorded -/
def nothing (_ : ℕ) : Finset ℕ := ∅

/-- **The return is needed.** No record is ever made, and no step can be undone. -/
theorem without_the_return : Budget count nothing 0 ∧ LeastCost count 0 1 ∧ Persistence next nothing ∧
    (¬ Return next nothing) ∧ ∀ x, ¬ Reached next (x + 1) x :=
  ⟨fun x => by simp [count, nothing], count_floor 0, fun _ _ _ => subset_rfl, fun h => no_way_back 0 (h 0 1 rfl rfl), no_way_back⟩

end Records

/-! ## Group 2. Comparison -/

section First
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- On a space of finite dimension (C2) holds for every comparison. -/
theorem finite_when_spanned (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : Finset V)
    (h : Submodule.span ℝ (t : Set V) = ⊤) : Finiteness s :=
  ⟨t, fun w => ⟨w, h ▸ Submodule.mem_top, fun _ => rfl⟩⟩

/-- The operators `α + β J` for an operator `J` with the square `-1`. -/
def turned (J : V →ₗ[ℝ] V) (h : J * J = -1) : ℂ →ₐ[ℝ] (V →ₗ[ℝ] V) := Complex.lift ⟨J, h⟩

theorem turned_apply (J : V →ₗ[ℝ] V) (h : J * J = -1) (z : ℂ) (x : V) :
    turned J h z x = z.re • x + z.im • J x := by
  simp [turned, Complex.liftAux_apply]

theorem turned_turn (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (h : J * J = -1) :
    HasQuarterTurn s (turned J h).range := by
  refine ⟨J, ⟨I, by simp [turned]⟩, fun x y => ?_, ?_⟩
  · have : J (J x) = -x := LinearMap.congr_fun h x
    rw [this]; simp
  · rintro _ ⟨z, rfl⟩ x y
    change s (J (turned J h z x)) y = s (turned J h z (J x)) y
    simp [turned_apply]

end First

/-! ### Without the comparison being positive -/

/-- The turn of two complex numbers, written as four real ones. -/
def turnFour : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun x := ((-x.1.2, x.1.1), (-x.2.2, x.2.1))
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp

theorem turnFour_twice : turnFour * turnFour = -1 := by
  apply LinearMap.ext; intro x; ext <;> simp [turnFour]

/-- A comparison that is positive on the first number and negative on the second. -/
def mixed : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1.1 * y.1.1 + x.1.2 * y.1.2 - x.2.1 * y.2.1 - x.2.2 * y.2.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

theorem mixed_apply (x y : (ℝ × ℝ) × (ℝ × ℝ)) :
    mixed x y = x.1.1 * y.1.1 + x.1.2 * y.1.2 - x.2.1 * y.2.1 - x.2.2 * y.2.2 := rfl

/-- **Comparison is needed.** -/
theorem without_the_comparison :
    ¬ Comparison mixed ∧ ¬ Comparison (-mixed) ∧ Finiteness mixed ∧
    Adjoints mixed (turned turnFour turnFour_twice).range ∧
    HasQuarterTurn mixed (turned turnFour turnFour_twice).range := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, turned_turn _ _ _⟩
  · have := h.2 ((0, 0), (1, 0)); norm_num [mixed_apply] at this
  · have := h.2 ((1, 0), (0, 0)); norm_num [mixed_apply] at this
  · classical
    refine finite_when_spanned _ {((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))} ?_
    rw [eq_top_iff]; rintro ⟨⟨a, b⟩, c, d⟩ -
    have : (((a, b), (c, d)) : (ℝ × ℝ) × (ℝ × ℝ)) = a • ((1, 0), (0, 0)) + b • ((0, 1), (0, 0)) +
        c • ((0, 0), (1, 0)) + d • ((0, 0), (0, 1)) := by ext <;> simp
    rw [this]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨conj z, rfl⟩, fun x y => ?_⟩
    change mixed (turned _ _ z x) y = mixed x (turned _ _ (conj z) y)
    simp [turned_apply, mixed_apply, turnFour]; ring

/-! ### Without finiteness -/

/-- The turn of finitely many complex numbers out of infinitely many. -/
noncomputable def turnAll : (ℕ →₀ ℝ × ℝ) →ₗ[ℝ] (ℕ →₀ ℝ × ℝ) :=
  Finsupp.mapRange.linearMap
    { toFun := fun x => (-x.2, x.1), map_add' := by intro x y; ext <;> simp [add_comm]
      map_smul' := by intro r x; ext <;> simp }

theorem turnAll_apply (x : ℕ →₀ ℝ × ℝ) (k : ℕ) : turnAll x k = (-(x k).2, (x k).1) := rfl

theorem turnAll_twice : turnAll * turnAll = -1 := by
  apply LinearMap.ext; intro x; ext k <;> simp [turnAll_apply]

/-- The sum of the products of all entries. -/
noncomputable def dotAll : (ℕ →₀ ℝ × ℝ) →ₗ[ℝ] (ℕ →₀ ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.sum fun k v => v.1 * (y k).1 + v.2 * (y k).2)
    (fun x x' y => Finsupp.sum_add_index' (by simp) (by intros; simp; ring))
    (fun r x y => by
      rw [Finsupp.sum_smul_index' (by simp), smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun k _ => ?_
      simp; ring)
    (fun x y y' => by
      rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun k _ => ?_
      simp; ring)
    (fun r x y => by
      rw [smul_eq_mul, Finsupp.mul_sum]; refine Finsupp.sum_congr fun k _ => ?_
      simp; ring)

theorem dotAll_single (x : ℕ →₀ ℝ × ℝ) (k : ℕ) (v : ℝ × ℝ) :
    dotAll x (Finsupp.single k v) = (x k).1 * v.1 + (x k).2 * v.2 := by
  classical
  change (x.sum fun j u => u.1 * (Finsupp.single k v j).1 + u.2 * (Finsupp.single k v j).2) = _
  rw [Finsupp.sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; rw [Finsupp.single_eq_of_ne hj]; simp
  · intro hk; simp [Finsupp.notMem_support_iff.1 hk]

theorem dotAll_comm (x y : ℕ →₀ ℝ × ℝ) : dotAll x y = dotAll y x := by
  classical
  change (x.sum fun j u => u.1 * (y j).1 + u.2 * (y j).2) = y.sum fun j u => u.1 * (x j).1 + u.2 * (x j).2
  rw [Finsupp.sum_of_support_subset x (Finset.subset_union_left (s₂ := y.support)) _ (by simp),
    Finsupp.sum_of_support_subset y (Finset.subset_union_right (s₁ := x.support)) _ (by simp)]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Finiteness is needed.** Infinitely many places, of which each preparation uses finitely many. -/
theorem without_finiteness :
    Comparison dotAll ∧ ¬ Finiteness dotAll ∧ Adjoints dotAll (turned turnAll turnAll_twice).range ∧
    HasQuarterTurn dotAll (turned turnAll turnAll_twice).range := by
  classical
  refine ⟨⟨dotAll_comm, fun w => ?_⟩, ?_, ?_, turned_turn _ _ _⟩
  · exact Finset.sum_nonneg fun k _ => by nlinarith [mul_self_nonneg (w k).1, mul_self_nonneg (w k).2]
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (t.biUnion fun x => x.support)
    obtain ⟨v, hv, h⟩ := ht (Finsupp.single k (1, 0))
    have hle : Submodule.span ℝ (t : Set (ℕ →₀ ℝ × ℝ)) ≤ LinearMap.ker (Finsupp.lapply k : (ℕ →₀ ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := by
      rw [Submodule.span_le]; intro x hx
      have : k ∉ x.support := fun h => hk (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
      simpa using Finsupp.notMem_support_iff.1 this
    have hv0 : v k = 0 := by simpa using hle hv
    have := h (Finsupp.single k (1, 0))
    rw [dotAll_single, dotAll_single, hv0] at this
    simp at this
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨conj z, rfl⟩, fun x y => ?_⟩
    change dotAll (turned _ _ z x) y = dotAll x (turned _ _ (conj z) y)
    have key : ∀ x y : ℕ →₀ ℝ × ℝ, dotAll (turnAll x) y = - dotAll x (turnAll y) := by
      intro x y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]; ring
      | single k v =>
        have : turnAll (Finsupp.single k v) = Finsupp.single k (-v.2, v.1) := by
          simp [turnAll, Finsupp.mapRange.linearMap_apply]
        rw [this, dotAll_single, dotAll_single, turnAll_apply]; ring
    simp [turned_apply, key]

/-! ### Without adjoints -/

/-- A turn that stretches one direction and shrinks the other. -/
noncomputable def skew : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun x := (-2 * x.2, 1 / 2 * x.1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

theorem skew_twice : skew * skew = -1 := by
  apply LinearMap.ext; intro x; ext <;> simp [skew]

/-- The usual comparison of two pairs of numbers. -/
def dotTwo : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2 * y.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

theorem dotTwo_apply (x y : ℝ × ℝ) : dotTwo x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem dotTwo_comparison : Comparison dotTwo :=
  ⟨fun x y => by simp [dotTwo_apply, mul_comm], fun w => by
    rw [dotTwo_apply]; nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]⟩

theorem dotTwo_finite : Finiteness dotTwo := by
  classical
  refine finite_when_spanned _ {(1, 0), (0, 1)} ?_
  rw [eq_top_iff]; rintro ⟨a, b⟩ -
  have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [this]
  refine add_mem ?_ ?_ <;> exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **Adjoints are needed.** The turn exists here and does not preserve the comparison. -/
theorem without_adjoints :
    Comparison dotTwo ∧ Finiteness dotTwo ∧ ¬ Adjoints dotTwo (turned skew skew_twice).range ∧
    HasQuarterTurn dotTwo (turned skew skew_twice).range ∧ dotTwo (skew (1, 0)) (skew (1, 0)) ≠ dotTwo (1, 0) (1, 0) := by
  refine ⟨dotTwo_comparison, dotTwo_finite, fun h => ?_, turned_turn _ _ _, by norm_num [dotTwo_apply, skew]⟩
  obtain ⟨b, ⟨z, rfl⟩, hb⟩ := h skew ⟨I, by simp [turned]⟩
  have h1 := hb (1, 0) (0, 1)
  have h2 := hb (0, 1) (1, 0)
  change dotTwo _ _ = dotTwo _ (turned _ _ z _) at h1 h2
  simp [turned_apply, dotTwo_apply, skew] at h1 h2
  linarith

/-! ### Without a quarter turn -/

/-- The product of two numbers. -/
def dotOne : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ

/-- **The quarter turn is needed.** One real number has none. -/
theorem without_a_quarter_turn :
    Comparison dotOne ∧ Finiteness dotOne ∧ Adjoints dotOne ⊤ ∧
    ¬ HasQuarterTurn dotOne ⊤ := by
  refine ⟨⟨fun x y => mul_comm x y, fun w => mul_self_nonneg w⟩, ?_, fun a _ => ⟨a, Algebra.mem_top, fun x y => ?_⟩, ?_⟩
  · refine finite_when_spanned _ {1} ?_
    rw [eq_top_iff]; intro a _
    have := Submodule.smul_mem (Submodule.span ℝ (({1} : Finset ℝ) : Set ℝ)) a (Submodule.subset_span (by simp : (1 : ℝ) ∈ (({1} : Finset ℝ) : Set ℝ)))
    rwa [smul_eq_mul, mul_one] at this
  · have h : ∀ z, a z = z * a 1 := fun z => by simpa using a.map_smul z 1
    change a x * y = x * a y
    rw [h x, h y]; ring
  · rintro ⟨J, -, h, -⟩
    have hJ : ∀ z, J z = z * J 1 := fun z => by simpa using J.map_smul z 1
    have h1 : J (J 1) * 1 = -(1 * 1) := h 1 1
    rw [hJ (J 1)] at h1
    nlinarith [mul_self_nonneg (J 1)]

/-! ## Group 3. Answers

The answers of a system with two places are pairs of numbers from 0 to 1, how often the answer is given
at each place. They are written as diagonal matrices. -/

/-- An answer of a system with two places. -/
def at2 (e : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(e.1 : ℂ), (e.2 : ℂ)]

/-- The operators of a classical system with two places. -/
def places : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  mul_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; constructor <;> simp [Matrix.mul_apply, h1, h2, h3, h4]
  add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; constructor <;> simp [h1, h2, h3, h4]
  algebraMap_mem' r := by constructor <;> simp [Matrix.algebraMap_matrix_apply]

theorem at2_inj {e f : ℝ × ℝ} (h : at2 e = at2 f) : e = f := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [at2] at h0 h1
  exact Prod.ext h0 h1

theorem at2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = at2 (1, 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [at2]
theorem at2_add (e f : ℝ × ℝ) : at2 e + at2 f = at2 (e.1 + f.1, e.2 + f.2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [at2]
theorem at2_sub (e f : ℝ × ℝ) : at2 e - at2 f = at2 (e.1 - f.1, e.2 - f.2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [at2]
theorem at2_smul (r : ℝ) (e : ℝ × ℝ) : r • at2 e = at2 (r * e.1, r * e.2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [at2]
theorem at2_pos (e : ℝ × ℝ) : (at2 e).PosSemidef ↔ 0 ≤ e.1 ∧ 0 ≤ e.2 := by
  rw [at2, posSemidef_diagonal_iff]; simp [Fin.forall_fin_two]
theorem at2_mem (e : ℝ × ℝ) : at2 e ∈ places := by constructor <;> simp [at2]

theorem at2_answer {e : ℝ × ℝ} (h : 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1) : IsEffect places (at2 e) :=
  ⟨at2_mem e, (at2_pos e).2 ⟨h.1, h.2.2.1⟩, by
    rw [at2_one, at2_sub, at2_pos]; exact ⟨by simpa using h.2.1, by simpa using h.2.2.2⟩⟩

theorem own_of {S : Set (ℝ × ℝ)} (h : ∀ e ∈ S, 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1) :
    ∀ E ∈ at2 '' S, IsEffect places E := by rintro _ ⟨e, he, rfl⟩; exact at2_answer (h e he)

theorem mem_image {S : Set (ℝ × ℝ)} {e : ℝ × ℝ} : at2 e ∈ at2 '' S ↔ e ∈ S :=
  ⟨fun ⟨_, hf, h⟩ => at2_inj h ▸ hf, fun h => ⟨e, h, rfl⟩⟩

theorem negations_iff {S : Set (ℝ × ℝ)} : Negations (at2 '' S) ↔ (1, 1) ∈ S ∧ ∀ e ∈ S, (1 - e.1, 1 - e.2) ∈ S := by
  unfold Negations
  rw [Set.forall_mem_image, at2_one, mem_image]
  simp only [at2_sub, mem_image]

theorem parts_iff {S : Set (ℝ × ℝ)} : Parts (at2 '' S) ↔ ∀ e ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r * e.1, r * e.2) ∈ S := by
  unfold Parts; rw [Set.forall_mem_image]; simp only [at2_smul, mem_image]

theorem sums_iff {S : Set (ℝ × ℝ)} : Sums (at2 '' S) ↔
    ∀ e ∈ S, ∀ f ∈ S, e.1 + f.1 ≤ 1 → e.2 + f.2 ≤ 1 → (e.1 + f.1, e.2 + f.2) ∈ S := by
  unfold Sums; rw [Set.forall_mem_image]
  simp only [Set.forall_mem_image, at2_add, at2_one, at2_sub, at2_pos, mem_image, sub_nonneg, and_imp]

/-- Two answers that are no multiples of one another are enough for two places. -/
theorem enough_of {S : Set (ℝ × ℝ)} {e f : ℝ × ℝ} (he : e ∈ S) (hf : f ∈ S) (h : e.1 * f.2 - e.2 * f.1 ≠ 0) :
    Enough places (at2 '' S) := by
  intro H hH self
  have d0 : (H 0 0).im = 0 := by
    have := congrFun (congrFun self 0) 0; rw [conjTranspose_apply] at this
    exact Complex.conj_eq_iff_im.1 this
  have d1 : (H 1 1).im = 0 := by
    have := congrFun (congrFun self 1) 1; rw [conjTranspose_apply] at this
    exact Complex.conj_eq_iff_im.1 this
  set a := (H 0 0).re with ha
  set b := (H 1 1).re with hb
  have hHe : H = at2 (a, b) := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [at2] using Complex.ext (by simp [ha]) (by simp [d0])
    · simpa [at2] using hH.1
    · simpa [at2] using hH.2
    · simpa [at2] using Complex.ext (by simp [hb]) (by simp [d1])
  have key : H = ((a * f.2 - b * f.1) / (e.1 * f.2 - e.2 * f.1)) • at2 e +
      ((e.1 * b - e.2 * a) / (e.1 * f.2 - e.2 * f.1)) • at2 f := by
    rw [hHe, at2_smul, at2_smul, at2_add]; congr 1
    refine Prod.ext ?_ ?_ <;>
      simp only [div_mul_eq_mul_div, ← add_div] <;> rw [eq_div_iff h] <;> ring
  rw [key]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩))

/-- A detector of limited contrast: how often it answers at the two places differs by at most one half. -/
def dull : Set (ℝ × ℝ) := {e | 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1 ∧ |e.1 - e.2| ≤ 1 / 2}
/-- A detector that never answers more often at the second place than at the first. -/
def leaning : Set (ℝ × ℝ) := {e | 0 ≤ e.2 ∧ e.2 ≤ e.1 ∧ e.1 ≤ 1}
/-- A detector that answers always or never at each place. -/
def sharp : Set (ℝ × ℝ) := {e | (e.1 = 0 ∨ e.1 = 1) ∧ (e.2 = 0 ∨ e.2 = 1)}
/-- A detector that does not see the difference of the places. -/
def blind : Set (ℝ × ℝ) := {e | 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ e.2 = e.1}

/-- **Negations are needed.** -/
theorem without_negations : (∀ E ∈ at2 '' leaning, IsEffect places E) ∧ ¬ Negations (at2 '' leaning) ∧
    Parts (at2 '' leaning) ∧ Sums (at2 '' leaning) ∧ Enough places (at2 '' leaning) := by
  refine ⟨own_of fun e h => ⟨h.1.trans h.2.1, h.2.2, h.1, h.2.1.trans h.2.2⟩, fun h => ?_, ?_, ?_, ?_⟩
  · have := (negations_iff.1 h).2 (1, 0) (by norm_num [leaning]); norm_num [leaning] at this
  · rw [parts_iff]; rintro e ⟨h1, h2, h3⟩ r r0 r1
    exact ⟨mul_nonneg r0 h1, mul_le_mul_of_nonneg_left h2 r0, by nlinarith [h1.trans h2]⟩
  · rw [sums_iff]; rintro e ⟨h1, h2, h3⟩ f ⟨h4, h5, h6⟩ h7 _
    exact ⟨add_nonneg h1 h4, add_le_add h2 h5, h7⟩
  · exact enough_of (e := (1, 0)) (f := (1, 1)) (by norm_num [leaning]) (by norm_num [leaning]) (by norm_num)

/-- **Parts are needed.** -/
theorem without_parts : (∀ E ∈ at2 '' sharp, IsEffect places E) ∧ Negations (at2 '' sharp) ∧
    ¬ Parts (at2 '' sharp) ∧ Sums (at2 '' sharp) ∧ Enough places (at2 '' sharp) := by
  refine ⟨own_of ?_, ?_, fun h => ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨h | h, h' | h'⟩ <;> simp only at h h' <;> subst h <;> subst h' <;> norm_num
  · rw [negations_iff]; refine ⟨by norm_num [sharp], ?_⟩
    rintro ⟨a, b⟩ ⟨h | h, h' | h'⟩ <;> simp only at h h' <;> subst h <;> subst h' <;> norm_num [sharp]
  · have := parts_iff.1 h (1, 1) (by norm_num [sharp]) (1 / 2) (by norm_num) (by norm_num)
    norm_num [sharp] at this
  · rw [sums_iff]
    rintro ⟨a, b⟩ ⟨h1, h2⟩ ⟨c, d⟩ ⟨h3, h4⟩ h5 h6
    simp only at h1 h2 h3 h4 h5 h6
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      rcases h4 with rfl | rfl <;>
      first | (exfalso; linarith) | norm_num [sharp]
  · exact enough_of (e := (1, 0)) (f := (1, 1)) (by norm_num [sharp]) (by norm_num [sharp]) (by norm_num)

/-- **Sums are needed.** -/
theorem without_sums : (∀ E ∈ at2 '' dull, IsEffect places E) ∧ Negations (at2 '' dull) ∧
    Parts (at2 '' dull) ∧ ¬ Sums (at2 '' dull) ∧ Enough places (at2 '' dull) := by
  have h1 : ((1, 1) : ℝ × ℝ) ∈ dull := by norm_num [dull]
  have h2 : ((1 / 2, 0) : ℝ × ℝ) ∈ dull := by norm_num [dull]
  refine ⟨own_of fun e h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, negations_iff.2 ⟨h1, ?_⟩, parts_iff.2 ?_, fun h => ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    refine ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith, ?_⟩
    simp only; rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]; exact h5
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4, h5⟩ r r0 r1
    simp only at h1 h2 h3 h4 h5
    refine ⟨mul_nonneg r0 h1, mul_le_one₀ r1 h1 h2, mul_nonneg r0 h3, mul_le_one₀ r1 h3 h4, ?_⟩
    simp only; rw [← mul_sub, abs_mul, abs_of_nonneg r0]
    nlinarith [abs_nonneg (a - b)]
  · have := sums_iff.1 h (1 / 2, 0) h2 (1 / 2, 0) h2 (by norm_num) (by norm_num)
    norm_num [dull] at this
  · exact enough_of h2 h1 (by norm_num)

/-- **Enough answers are needed.** -/
theorem without_enough : (∀ E ∈ at2 '' blind, IsEffect places E) ∧ Negations (at2 '' blind) ∧
    Parts (at2 '' blind) ∧ Sums (at2 '' blind) ∧ ¬ Enough places (at2 '' blind) := by
  refine ⟨own_of ?_, ?_, ?_, ?_, fun h => ?_⟩
  · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩; simp only at h1 h2 h3; subst h3; exact ⟨h1, h2, h1, h2⟩
  · rw [negations_iff]; refine ⟨by norm_num [blind], ?_⟩
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩; simp only at h1 h2 h3; subst h3
    exact ⟨by simpa using h2, by simpa using h1, rfl⟩
  · rw [parts_iff]; rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ r r0 r1; simp only at h1 h2 h3; subst h3
    exact ⟨mul_nonneg r0 h1, mul_le_one₀ r1 h1 h2, rfl⟩
  · rw [sums_iff]; rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨c, d⟩ ⟨h4, h5, h6⟩ h7 _
    simp only at h1 h2 h3 h4 h5 h6 h7; subst h3; subst h6; exact ⟨add_nonneg h1 h4, h7, rfl⟩
  · have h1 := h (at2 (1, 0)) (at2_mem _) (by ext i j; fin_cases i <;> fin_cases j <;> simp [at2])
    let same : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {M | M 0 0 = M 1 1}
        add_mem' := by intro a b (h1 : _ = _) (h2 : _ = _); simp [h1, h2]
        zero_mem' := by simp
        smul_mem' := by intro r a (h1 : _ = _); simp [h1] }
    have hle : Submodule.span ℝ (at2 '' blind) ≤ same := by
      rw [Submodule.span_le]; rintro _ ⟨e, he, rfl⟩
      change at2 e 0 0 = at2 e 1 1; simp [at2, he.2.2]
    have : at2 (1, 0) 0 0 = at2 (1, 0) 1 1 := hle h1
    simp [at2] at this

/-! ## Group 4. Chances -/

/-- **That chances add is needed.** The square of a chance is not negative and is one for the sure
answer. -/
theorem without_additive_chances : ∃ p : Matrix (Fin 1) (Fin 1) ℂ → ℝ, (∀ E, IsEffect ⊤ E → 0 ≤ p E) ∧ p 1 = 1 ∧
    ¬ Additive ⊤ p := by
  refine ⟨fun E => (E 0 0).re ^ 2, fun E _ => sq_nonneg _, by simp, fun h => ?_⟩
  have half : IsEffect ⊤ ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    refine ⟨Algebra.mem_top, PosSemidef.one.smul (by norm_num), ?_⟩
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 by module]
    exact PosSemidef.one.smul (by norm_num)
  have two : (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + (1 / 2 : ℝ) • 1 = 1 := by module
  have := h.2.2 _ _ half half (by rw [two]; exact ⟨Algebra.mem_top, .one, by rw [sub_self]; exact .zero⟩)
  rw [two] at this
  norm_num at this

/-- What the first `t` members of a list add to. -/
def upTo {n : ℕ} (x : Fin n → ℝ) (t : ℕ) : ℝ := ∑ j : Fin n, if (j : ℕ) < t then x j else 0

theorem upTo_all {n : ℕ} (x : Fin n → ℝ) : upTo x n = ∑ j, x j := Finset.sum_congr rfl fun j _ => if_pos j.2

theorem upTo_none {n : ℕ} (x : Fin n → ℝ) : upTo x 0 = 0 := Finset.sum_eq_zero fun _ _ => if_neg (Nat.not_lt_zero _)

theorem upTo_next {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : upTo x (i + 1) = upTo x i + x i := by
  have : ∀ j : Fin n, (if (j : ℕ) < i + 1 then x j else 0) = (if (j : ℕ) < i then x j else 0) + if j = i then x j else 0 := fun j => by
    rcases lt_trichotomy j i with h | h | h
    · have := Fin.lt_def.1 h; rw [if_pos (by omega), if_pos this, if_neg h.ne, add_zero]
    · subst h; simp
    · have := Fin.lt_def.1 h; rw [if_neg (by omega), if_neg (by omega), if_neg h.ne', add_zero]
  rw [upTo, Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i x, if_pos (Finset.mem_univ i)]; rfl

theorem upTo_nonneg {n : ℕ} {x : Fin n → ℝ} (h : ∀ j, 0 ≤ x j) (t : ℕ) : 0 ≤ upTo x t :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [h j, le_rfl]

theorem telescope (f : ℕ → ℝ) (n : ℕ) : ∑ i : Fin n, (f (i + 1) - f i) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) n, Finset.sum_range_sub]

/-- The answers are laid end to end on a line, each as long as what it leaves. The chance of an
answer is the increase along its piece of the square of the distance from the start, for a line of
length one. -/
noncomputable def inOrder : Rule where
  chance a i := (upTo (fun j => normSq (a j)) (i + 1) ^ 2 - upTo (fun j => normSq (a j)) i ^ 2) / (∑ j, normSq (a j)) ^ 2
  nonneg a i := by
    refine div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (upTo_nonneg (fun j => normSq_nonneg _) _) ?_ 2)) (sq_nonneg _)
    rw [upTo_next]; exact le_add_of_nonneg_right (normSq_nonneg _)
  whole a h := by
    rw [← Finset.sum_div, telescope (fun t => upTo (fun j => normSq (a j)) t ^ 2), upTo_all, upTo_none]
    field_simp; simp

/-- the place at which the pieces of the `t`th answer begin -/
def start {n : ℕ} (m : Fin n → ℕ) (t : ℕ) : ℕ := ∑ j : Fin n, if (j : ℕ) < t then m j else 0

theorem start_next {n : ℕ} (m : Fin n → ℕ) (i : Fin n) : start m (i + 1) = start m i + m i := by
  have := upTo_next (fun j => (m j : ℝ)) i
  have c : ∀ t, upTo (fun j => (m j : ℝ)) t = (start m t : ℝ) := fun t => by simp [upTo, start]
  rw [c, c] at this; exact_mod_cast this

theorem start_mono {n : ℕ} (m : Fin n → ℕ) {s t : ℕ} (h : s ≤ t) : start m s ≤ start m t :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> omega

theorem place_is {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (k : Fin (m i)) : (finSigmaFinEquiv ⟨i, k⟩ : ℕ) = start m i + k := by
  rw [finSigmaFinEquiv_apply, start]
  congr 1
  have h : (i : ℕ) ≤ n := i.2.le
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => Fin.castLE h j) (fun j _ => by simpa using Fin.lt_def.2 j.2) (fun _ _ _ _ e => Fin.castLE_injective h e) (fun j hj => ?_) fun _ _ => rfl
  exact ⟨⟨j, by simpa using hj⟩, by simp, rfl⟩

/-- **Names are needed.** This rule gives chances that add to one, and it satisfies (P3) for every
`M`. Yet the answer that leaves 1 beside one that leaves 3 has the chance 1/16 if it is listed first,
and 7/16 if it is listed second. -/
theorem without_names : (¬ Names inOrder) ∧ ∀ M, Division M inOrder := by
  constructor
  · intro h
    have := h (Equiv.swap (0 : Fin 2) 1) ![1, ((√3 : ℝ) : ℂ)] 0
    simp only [inOrder, upTo, Fin.sum_univ_two] at this
    norm_num [normSq_ofReal] at this
  · intro M n m a b _ h i
    have blocks : ∀ t : ℕ, upTo (fun j => normSq (b j)) (start m t) = upTo (fun j => normSq (a j)) t := fun t => by
      rw [upTo, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, upTo]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases q : (j : ℕ) < t
      · rw [if_pos q, ← h j]
        refine Finset.sum_congr rfl fun k _ => if_pos ?_
        have := start_mono m (show (j : ℕ) + 1 ≤ t from q)
        rw [start_next] at this; rw [place_is]; have := k.2; omega
      · rw [if_neg q]
        refine Finset.sum_eq_zero fun k _ => if_neg ?_
        have := start_mono m (not_lt.1 q)
        rw [place_is]; omega
    have total : ∑ j, normSq (b j) = ∑ j, normSq (a j) := by
      rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ => h j
    simp only [inOrder, place_is]
    rw [← Finset.sum_div, total]
    congr 1
    have := telescope (fun t => upTo (fun j => normSq (b j)) (start m i + t) ^ 2) (m i)
    simp only [← add_assoc] at this
    rw [this, add_zero, ← start_next, blocks, blocks]

/-- the same chance for every answer, whatever it leaves -/
noncomputable def headcount : Rule where
  chance {n} _ _ := (n : ℝ)⁻¹
  nonneg _ _ := by positivity
  whole {n} a h := by
    have : n ≠ 0 := by rintro rfl; simp at h
    simp [this]

/-- **Division is needed.** The rule that gives each of `n` answers the chance `1/n` respects names.
Of two answers each has 1/2. If the second is divided in two, the first has 1/3. -/
theorem without_division : Names headcount ∧ ¬ Division 3 headcount := by
  refine ⟨fun _ _ _ => rfl, fun h => ?_⟩
  have := h ![1, 2] ![1, ((√2 : ℝ) : ℂ)] (fun _ => 1) (by decide) (fun i => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; fin_cases i <;> simp [normSq_ofReal]) 0
  simp only [headcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  norm_num [Fin.sum_univ_two] at this

/-! ## Group 5. Pairs -/

/-- **That the parts commute is needed.** One system taken twice. -/
theorem without_commuting_parts : let A : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := ⊤
    ¬ PartsCommute A A ∧ OneTurn A A ∧ MakeThePair A A := by
  refine ⟨fun h => ?_, ⟨I • 1, Algebra.mem_top, Algebra.mem_top, by simp [smul_smul], fun a => by simp⟩, sup_idem _⟩
  have := congrFun (congrFun (h !![0, 1; 0, 0] Algebra.mem_top !![0, 0; 1, 0] Algebra.mem_top) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The complex numbers, entered twice in the same way. -/
noncomputable def alike : ℂ →ₐ[ℝ] ℂ × ℂ := (AlgHom.id ℝ ℂ).prod (AlgHom.id ℝ ℂ)
/-- The complex numbers, entered the second time as their conjugates. -/
noncomputable def opposite : ℂ →ₐ[ℝ] ℂ × ℂ := (AlgHom.id ℝ ℂ).prod Complex.conjAe.toAlgHom

/-- **One quarter turn is needed.** Each part is the smallest full system and has a quarter turn of its
own. The pair falls into two halves. -/
theorem without_one_turn : PartsCommute alike.range opposite.range ∧ ¬ OneTurn alike.range opposite.range ∧
    MakeThePair alike.range opposite.range ∧ OneTurn alike.range alike.range ∧ OneTurn opposite.range opposite.range ∧
    ∃ h : ℂ × ℂ, h * h = h ∧ h ≠ 0 ∧ h ≠ 1 := by
  refine ⟨fun a _ b _ => mul_comm a b, ?_, ?_, ⟨(I, I), ⟨I, rfl⟩, ⟨I, rfl⟩, by ext <;> simp, fun c => mul_comm _ c⟩,
    ⟨(I, -I), ⟨I, by simp [opposite]⟩, ⟨I, by simp [opposite]⟩, by ext <;> simp, fun c => mul_comm _ c⟩,
    (1, 0), by simp, by simp, by simp⟩
  · rintro ⟨J, ⟨z, hz⟩, ⟨w, hw⟩, hJ, -⟩
    have h1 : z = J.1 := congrArg Prod.fst hz
    have h2 : z = J.2 := congrArg Prod.snd hz
    have h3 : w = J.1 := congrArg Prod.fst hw
    have h4 : conj w = J.2 := by have := congrArg Prod.snd hw; simpa [opposite] using this
    have real : conj z = z := by rw [← h3.trans h1.symm, h4, ← h2, h3, h1]
    have sq : z * z = -1 := by have := congrArg Prod.fst hJ; simpa [← h1] using this
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 real
    have : r * r = -1 := by exact_mod_cast sq
    nlinarith [mul_self_nonneg r]
  · rw [MakeThePair, eq_top_iff]; rintro ⟨a, b⟩ -
    have hA : ∀ z : ℂ, ((z, z) : ℂ × ℂ) ∈ alike.range ⊔ opposite.range := fun z =>
      (le_sup_left : alike.range ≤ _) ⟨z, rfl⟩
    have hB : ∀ z : ℂ, ((z, conj z) : ℂ × ℂ) ∈ alike.range ⊔ opposite.range := fun z =>
      (le_sup_right : opposite.range ≤ _) ⟨z, by simp [opposite]⟩
    have h1 : ((1, -1) : ℂ × ℂ) ∈ alike.range ⊔ opposite.range := by
      have := mul_mem (hA (-I)) (hB I)
      simpa using this
    have : ((a, b) : ℂ × ℂ) = ((a + b) / 2, (a + b) / 2) + ((a - b) / 2, (a - b) / 2) * (1, -1) := by
      ext <;> simp <;> ring
    rw [this]; exact add_mem (hA _) (mul_mem (hA _) h1)

/-- The multiples of the identity among the complex matrices with two rows. -/
noncomputable def multiples : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ)).restrictScalars ℝ

/-- **That the parts make up the pair is needed.** The pair has more in it than its parts. -/
theorem without_making_the_pair : PartsCommute multiples.range multiples.range ∧
    OneTurn multiples.range multiples.range ∧ ¬ MakeThePair multiples.range multiples.range := by
  have turn : I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ multiples.range :=
    ⟨I, by change algebraMap ℂ _ I = _; rw [Algebra.algebraMap_eq_smul_one]⟩
  refine ⟨?_, ⟨_, turn, turn, by simp [smul_smul], fun a => by simp⟩, fun h => ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change multiples a * multiples b = multiples b * multiples a
    rw [← map_mul, ← map_mul, mul_comm]
  · rw [MakeThePair, sup_idem] at h
    obtain ⟨z, hz⟩ : !![(0 : ℂ), 1; 0, 0] ∈ multiples.range := h ▸ Algebra.mem_top
    have := congrFun (congrFun hz 0) 1
    change algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z 0 1 = _ at this
    simp [Matrix.algebraMap_matrix_apply] at this

/-! ## Group 6. Copies -/

/-- turning a matrix over its diagonal -/
def over (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ

/-- **Copies are needed.** Turning over the diagonal gives no negative chance on the system alone. -/
theorem without_copies : (∀ X, X.PosSemidef → (over 2 X).PosSemidef) ∧ ¬ Copies (over 2) := by
  refine ⟨fun X h => h.transpose, fun h => ?_⟩
  have := (h _ (posSemidef_vecMulVec_self_star fun p => if p.1 = p.2 then 1 else 0)).re_dotProduct_nonneg
    fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  simp [dotProduct, mulVec, Fintype.sum_prod_type, withCopy, vecMulVec_apply] at this
  change 0 ≤ (0 : ℂ).re + -(1 : ℂ).re + ((0 : ℂ).re + -(1 : ℂ).re) at this
  norm_num at this

end Paper13
