/-
Paper 1, Theorem 4, locality, with Theorem 2 beside it: when what can be told apart splits into parts, and when budgets do.

The reading. `X i` is the set of conditions of part `i`, and a condition of the whole gives one to each part. `A` is the set of conditions of the whole that
are allowed. `T i` are the tests on part `i`.

What is assumed is written in each theorem. Three conditions carry it, and section 4 shows by example that none can be left out:
  each test looks at one part;
  any condition of one part goes with any condition of another (`AnyCombination`);
  the bill of the whole is the sum of the bills of the parts.
-/
import WhatCannotBeUndone
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Paper1

variable {ι : Type*} {X : ι → Type*} {O : Type*}

/-! ## 1. What can be told apart splits into the parts -/

/-- the tests on the whole, when each looks at one part -/
def OneAtATime (T : ∀ i, Set (X i → O)) : Set ((∀ i, X i) → O) := {u | ∃ i, ∃ t ∈ T i, u = fun x => t (x i)}

/-- the whole is told apart exactly when some part is -/
theorem told_apart_at_a_part (T : ∀ i, Set (X i → O)) (x y : ∀ i, X i) : ToldApart (OneAtATime T) x y ↔ ∃ i, ToldApart (T i) (x i) (y i) := by
  constructor
  · rintro ⟨_, ⟨i, t, ht, rfl⟩, ne⟩; exact ⟨i, t, ht, ne⟩
  · rintro ⟨i, t, ht, ne⟩; exact ⟨_, ⟨i, t, ht, rfl⟩, ne⟩

/-- not told apart is the same, and that is an equivalence -/
def same {Y : Type*} (T : Set (Y → O)) : Setoid Y where
  r x y := ∀ t ∈ T, t x = t y
  iseqv := ⟨fun _ _ _ => rfl, fun h t ht => (h t ht).symm, fun h g t ht => (h t ht).trans (g t ht)⟩

/-- the states of the whole: allowed conditions, taken as one where no test on a part tells them apart -/
def States (T : ∀ i, Set (X i → O)) (A : Set (∀ i, X i)) : Type _ := Quotient ((same (OneAtATime T)).comap (Subtype.val : A → ∀ i, X i))

/-- the conditions of part `i` that occur -/
def At (A : Set (∀ i, X i)) (i : ι) : Set (X i) := {a | ∃ x ∈ A, x i = a}

/-- the states of part `i` -/
def StatesAt (T : ∀ i, Set (X i → O)) (A : Set (∀ i, X i)) (i : ι) : Type _ := Quotient ((same (T i)).comap (Subtype.val : At A i → X i))

/-- a state of the whole gives one to each part -/
def parts (T : ∀ i, Set (X i → O)) (A : Set (∀ i, X i)) : States T A → ∀ i, StatesAt T A i :=
  Quotient.lift (fun (x : A) i => Quotient.mk _ (⟨x.1 i, x.1, x.2, rfl⟩ : At A i)) fun _ _ h => funext fun i => Quotient.sound fun t ht => h _ ⟨i, t, ht, rfl⟩

/-- any condition of one part goes with any condition of another: take each part from an allowed whole, a different one for each if you like, and what they make together is allowed -/
def AnyCombination (A : Set (∀ i, X i)) : Prop := ∀ c : ι → ∀ i, X i, (∀ i, c i ∈ A) → (fun i => c i i) ∈ A

/-- **Theorem 4(a).** Where each test looks at one part, the states of the parts settle the state of the whole -/
theorem the_parts_settle_the_whole (T : ∀ i, Set (X i → O)) (A : Set (∀ i, X i)) : Function.Injective (parts T A) := by
  rintro ⟨x⟩ ⟨y⟩ h
  refine Quotient.sound ?_
  rintro _ ⟨i, t, ht, rfl⟩
  exact Quotient.exact (congrFun h i) t ht

/-- **Theorem 4(b).** Where any combination is allowed as well, the states of the whole are exactly the choices of one state for each part -/
theorem the_whole_is_the_parts (T : ∀ i, Set (X i → O)) {A : Set (∀ i, X i)} (any : AnyCombination A) : Function.Bijective (parts T A) := by
  refine ⟨the_parts_settle_the_whole T A, fun q => ?_⟩
  choose a ha using fun i => Quotient.exists_rep (q i)
  choose c hc e using fun i => (a i).2
  refine ⟨Quotient.mk _ ⟨fun i => c i i, any c hc⟩, funext fun i => ?_⟩
  rw [← ha i]
  exact Quotient.sound fun t _ => congrArg t (e i)

/-! ## 2. Budgets split too -/

variable [Fintype ι]

/-- the bill of the whole is the sum of the bills of the parts -/
def bill (b : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∑ i, b i (x i)

/-- **Theorem 4(c).** Where any combination is allowed and bills add, the most the whole can hold is the sum of the most each part can hold -/
theorem budgets_add {A : Set (∀ i, X i)} (any : AnyCombination A) (b : ∀ i, X i → ℝ) {C : ι → ℝ} (most : ∀ i, IsLUB (b i '' At A i) (C i)) : IsLUB (bill b '' A) (∑ i, C i) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => (most i).1 ⟨x i, ⟨x, hx, rfl⟩, rfl⟩
  · intro M hM
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have pos : 0 < δ / (Fintype.card ι + 1) := by positivity
    have near : ∀ i, ∃ x ∈ A, C i - δ / (Fintype.card ι + 1) < b i (x i) := by
      intro i
      obtain ⟨_, ⟨a, ⟨x, hx, rfl⟩, rfl⟩, h⟩ := (lt_isLUB_iff (most i)).1 (sub_lt_self (C i) pos)
      exact ⟨x, hx, h⟩
    choose x hx h using near
    have one : bill b (fun i => x i i) ≤ M := hM ⟨_, any x hx, rfl⟩
    have two : ∑ i, (C i - δ / (Fintype.card ι + 1)) ≤ bill b fun i => x i i := Finset.sum_le_sum fun i _ => (h i).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at two
    have three : (Fintype.card ι : ℝ) * (δ / (Fintype.card ι + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- **Theorem 2(a).** And the least that will do for the whole is the sum of the least that will do for each part. With `A` the ways to carry out two tasks, one for each part, this is that costs add when the protocols factor -/
theorem least_costs_add {A : Set (∀ i, X i)} (any : AnyCombination A) (b : ∀ i, X i → ℝ) {c : ι → ℝ} (least : ∀ i, IsGLB (b i '' At A i) (c i)) : IsGLB (bill b '' A) (∑ i, c i) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => (least i).1 ⟨x i, ⟨x, hx, rfl⟩, rfl⟩
  · intro M hM
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have pos : 0 < δ / (Fintype.card ι + 1) := by positivity
    have near : ∀ i, ∃ x ∈ A, b i (x i) < c i + δ / (Fintype.card ι + 1) := by
      intro i
      obtain ⟨_, ⟨a, ⟨x, hx, rfl⟩, rfl⟩, h⟩ := (isGLB_lt_iff (least i)).1 (lt_add_of_pos_right (c i) pos)
      exact ⟨x, hx, h⟩
    choose x hx h using near
    have one : M ≤ bill b (fun i => x i i) := hM ⟨_, any x hx, rfl⟩
    have two : (bill b fun i => x i i) ≤ ∑ i, (c i + δ / (Fintype.card ι + 1)) := Finset.sum_le_sum fun i _ => (h i).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at two
    have three : (Fintype.card ι : ℝ) * (δ / (Fintype.card ι + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith

omit [Fintype ι] in
/-- **A budget of its own for each part** gives the second condition: any combination is allowed -/
theorem a_budget_each (b : ∀ i, X i → ℝ) (C : ι → ℝ) : AnyCombination {x : ∀ i, X i | ∀ i, b i (x i) ≤ C i} := fun _ h i => h i i

/-! ## 3. What is done to one part leaves the others alone -/

section doing
variable [DecidableEq ι]

/-- do `f` to part `i` -/
def doAt (i : ι) (f : X i → X i) (x : ∀ i, X i) : ∀ i, X i := Function.update x i (f (x i))

omit [Fintype ι] in
/-- **Theorem 4(d).** What is done to one part changes no test on another, and the order of what is done to two parts makes no difference -/
theorem one_part_at_a_time {i j : ι} (ne : i ≠ j) (f : X i → X i) (g : X j → X j) (x : ∀ i, X i) : doAt i f x j = x j ∧ doAt i f (doAt j g x) = doAt j g (doAt i f x) := by
  refine ⟨Function.update_of_ne ne.symm _ _, ?_⟩
  unfold doAt
  rw [Function.update_of_ne ne, Function.update_of_ne ne.symm, Function.update_comm ne]

/-- and it changes the bill of the whole by what it changes at that part -/
theorem the_bill_changes_there (b : ∀ i, X i → ℝ) (i : ι) (f : X i → X i) (x : ∀ i, X i) : bill b (doAt i f x) - bill b x = b i (f (x i)) - b i (x i) := by
  unfold bill
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [doAt, Function.update_self]
  · intro j _ h; rw [doAt, Function.update_of_ne h, sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

end doing

/-! ## 4. None of the three can be left out -/

/-- **One budget for both.** Two parts hold nought or one each, and one unit is all there is. Each can hold one, and they can't both. So the states of the whole aren't the choices of one for each part, and the whole holds one and not two -/
theorem one_budget_for_both : let A : Finset (Bool × Bool) := Finset.univ.filter fun x => x.1.toNat + x.2.toNat ≤ 1
    A.card = 3 ∧ (∃ x ∈ A, x.1 = true) ∧ (∃ x ∈ A, x.2 = true) ∧ (true, true) ∉ A := by decide

/-- **A test on both.** Two conditions of a pair with the same first and the same second can't differ. But let what is given be how often each pair comes. Here two cases agree in how often each first comes and in how often each second comes, and a test on both tells them apart. So the theorem is about definite conditions of the parts, and says nothing of correlated ones -/
theorem a_correlation_is_not_in_the_parts : let p : Bool × Bool → ℕ := fun x => if x.1 = x.2 then 2 else 0
    let q : Bool × Bool → ℕ := fun _ => 1
    (∀ a, p (a, false) + p (a, true) = q (a, false) + q (a, true)) ∧ (∀ b, p (false, b) + p (true, b) = q (false, b) + q (true, b)) ∧ p ≠ q := by
  refine ⟨by decide, by decide, fun h => absurd (congrFun h (false, true)) (by decide)⟩

/-- **A bill for the two together.** Where holding both costs one more than the two apart, any combination may be allowed and the most the whole can cost is still not the sum -/
theorem a_bill_for_the_two_together : let w : Bool × Bool → ℕ := fun x => x.1.toNat + x.2.toNat + if x.1 && x.2 then 1 else 0
    (∀ a, w (a, false) ≤ 1 ∧ w (false, a) ≤ 1) ∧ w (true, true) = 3 := by decide

end Paper1

#print axioms Paper1.told_apart_at_a_part
#print axioms Paper1.the_parts_settle_the_whole
#print axioms Paper1.the_whole_is_the_parts
#print axioms Paper1.budgets_add
#print axioms Paper1.least_costs_add
#print axioms Paper1.a_budget_each
#print axioms Paper1.one_part_at_a_time
#print axioms Paper1.the_bill_changes_there
#print axioms Paper1.one_budget_for_both
#print axioms Paper1.a_correlation_is_not_in_the_parts
#print axioms Paper1.a_bill_for_the_two_together
