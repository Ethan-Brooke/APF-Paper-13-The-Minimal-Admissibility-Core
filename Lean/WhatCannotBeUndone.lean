/-
Paper 1, Theorems 1, 3 and 5: what a budget allows, and what can't be undone.

The reading. `S` is the set of conditions a thing can be in. `step x y` says that one operation at hand can take condition `x` to
condition `y`. `rec x` is the finite set of records held in condition `x`. `price A` is what it costs to hold the records in `A`.

What is assumed is written in each theorem. Two assumptions are the paper's own:
  A1, the budget `C` is finite (it is a real number here), and what is held costs no more than `C`;
  MD, each new record adds at least `ε > 0` to the price.
Two more are conditions of Theorem 5, and not of the paper:
  `Keeps`, no operation at hand removes a record;
  `Reversible`, an operation that makes no new record can be undone by operations at hand.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Paper1

/-! ## 1. What a budget allows -/

section budget
variable {R : Type*} [DecidableEq R]

/-- **MD.** A record that isn't held yet adds at least `ε` to the price, whenever the records can be held together at all -/
def Floor (price : Finset R → ℝ) (C ε : ℝ) : Prop := ∀ (A : Finset R) (r : R), r ∉ A → price (insert r A) ≤ C → price A + ε ≤ price (insert r A)

/-- the records in `B` and not in `A` are paid for, one floor each -/
theorem each_new_record_is_paid {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 ≤ ε) (md : Floor price C ε) (A : Finset R) :
    ∀ D : Finset R, Disjoint A D → price (A ∪ D) ≤ C → price A + ε * D.card ≤ price (A ∪ D) := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _ _; simp
  | insert r D hr ih =>
    intro d le
    have hrA : r ∉ A := fun h => Finset.disjoint_left.1 d h (Finset.mem_insert_self r D)
    have e : A ∪ insert r D = insert r (A ∪ D) := by rw [Finset.union_insert]
    rw [e] at le ⊢
    have one := md (A ∪ D) r (by simp [hrA, hr]) le
    have rest := ih (Finset.disjoint_of_subset_right (Finset.subset_insert r D) d) (by linarith)
    rw [Finset.card_insert_of_notMem hr]; push_cast; linarith

/-- **Theorem 1.** `n` records cost at least `n ε`, so no more than `C / ε` of them are held at once -/
theorem theorem1 {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : Floor price C ε) (none : price ∅ = 0) (B : Finset R) (a1 : price B ≤ C) :
    ε * B.card ≤ price B ∧ (B.card : ℝ) ≤ C / ε := by
  have h := each_new_record_is_paid pos.le md ∅ B (Finset.disjoint_empty_left B) (by rwa [Finset.empty_union])
  rw [Finset.empty_union, none, zero_add] at h
  exact ⟨h, (le_div_iff₀ pos).2 (by linarith [mul_comm ε (B.card : ℝ)])⟩

/-- **More than one budget.** Where the records held are shared out over places that have a budget `C` each, `m` places hold no more than `m` times what one can -/
theorem more_than_one_is_needed {ι : Type*} [Fintype ι] {price : ι → Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : ∀ i, Floor (price i) C ε) (none : ∀ i, price i ∅ = 0)
    (B : ι → Finset R) (a1 : ∀ i, price i (B i) ≤ C) : ((∑ i, (B i).card : ℕ) : ℝ) ≤ Fintype.card ι * (C / ε) := by
  push_cast
  refine (Finset.sum_le_sum fun i _ => (theorem1 pos (md i) (none i) (B i) (a1 i)).2).trans ?_
  simp

/-- **Theorem 3.** A price that goes by the number of records alone, and adds, is the number times the price of one -/
theorem theorem3 (f : ℕ → ℝ) (adds : ∀ a b, f (a + b) = f a + f b) (k : ℕ) : f k = k * f 1 := by
  induction k with
  | zero => have := adds 0 0; simp at this; simp [this]
  | succ k ih => rw [adds, ih]; push_cast; ring

end budget

/-! ## 2. What can't be undone -/

section undone
variable {S R : Type*}

/-- `y` can be reached from `x` by operations at hand, any number of them, one after another -/
def Reach (step : S → S → Prop) : S → S → Prop := Relation.ReflTransGen step

/-- no operation at hand removes a record -/
def Keeps (step : S → S → Prop) (rec : S → Finset R) : Prop := ∀ x y, step x y → rec x ⊆ rec y

/-- an operation that makes no new record can be undone -/
def Reversible (step : S → S → Prop) (rec : S → Finset R) : Prop := ∀ x y, step x y → rec y = rec x → Reach step y x

/-- `y` is later than `x`: it can be reached from `x`, and it holds something new -/
def Later (step : S → S → Prop) (rec : S → Finset R) (x y : S) : Prop := Reach step x y ∧ rec y ≠ rec x

variable {step : S → S → Prop} {rec : S → Finset R}

theorem records_stay (k : Keeps step rec) {x y : S} (h : Reach step x y) : rec x ⊆ rec y := by
  induction h with
  | refl => exact subset_rfl
  | tail _ s ih => exact ih.trans (k _ _ s)

/-- **Theorem 5(a).** What made a new record can't be undone -/
theorem a_new_record_is_not_undone (k : Keeps step rec) {x y : S} (h : Reach step x y) (new : rec y ≠ rec x) : ¬ Reach step y x :=
  fun b => new (Finset.Subset.antisymm (records_stay k b) (records_stay k h))

/-- **Theorem 5(b).** Where every operation that makes no record can be undone, a run of operations can be undone exactly when it has made none -/
theorem undone_exactly_when (k : Keeps step rec) (v : Reversible step rec) {x y : S} (h : Reach step x y) : Reach step y x ↔ rec y = rec x := by
  refine ⟨fun b => Finset.Subset.antisymm (records_stay k b) (records_stay k h), ?_⟩
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail y z h s ih =>
    intro e
    have e1 : rec y = rec x := Finset.Subset.antisymm (e ▸ k _ _ s) (records_stay k h)
    exact (v _ _ s (e.trans e1.symm)).trans (ih e1)

/-- **Theorem 5(c).** "Later" is an order: nothing is later than itself, what is later than the later is later, and no two are each later than the other -/
theorem later_is_an_order (k : Keeps step rec) : (∀ x, ¬ Later step rec x x) ∧ (∀ x y z, Later step rec x y → Later step rec y z → Later step rec x z) ∧
    ∀ x y, Later step rec x y → ¬ Later step rec y x := by
  refine ⟨fun x h => h.2 rfl, fun x y z h g => ⟨h.1.trans g.1, fun e => ?_⟩, fun x y h g => a_new_record_is_not_undone k h.1 h.2 g.1⟩
  exact h.2 (Finset.Subset.antisymm (e ▸ records_stay k g.1) (records_stay k h.1))

/-- **Theorem 5(d).** What is reached is later, or can be undone, and never both -/
theorem later_or_undone (k : Keeps step rec) (v : Reversible step rec) {x y : S} (h : Reach step x y) : (Later step rec x y ∨ Reach step y x) ∧ ¬ (Later step rec x y ∧ Reach step y x) := by
  refine ⟨?_, fun ⟨l, b⟩ => a_new_record_is_not_undone k h l.2 b⟩
  by_cases e : rec y = rec x
  · exact Or.inr ((undone_exactly_when k v h).2 e)
  · exact Or.inl ⟨h, e⟩

/-! ## 3. A finite budget allows only so many steps that can't be undone -/

variable [DecidableEq R]

/-- along a history, each step that makes a new record pays a floor that is never given back -/
theorem paid_along_the_way (k : Keeps step rec) {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 ≤ ε) (md : Floor price C ε) (c : ℕ → S) (go : ∀ i, Reach step (c i) (c (i + 1)))
    (a1 : ∀ i, price (rec (c i)) ≤ C) (N : ℕ) : price (rec (c 0)) + ε * ((Finset.range N).filter fun i => rec (c (i + 1)) ≠ rec (c i)).card ≤ price (rec (c N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have sub := records_stay k (go N)
    have e : rec (c N) ∪ (rec (c (N + 1)) \ rec (c N)) = rec (c (N + 1)) := Finset.union_sdiff_of_subset sub
    have p := each_new_record_is_paid pos md (rec (c N)) (rec (c (N + 1)) \ rec (c N)) Finset.disjoint_sdiff (by rw [e]; exact a1 _)
    rw [e] at p
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      have one : 1 ≤ (rec (c (N + 1)) \ rec (c N)).card := Finset.one_le_card.2 (Finset.sdiff_nonempty.2 fun q => h (Finset.Subset.antisymm q sub))
      have : (1 : ℝ) ≤ ((rec (c (N + 1)) \ rec (c N)).card : ℝ) := by exact_mod_cast one
      have := mul_le_mul_of_nonneg_left this pos
      push_cast; linarith
    · have := mul_nonneg pos (Nat.cast_nonneg (α := ℝ) (rec (c (N + 1)) \ rec (c N)).card)
      linarith

/-- **Theorem 7.** Of all the steps of a history, however long, at most `C / ε` can't be undone -/
theorem the_steps_that_cannot_be_undone (k : Keeps step rec) (v : Reversible step rec) {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : Floor price C ε) (none : price ∅ = 0)
    (c : ℕ → S) (go : ∀ i, Reach step (c i) (c (i + 1))) (a1 : ∀ i, price (rec (c i)) ≤ C) :
    {i | ¬ Reach step (c (i + 1)) (c i)}.Finite ∧ ({i | ¬ Reach step (c (i + 1)) (c i)}.ncard : ℝ) ≤ C / ε := by
  have same : {i | ¬ Reach step (c (i + 1)) (c i)} = {i | rec (c (i + 1)) ≠ rec (c i)} := by
    ext i; exact not_congr (undone_exactly_when k v (go i))
  have few : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ {i | rec (c (i + 1)) ≠ rec (c i)} → (F.card : ℝ) ≤ C / ε := by
    intro F hF
    have p := paid_along_the_way k pos.le md c go a1 (F.sup id + 1)
    have z := (theorem1 pos md none _ (a1 0)).1
    have z' := mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) (rec (c 0)).card)
    have sub : F ⊆ (Finset.range (F.sup id + 1)).filter fun i => rec (c (i + 1)) ≠ rec (c i) := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)), hF hi⟩
    refine ((Nat.cast_le (α := ℝ)).2 (Finset.card_le_card sub)).trans ((le_div_iff₀ pos).2 ?_)
    have := a1 (F.sup id + 1)
    rw [mul_comm]; linarith
  rw [same]
  have fin : {i | rec (c (i + 1)) ≠ rec (c i)}.Finite := by
    by_contra inf
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
    obtain ⟨F, hF, card⟩ := Set.Infinite.exists_subset_card_eq inf n
    have := few F hF; rw [card] at this; linarith
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact few _ (by simp)

/-- **After the last of them everything can be undone.** From some step on, each step of the history can be taken back -/
theorem after_the_last (k : Keeps step rec) (v : Reversible step rec) {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : Floor price C ε) (none : price ∅ = 0)
    (c : ℕ → S) (go : ∀ i, Reach step (c i) (c (i + 1))) (a1 : ∀ i, price (rec (c i)) ≤ C) : ∃ N, ∀ i, N ≤ i → Reach step (c (i + 1)) (c i) := by
  have fin := (the_steps_that_cannot_be_undone k v pos md none c go a1).1
  refine ⟨fin.toFinset.sup id + 1, fun i hi => by_contra fun h => ?_⟩
  have := Finset.le_sup (f := id) (fin.mem_toFinset.2 h)
  simp only [id] at this; omega

end undone

/-! ## 4. What can't be undone from where one stands -/

section access

/-- two conditions are told apart by the tests in `T` when one of them gives different answers -/
def ToldApart {X O : Type*} (T : Set (X → O)) (x y : X) : Prop := ∃ t ∈ T, t x ≠ t y

/-- **Theorem 12(b).** Let a test that comes after an operation at hand be a test at hand. If two conditions were told apart, and after `g` they no longer are, then no operation at hand brings both back -/
theorem not_told_apart_not_brought_back {X O : Type*} {T : Set (X → O)} {F : Set (X → X)} (after : ∀ f ∈ F, ∀ t ∈ T, t ∘ f ∈ T) (g : X → X) {x y : X}
    (before : ToldApart T x y) (now : ¬ ToldApart T (g x) (g y)) : ∀ f ∈ F, ¬ (¬ ToldApart T (f (g x)) x ∧ ¬ ToldApart T (f (g y)) y) := by
  rintro f hf ⟨hx, hy⟩
  obtain ⟨t, ht, ne⟩ := before
  have a : t (f (g x)) = t x := by_contra fun h => hx ⟨t, ht, h⟩
  have b : t (f (g y)) = t y := by_contra fun h => hy ⟨t, ht, h⟩
  have c : t (f (g x)) = t (f (g y)) := by_contra fun h => now ⟨t ∘ f, after f hf t ht, h⟩
  exact ne (a.symm.trans (c.trans b))

/-- an operation that acts on part `i` alone -/
def ActsOn {ι : Type*} {X : ι → Type*} (i : ι) (f : (∀ j, X j) → ∀ j, X j) : Prop := ∀ x j, j ≠ i → f x j = x j

/-- **Theorem 12(a).** What has changed at another part isn't brought back by any number of operations on this one -/
theorem not_from_here {ι : Type*} {X : ι → Type*} {i j : ι} (ne : j ≠ i) (g : (∀ j, X j) → ∀ j, X j) (x : ∀ j, X j) (changed : g x j ≠ x j) :
    ¬ Reach (fun a b => ∃ f, ActsOn i f ∧ b = f a) (g x) x := by
  intro h
  have stays : ∀ {a b : ∀ j, X j}, Reach (fun a b => ∃ f, ActsOn i f ∧ b = f a) a b → b j = a j := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ s ih => obtain ⟨f, hf, rfl⟩ := s; rw [hf _ j ne, ih]
  exact changed (stays h).symm

/-! ## 5. A correlation is not enough

Paper 3 says that once an interaction has made a correlation between `S` and `E`, no operation on `S` alone brings back the condition from before. The three examples show what that leaves out. A pair is `(s, e)`. -/

/-- a set of pairs has no correlation when any first that occurs goes with any second that occurs -/
def Free (A : Finset (Bool × Bool)) : Prop := ∀ a ∈ A, ∀ b ∈ A, (a.1, b.2) ∈ A
instance (A : Finset (Bool × Bool)) : Decidable (Free A) := by unfold Free; infer_instance

/-- `S` writes its bit to `E` -/
def written (p : Bool × Bool) : Bool × Bool := (p.1, xor p.2 p.1)
/-- `S` takes a copy of the bit of `E` -/
def taken (p : Bool × Bool) : Bool × Bool := (xor p.1 p.2, p.2)

/-- **The first example.** `S` writes its bit to `E`. A correlation is made, and the condition of `S` is what it was. Nothing has to be brought back at `S` -/
theorem a_copy_changes_nothing_here : let A : Finset (Bool × Bool) := {(false, false), (true, false)}
    Free A ∧ ¬ Free (A.image written) ∧ ∀ p ∈ A, (written p).1 = p.1 := by decide

/-- **The second example.** `S` stands at `false` and takes a copy of the bit of `E`. A correlation is made, and setting `S` back to `false` brings back the whole pair, whatever the bit of `E` was -/
theorem a_correlation_undone_from_one_side : let A : Finset (Bool × Bool) := {(false, false), (false, true)}
    Free A ∧ ¬ Free (A.image taken) ∧ ∀ p ∈ A, (false, (taken p).2) = p := by decide

/-- **The third example.** What does the work is that something has changed at `E`. After `S` has written its bit `true`, nothing done to `S` alone brings back the pair. An operation on both does -/
theorem what_does_the_work : (∀ f : Bool → Bool, (f (written (true, false)).1, (written (true, false)).2) ≠ (true, false)) ∧ ∀ p, written (written p) = p := by decide

end access

end Paper1

#print axioms Paper1.theorem1
#print axioms Paper1.theorem3
#print axioms Paper1.more_than_one_is_needed
#print axioms Paper1.a_new_record_is_not_undone
#print axioms Paper1.undone_exactly_when
#print axioms Paper1.later_is_an_order
#print axioms Paper1.later_or_undone
#print axioms Paper1.the_steps_that_cannot_be_undone
#print axioms Paper1.after_the_last
#print axioms Paper1.not_told_apart_not_brought_back
#print axioms Paper1.not_from_here
#print axioms Paper1.a_copy_changes_nothing_here
#print axioms Paper1.a_correlation_undone_from_one_side
#print axioms Paper1.what_does_the_work
