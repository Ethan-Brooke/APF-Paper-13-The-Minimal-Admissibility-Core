/-
Paper 1, Theorem 14: a model in which all of it holds.

The model is Paper 50's: `n` strips told against a reference, and the lines that move them or record a side (`MinimalPage`). Its conditions are the pages. This
file shows that it meets the assumptions of Paper 1 and the conditions of its theorems. So these can all be true together. It doesn't show that the world is like this.
-/
import MinimalPage
import ThingsApart
import TimeReversalIsLocal

set_option autoImplicit false

namespace Paper1

open Minimal

variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- one line is crossed -/
def crossed (P Q : Page n) : Prop := ∃ ℓ : Line n m, Q = cross σ ℓ P

/-- each record costs `ε` -/
def flat (n : ℕ) (ε : ℝ) (K : Finset (Output n)) : ℝ := ε * K.card

theorem runs_reach (w : List (Line n m)) : ∀ P : Page n, Reach (crossed σ) P (run σ w P) := by
  induction w with
  | nil => exact fun P => Relation.ReflTransGen.refl
  | cons ℓ w ih => exact fun P => Relation.ReflTransGen.head ⟨ℓ, rfl⟩ (ih _)

/-- **MD holds,** and nothing held costs nothing -/
theorem the_floor (n : ℕ) (C ε : ℝ) : Floor (flat n ε) C ε ∧ flat n ε ∅ = 0 := by
  refine ⟨fun A r hr _ => ?_, by simp [flat]⟩
  unfold flat; rw [Finset.card_insert_of_notMem hr]; push_cast; linarith

/-- **A1 holds,** with the budget `2 n ε`: there are two sides to a strip, and no more to record -/
theorem the_budget {ε : ℝ} (pos : 0 ≤ ε) (K : Finset (Output n)) : flat n ε K ≤ 2 * n * ε := by
  have : K.card ≤ 2 * n := (Finset.card_le_univ K).trans (by simp [Fintype.card_prod, mul_comm])
  have : (K.card : ℝ) ≤ 2 * n := by exact_mod_cast this
  unfold flat; nlinarith

/-- no line removes a record, and a line that makes none can be undone -/
theorem kept_and_reversible : Keeps (crossed σ) (fun P : Page n => P.book) ∧ Reversible (crossed σ) fun P : Page n => P.book := by
  constructor
  · rintro P _ ⟨ℓ, rfl⟩; exact book_cross σ ℓ P
  · rintro P _ ⟨ℓ, rfl⟩ h
    obtain ⟨w, hw⟩ := one_line_taken_back σ ℓ P h
    have := runs_reach σ w (cross σ ℓ P)
    rwa [hw] at this

/-- **Theorem 14(b).** So the theorems on what can't be undone hold in it. A run can be undone exactly when it has recorded nothing new, "later" is an order, and of all the steps of a history, however long, at most `2 n` can't be undone -/
theorem what_cannot_be_undone_here : (∀ P Q : Page n, Reach (crossed σ) P Q → (Reach (crossed σ) Q P ↔ Q.book = P.book)) ∧
    ((∀ P : Page n, ¬ Later (crossed σ) (fun P => P.book) P P) ∧ (∀ P Q R : Page n, Later (crossed σ) (fun P => P.book) P Q → Later (crossed σ) (fun P => P.book) Q R → Later (crossed σ) (fun P => P.book) P R)) ∧
    ∀ c : ℕ → Page n, (∀ i, Reach (crossed σ) (c i) (c (i + 1))) → {i | ¬ Reach (crossed σ) (c (i + 1)) (c i)}.Finite ∧ ({i | ¬ Reach (crossed σ) (c (i + 1)) (c i)}.ncard : ℝ) ≤ 2 * n := by
  obtain ⟨k, v⟩ := kept_and_reversible (n := n) σ
  refine ⟨fun P Q h => undone_exactly_when k v h, ⟨(later_is_an_order k).1, (later_is_an_order k).2.1⟩, fun c go => ?_⟩
  have f := the_floor n (2 * n * 1) 1
  have := the_steps_that_cannot_be_undone k v one_pos f.1 f.2 c go fun i => the_budget zero_le_one _
  simpa using this

/-! ## The strips are parts -/

/-- strip `a` on the page: where it stands, told against the reference, and which of its sides are recorded -/
def strip (P : Page n) (a : Fin n) : Place × (Bool × Bool) := (P.reads a, recs P.book a)

/-- what is recorded of a strip stands so -/
def Fits (s : Place × (Bool × Bool)) : Prop := (s.2.1 = true → side false s.1 = true) ∧ (s.2.2 = true → side true s.1 = true)

/-- what a strip's records cost -/
def stripBill (ε : ℝ) (s : Place × (Bool × Bool)) : ℝ := ε * (s.2.1.toNat + s.2.2.toNat)

/-- **Theorem 14(c).** The strips of a page are parts in the sense of Theorem 4. A page is a true one exactly when each strip fits its own records. Any combination of strips that fit is on some true page. Each question looks at one strip. And the bill of the page is the sum of the bills of the strips -/
theorem the_strips_are_parts {ε : ℝ} : (∀ P : Page n, P.True ↔ ∀ a, Fits (strip P a)) ∧
    (∀ x : Fin n → Place × (Bool × Bool), (∀ a, Fits (x a)) → ∃ P : Page n, P.True ∧ strip P = x) ∧
    AnyCombination {x : Fin n → Place × (Bool × Bool) | ∀ a, Fits (x a)} ∧
    (∀ (P : Page n) (o : Output n), P.shows o = side o.2 (strip P o.1).1) ∧
    ∀ P : Page n, flat n ε P.book = bill (fun _ : Fin n => stripBill ε) (strip P) := by
  have one : ∀ P : Page n, P.True ↔ ∀ a, Fits (strip P a) := by
    intro P
    constructor
    · intro t a
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact t (a, false) (of_decide_eq_true h)
      · exact t (a, true) (of_decide_eq_true h)
    · rintro f ⟨a, b⟩ h
      cases b
      · exact (f a).1 (decide_eq_true h)
      · exact (f a).2 (decide_eq_true h)
  refine ⟨one, fun x hx => ?_, fun c h a => h a a, fun _ _ => rfl, fun P => ?_⟩
  · let K : Finset (Output n) := Finset.univ.filter fun o => (if o.2 then (x o.1).2.2 else (x o.1).2.1) = true
    have e : strip (⟨Fin.cons (false, false) fun a => (x a).1, K⟩ : Page n) = x := by
      funext a
      refine Prod.ext ?_ ?_
      · exact congrFun (blank_reads fun a => (x a).1) a
      · refine Prod.ext ?_ ?_ <;> simp [strip, recs, K]
    exact ⟨_, (one _).2 fun a => by rw [e]; exact hx a, e⟩
  · unfold flat bill stripBill strip
    rw [← Finset.mul_sum]
    congr 1
    have : P.book.card = ∑ a : Fin n, ((decide ((a, false) ∈ P.book)).toNat + (decide ((a, true) ∈ P.book)).toNat) := by
      have t : ∀ o : Output n, (decide (o ∈ P.book)).toNat = if o ∈ P.book then 1 else 0 := fun o => by by_cases h : o ∈ P.book <;> simp [h]
      have c : P.book.card = ∑ o : Output n, if o ∈ P.book then 1 else 0 := by rw [← Finset.card_filter]; simp
      rw [c, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_bool, t, t, add_comm]
    exact_mod_cast this

end Paper1

#print axioms Paper1.the_floor
#print axioms Paper1.the_budget
#print axioms Paper1.kept_and_reversible
#print axioms Paper1.what_cannot_be_undone_here
#print axioms Paper1.the_strips_are_parts
