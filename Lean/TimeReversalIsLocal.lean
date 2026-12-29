/-
Paper 1, Theorems 8 to 11: time reversal is local, and what a disturbance does to it.

The author's words, which these theorems follow:
  28 November 2026, "Time reversal is undoing whatever information just landed";
  14 December 2026, "the reflection of space is there but local - it breaks down due to other continuation profiles interfering with it, this is why
  time can't be reversed at scale" (his spelling put right);
  26 December 2026, "the local time symmetry that is destroyed because of feedback and perturbation".

What was on file before. Rows 1610 to 1613 of the ledger (14 December) prove for one walk on one grid that a run goes back exactly where the links in its
reach are undisturbed, and that one quarter turn on one link nearby spoils it. The theorems here need no grid and no walk.

The reading. A condition `x` gives each part `v` its own condition `x v`. A run is held to the parts in `s` when it changes no other part, and what it does
there goes by those parts alone. A disturbance `p` is any change whatever that comes between the run and its undoing.
-/
import WhatCannotBeUndone
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace Paper1

/-! ## 1. A run goes back exactly where nothing it used has been disturbed -/

section here
variable {V : Type*} {X : V → Type*}

/-- `x` and `y` are alike at every part in `s` -/
def Alike (s : Set V) (x y : ∀ v, X v) : Prop := ∀ v ∈ s, x v = y v

/-- `f` is held to the parts in `s`: it changes no other part, and what it does there goes by those parts alone -/
structure HeldTo (s : Set V) (f : (∀ v, X v) → ∀ v, X v) : Prop where
  changes : ∀ x, ∀ v ∉ s, f x v = x v
  reads : ∀ x y, Alike s x y → Alike s (f x) (f y)

/-- a run of two is held to the parts of both. So the longer a run, the more parts it may use -/
theorem HeldTo.both {s t : Set V} {f g : (∀ v, X v) → ∀ v, X v} (hf : HeldTo s f) (hg : HeldTo t g) : HeldTo (s ∪ t) (g ∘ f) := by
  refine ⟨fun x v hv => ?_, fun x y a => ?_⟩
  · rw [Function.comp_apply, hg.changes _ v fun h => hv (Or.inr h), hf.changes _ v fun h => hv (Or.inl h)]
  · have b : Alike (s ∪ t) (f x) (f y) := by
      intro v hv
      by_cases h : v ∈ s
      · exact hf.reads x y (fun w hw => a w (Or.inl hw)) v h
      · rw [hf.changes _ v h, hf.changes _ v h]; exact a v hv
    intro v hv
    by_cases h : v ∈ t
    · exact hg.reads _ _ (fun w hw => b w (Or.inr hw)) v h
    · rw [Function.comp_apply, Function.comp_apply, hg.changes _ v h, hg.changes _ v h]; exact b v hv

variable {s : Set V} {f g : (∀ v, X v) → ∀ v, X v}

/-- **Theorem 8. Time reversal is local.** Let `g` undo `f`, both held to the parts in `s`, and let anything whatever happen in between. Then those parts are brought back exactly when none of them has been disturbed -/
theorem time_reversal_is_local (hf : HeldTo s f) (hg : HeldTo s g) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) (p : (∀ v, X v) → ∀ v, X v) (x : ∀ v, X v) :
    Alike s (g (p (f x))) x ↔ Alike s (p (f x)) (f x) := by
  constructor
  · intro a
    have := hf.reads _ _ a
    rwa [fg] at this
  · intro a
    have := hg.reads _ _ a
    rwa [gf] at this

/-- and what has happened elsewhere is left as it is: the undoing brings back its own parts and no others -/
theorem the_rest_is_left (hg : HeldTo s g) (p : (∀ v, X v) → ∀ v, X v) (x : ∀ v, X v) : ∀ v ∉ s, g (p (f x)) v = p (f x) v := hg.changes _

/-- **At scale.** A run that has used every part is undone only if nothing at all has been disturbed -/
theorem at_scale (hf : HeldTo Set.univ f) (hg : HeldTo Set.univ g) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) (p : (∀ v, X v) → ∀ v, X v) (x : ∀ v, X v) :
    g (p (f x)) = x ↔ p (f x) = f x := by
  have h := time_reversal_is_local hf hg gf fg p x
  exact ⟨fun e => funext fun v => h.1 (fun w _ => congrFun e w) v (Set.mem_univ v), fun e => funext fun v => h.2 (fun w _ => congrFun e w) v (Set.mem_univ v)⟩

end here

/-! ## 2. How far a run reaches -/

section reach
variable {V : Type*} {X : Type*}

/-- `near v` are the parts that `v` is next to, `v` among them. `ball near n v` are those reached in `n` steps -/
def ball (near : V → Set V) : ℕ → V → Set V
  | 0, v => {v}
  | n + 1, v => {w | ∃ z ∈ near v, w ∈ ball near n z}

/-- in one round each part goes by the parts it is next to -/
def ByNeighbours (near : V → Set V) (f : (V → X) → V → X) : Prop := ∀ x y v, (∀ w ∈ near v, x w = y w) → f x v = f y v

theorem after_rounds {near : V → Set V} {f : (V → X) → V → X} (h : ByNeighbours near f) (n : ℕ) : ∀ x y v, (∀ w ∈ ball near n v, x w = y w) → f^[n] x v = f^[n] y v := by
  induction n with
  | zero => exact fun x y v a => a v rfl
  | succ n ih =>
    intro x y v a
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ v fun z hz => ih x y z fun w hw => a w ⟨z, hz, hw⟩

/-- **Theorem 9.** `n` rounds are run, something happens, and `n` rounds are undone. A part is brought back if nothing that can be reached from it in `n` steps has been disturbed. The longer the run, the more has to be left alone -/
theorem brought_back_after_rounds {near : V → Set V} {f g : (V → X) → V → X} (hg : ByNeighbours near g) (gf : ∀ x, g (f x) = x) (n : ℕ) (p : (V → X) → V → X) (x : V → X) (v : V)
    (left : ∀ w ∈ ball near n v, p (f^[n] x) w = f^[n] x w) : g^[n] (p (f^[n] x)) v = x v := by
  rw [after_rounds hg n _ _ v left]
  exact congrFun ((Function.LeftInverse.iterate gf n) x) v

end reach

/-! ## 3. Feedback: a disturbance can be put right, and it takes a record -/

section feedback
variable {S E : Type*}

/-- **Theorem 10. To put right what may have happened takes a record of what did.** The thing is at `z`. One of the disturbances in `d` happens, and one operation on the thing and a keeper brings the thing back to `z`, whichever it was. If that operation can itself be undone, the keeper tells apart any two disturbances that did different things -/
theorem to_put_right_takes_a_record {P : Type*} (d : P → S → S) (H : S × E → S × E) (undoable : Function.Injective H) (z : S) (e : E) (right : ∀ p, (H (d p z, e)).1 = z) :
    ∀ p q, d p z ≠ d q z → (H (d p z, e)).2 ≠ (H (d q z, e)).2 := fun p q ne same =>
  ne (congrArg Prod.fst (undoable (Prod.ext ((right p).trans (right q).symm) same)))

/-- without a keeper it can't be done: an operation on the thing alone that can be undone doesn't put right two disturbances that did different things -/
theorem not_without_a_record {P : Type*} (d : P → S → S) (h : S → S) (undoable : Function.Injective h) (z : S) (right : ∀ p, h (d p z) = z) : ∀ p q, d p z = d q z := fun p q =>
  undoable ((right p).trans (right q).symm)

/-- each time the thing is disturbed or it isn't, and then it is put right. `kept H d z e b` is what the keeper holds after the times in `b`, the last first -/
def kept (H : S × E → S × E) (d : S → S) (z : S) (e : E) : List Bool → E
  | [] => e
  | b :: l => (H (if b then d z else z, kept H d z e l)).2

/-- the thing is put right every time, for `N` times, whatever the story -/
def PutsRight (H : S × E → S × E) (d : S → S) (z : S) (e : E) (N : ℕ) : Prop := ∀ l : List Bool, l.length < N → ∀ b : Bool, (H (if b then d z else z, kept H d z e l)).1 = z

/-- **Theorem 11(a).** Put right again and again, the keeper holds the whole story: two different stories of the same length leave it in different conditions -/
theorem the_keeper_holds_the_story {H : S × E → S × E} (undoable : Function.Injective H) {d : S → S} {z : S} {e : E} (moves : d z ≠ z) {N : ℕ} (right : PutsRight H d z e N) :
    ∀ l l' : List Bool, l.length ≤ N → l.length = l'.length → kept H d z e l = kept H d z e l' → l = l' := by
  intro l
  induction l with
  | nil => intro l' _ h _; exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons b l ih =>
    intro l' le h k
    cases l' with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons b' l' =>
      have h' : l.length = l'.length := Nat.succ.inj h
      have lt : l.length < N := le
      have two := undoable (Prod.ext ((right l lt b).trans (right l' (h' ▸ lt) b').symm) k : H (if b then d z else z, kept H d z e l) = H (if b' then d z else z, kept H d z e l'))
      have e1 : (if b then d z else z) = if b' then d z else z := congrArg Prod.fst two
      have e2 := ih l' lt.le h' (congrArg Prod.snd two)
      have e3 : b = b' := by
        cases b with
        | false => cases b' with
          | false => rfl
          | true => exact absurd e1.symm moves
        | true => cases b' with
          | false => exact absurd e1 moves
          | true => rfl
      rw [e2, e3]

/-- **Theorem 11(b). A finite budget puts right only so many.** The keeper is made of `n` records with two ways each, and a record costs at least `ε` out of `C`. If it puts right `N` disturbances one after another, whatever their story, then `N` is at most `C / ε` -/
theorem a_finite_budget_puts_right_only_so_many {n : ℕ} {H : S × (Fin n → Bool) → S × (Fin n → Bool)} (undoable : Function.Injective H) {d : S → S} {z : S} (moves : d z ≠ z)
    {e : Fin n → Bool} {N : ℕ} (right : PutsRight H d z e N) {C ε : ℝ} (pos : 0 < ε) (a1 : ε * n ≤ C) : N ≤ n ∧ (N : ℝ) ≤ C / ε := by
  have inj : Function.Injective fun b : Fin N → Bool => kept H d z e (List.ofFn b) := fun b b' h =>
    List.ofFn_injective (the_keeper_holds_the_story undoable moves right _ _ (by simp) (by simp) h)
  have c := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c
  have le : N ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).1 c
  have : ε * (N : ℝ) ≤ ε * n := mul_le_mul_of_nonneg_left (Nat.cast_le.2 le) pos.le
  exact ⟨le, (le_div_iff₀ pos).2 (by linarith)⟩

/-- the keeper takes the bit of the thing as its newest record, and gives the thing its oldest -/
def pass {m : ℕ} (a : Bool × (Fin (m + 1) → Bool)) : Bool × (Fin (m + 1) → Bool) := (a.2 (Fin.last m), Fin.cons a.1 fun i => a.2 i.castSucc)

/-- **And that many it does put right.** A keeper of `n` blank records puts right `n` disturbances of one bit -/
theorem and_that_many_it_does (m : ℕ) : Function.Injective (pass (m := m)) ∧ PutsRight (pass (m := m)) not false (fun _ => false) (m + 1) := by
  constructor
  · rintro ⟨s, k⟩ ⟨s', k'⟩ h
    have h1 : k (Fin.last m) = k' (Fin.last m) := congrArg Prod.fst h
    have h2 : (Fin.cons s fun i : Fin m => k i.castSucc : Fin (m + 1) → Bool) = Fin.cons s' fun i : Fin m => k' i.castSucc := congrArg Prod.snd h
    refine Prod.ext (congrFun h2 0) (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact h1
    | cast i => exact congrFun h2 i.succ
  · have blank : ∀ (l : List Bool) (i : Fin (m + 1)), l.length ≤ i.val → kept pass not false (fun _ => false) l i = false := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons b l ih =>
        intro i hi
        induction i using Fin.cases with
        | zero => exact absurd hi (Nat.not_succ_le_zero _)
        | succ i => exact ih i.castSucc (Nat.le_of_succ_le_succ hi)
    exact fun l hl b => blank l (Fin.last m) (Nat.le_of_lt_succ hl)

/-- **And the entries last.** After any story of at most `n` entries, the record at place `i` of this keeper is the entry made `i` times before the last. So each entry can be read at every later time, whatever happens on the later occasions. It moves by one place on each -/
theorem the_story_can_be_read (m : ℕ) : ∀ (l : List Bool) (i : Fin (m + 1)), kept (pass (m := m)) not false (fun _ => false) l i = l.getD i.val false := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih =>
    intro i
    induction i using Fin.cases with
    | zero => cases b <;> rfl
    | succ i => exact ih i.castSucc

end feedback

/-! ## 4. The least example of feedback

Two marks, each a cross round the other. That is a memory. Redrawn together, the two undo their own steps for ever. Redrawn one at a time, they settle, and the way back is lost. -/

/-- both are redrawn together, each from the other -/
def together (m : Bool × Bool) : Bool × Bool := (!m.2, !m.1)
/-- the first is redrawn alone -/
def first (m : Bool × Bool) : Bool × Bool := (!m.2, m.2)
/-- the second is redrawn alone -/
def second (m : Bool × Bool) : Bool × Bool := (m.1, !m.1)

/-- **The latch.** In step, each beat undoes the one before, and from the blank it never settles. One mark out of step, it settles at once and stays, on the side of the mark that was out of step. Two conditions have then become one, so no operation at all brings both back -/
theorem in_step_it_goes_back_and_out_of_step_it_does_not : (∀ m, together (together m) = m) ∧ together (false, false) = (true, true) ∧ together (true, true) = (false, false) ∧
    first (false, false) = (true, false) ∧ second (false, false) = (false, true) ∧ (∀ m, first m = (true, false) ∨ first m = (false, true)) ∧
    (∀ m ∈ [(true, false), (false, true)], first m = m ∧ second m = m ∧ together m = m) ∧
    first (false, false) = first (true, false) ∧ ¬ ∃ h : Bool × Bool → Bool × Bool, ∀ m, h (first m) = m := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, by decide, by decide, rfl, fun ⟨h, a⟩ => ?_⟩
  exact absurd ((a (false, false)).symm.trans (a (true, false))) (by decide)

end Paper1

#print axioms Paper1.HeldTo.both
#print axioms Paper1.time_reversal_is_local
#print axioms Paper1.the_rest_is_left
#print axioms Paper1.at_scale
#print axioms Paper1.brought_back_after_rounds
#print axioms Paper1.to_put_right_takes_a_record
#print axioms Paper1.not_without_a_record
#print axioms Paper1.the_keeper_holds_the_story
#print axioms Paper1.a_finite_budget_puts_right_only_so_many
#print axioms Paper1.and_that_many_it_does
#print axioms Paper1.the_story_can_be_read
#print axioms Paper1.in_step_it_goes_back_and_out_of_step_it_does_not
