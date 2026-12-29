/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import SimpleDirect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
**The minimal model whole, in bits.** Rings of two bits, side by side. The first is the one that the others are read against. Some movers, which may exchange any of them, the first too. And a book.
The strip, the chain of records, the arrow and the form of quantum theory are said of one page. So are K1 to K5 and the closing theorem, in `MinimalStages.lean`.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn step steps)

/-! ## 1. A ring, and the strip -/

/-- **a ring stands at one of four places** -/
abbrev Place : Type := Bool × Bool

/-- a strip with two stations and two edges, and one step along it. From the second station the step passes the seam. There the edges change over when the strip has a twist, and not when it has none -/
def walk (twist : Bool) (x : Bool × Bool) : Bool × Bool := (!x.1, xor x.2 (twist && x.1))

/-- a place of the ring as a place on the strip: the station, and the edge -/
def onTheStrip : Place ≃ Bool × Bool where
  toFun p := (xor p.1 p.2, p.2)
  invFun x := (xor x.1 x.2, x.2)
  left_inv := by decide
  right_inv := by decide

/-- **the turn of a ring is a step along the twisted strip** -/
theorem a_ring_is_the_strip : ∀ p : Place, onTheStrip (turn p) = walk true (onTheStrip p) := by decide

/-- **the turn is the only one there is, but for which way round.** Take any rule for moving a ring from place to place. Say that it runs through all four places, and that it changes one output at a step. Then it is the turn, or the turn the other way -/
theorem the_turn_is_the_only_one : ∀ f : Place → Place, (∀ p q, ∃ k : Fin 4, f^[k] p = q) → (∀ p, (f p).1 = p.1 ↔ (f p).2 ≠ p.2) → (∀ p, f p = turn p) ∨ ∀ p, f p = turn (turn (turn p)) := by
  decide +kernel

/-- and both are such a rule. Each condition is needed: the half turn changes both outputs, and to change the first alone never comes to all four -/
theorem and_both_conditions_are_needed : ((∀ p q, ∃ k : Fin 4, turn^[k] p = q) ∧ ∀ p : Place, (turn p).1 = p.1 ↔ (turn p).2 ≠ p.2) ∧
    (¬ ∀ p : Place, (turn (turn p)).1 = p.1 ↔ (turn (turn p)).2 ≠ p.2) ∧ (∀ p : Place, (!p.1, p.2).1 = p.1 ↔ (!p.1, p.2).2 ≠ p.2) ∧
    ¬ ∀ p q : Place, ∃ k : Fin 4, (fun x : Place => (!x.1, x.2))^[k] p = q := by decide

/-- once round the strip is the other edge at the same station, and twice round is home. Round a strip with no twist, once is home -/
theorem once_round_and_twice : (∀ x, (walk true)^[2] x = (x.1, !x.2)) ∧ (∀ x, (walk true)^[4] x = x) ∧ ∀ x, (walk false)^[2] x = x := by decide

/-- **it is no plain band,** however its places are named -/
theorem it_is_no_plain_band (e : Place ≃ Bool × Bool) : ¬ ∀ p, e (turn p) = walk false (e p) := fun h => by
  have two : ∀ p, e (turn (turn p)) = e p := fun p => by rw [h, h]; exact once_round_and_twice.2.2 (e p)
  exact absurd (e.injective (two (true, true))) (by decide)

/-- the side a place shows at an output -/
def side (b : Bool) (p : Place) : Bool := if b then p.2 else p.1

/-- a turn that leaves every recorded output as it reads. `a`: the first output is recorded. `b`: the second -/
def leaves (a b : Bool) (p : Place) : Prop := (a = true → side false (turn p) = side false p) ∧ (b = true → side true (turn p) = side true p)
instance (a b : Bool) (p : Place) : Decidable (leaves a b p) := by unfold leaves; infer_instance

theorem yes_or_no : ∀ (a b : Bool) (f : Place → Bool), (∀ p, leaves a b p → f (turn p) = f p) → ∀ p q : Place, (a = true → side false p = side false q) → (b = true → side true p = side true q) → f p = f q := by
  decide +kernel

/-- **what has an answer.** Take anything that might be said of a ring's place. No turn that leaves the records alone alters it, exactly when the recorded sides settle it -/
theorem what_has_an_answer {β : Type*} (a b : Bool) (f : Place → β) :
    (∀ p, leaves a b p → f (turn p) = f p) ↔ ∀ p q : Place, (a = true → side false p = side false q) → (b = true → side true p = side true q) → f p = f q := by
  classical
  constructor
  · intro h p q ha hb
    have := yes_or_no a b (fun x => decide (f x = f p)) (fun x hx => by simp only [h x hx]) p q ha hb
    exact (by simpa using this : f q = f p).symm
  · exact fun h p hp => h _ _ hp.1 hp.2

/-- **raw, a ring has no side** -/
theorem raw_it_has_no_side {β : Type*} (f : Place → β) (h : ∀ p, f (turn p) = f p) : ∀ p q, f p = f q := fun p q => (what_has_an_answer false false f).1 (fun p _ => h p) p q (by simp) (by simp)

/-- **one record gives it a side.** The recorded side has an answer. The other has none -/
theorem one_record_gives_it_a_side : (∀ p, leaves true false p → side false (turn p) = side false p) ∧ (¬ ∀ p, leaves true false p → side true (turn p) = side true p) ∧
    (∀ p, leaves false true p → side true (turn p) = side true p) ∧ ¬ ∀ p, leaves false true p → side false (turn p) = side false p := by decide

/-- a record is a cut across the strip at one station -/
theorem where_the_cut_is : ∀ p : Place, (leaves true false p ↔ (onTheStrip p).1 = true) ∧ (leaves false true p ↔ (onTheStrip p).1 = false) := by decide

/-- **with both, no turn is left, and the place has an answer** -/
theorem two_records_and_no_turn_is_left : ∀ p, ¬ leaves true true p := by decide

/-! ## 2. Told against another ring -/

/-- **a place told against a reference:** turned back as far as the reference stands on from the blank -/
def told (r x : Place) : Place := match r with
  | (false, false) => x
  | (true, false) => (x.2, !x.1)
  | (true, true) => (!x.1, !x.2)
  | (false, true) => (!x.2, x.1)

theorem told_turn : ∀ r x : Place, told r (turn x) = turn (told r x) := by decide
/-- **turn both, and nothing told changes** -/
theorem told_both : ∀ r x : Place, told (turn r) (turn x) = told r x := by decide
theorem told_blank : ∀ x : Place, told (false, false) x = x := by decide
/-- told against one ring or against another, what two rings read of one another is the same -/
theorem told_through : ∀ r y x : Place, told (told r y) (told r x) = told y x := by decide
theorem turn_four : ∀ x : Place, turn^[4] x = x := by decide

/-! ## 3. The page -/

variable {n m : ℕ}

/-- an output: a ring, and which of its two -/
abbrev Output (n : ℕ) : Type := Fin n × Bool

/-- **the page:** `n + 1` rings, and a book of the outputs that are recorded. Ring `0` is the reference, that the `n` others are read against -/
@[ext] structure Page (n : ℕ) where
  ring : Bits (n + 1)
  book : Finset (Output n)
  deriving DecidableEq

/-- **the lines:** one for each ring and each mover, and one for each output, to record it -/
inductive Line (n m : ℕ) where
  | hold (s : Simple.Step (n + 1) m)
  | record (o : Output n)
  deriving DecidableEq

/-- what a page reads: each ring told against the reference -/
def Page.reads (P : Page n) : Bits n := fun a => told (P.ring 0) (P.ring a.succ)
def Page.shows (P : Page n) (o : Output n) : Bool := side o.2 (P.reads o.1)

-- **the movers.** Mover `j` brings to place `a` the ring that stands at `σ j a`. The reference is one of the places
variable (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- a step moves a ring -/
def Moves : Simple.Step (n + 1) m → Fin (n + 1) → Prop
  | .inl r, a => a = r
  | .inr j, a => σ j a ≠ a
instance (s : Simple.Step (n + 1) m) (a : Fin (n + 1)) : Decidable (Moves σ s a) := by cases s <;> (unfold Moves; infer_instance)

/-- **a record stops** any line that would move its ring, or the reference that it is told against -/
def Stopped (B : Finset (Output n)) : Line n m → Prop
  | .hold s => ∃ o ∈ B, Moves σ s 0 ∨ Moves σ s o.1.succ
  | .record _ => False
instance (B : Finset (Output n)) (ℓ : Line n m) : Decidable (Stopped σ B ℓ) := by cases ℓ <;> (unfold Stopped; infer_instance)

/-- which of a ring's two outputs are recorded -/
def recs (B : Finset (Output n)) (a : Fin n) : Bool × Bool := (decide ((a, false) ∈ B), decide ((a, true) ∈ B))

/-- **the step that a record leaves.** With one output recorded the ring goes to and fro between the two places that the record allows: on, where that leaves the recorded output alone, and back where it doesn't. With both recorded it stays -/
def slid (c : Bool × Bool) (r x : Place) : Place := if c.1 = c.2 then x else if leaves c.1 c.2 (told r x) then turn x else turn (turn (turn x))

/-- the same, of what is read: with nothing recorded a turn, with one output recorded the other is turned over, and with both nothing -/
def ownStep (c : Bool × Bool) (y : Place) : Place := match c with
  | (false, false) => turn y
  | (true, false) => (y.1, !y.2)
  | (false, true) => (!y.1, y.2)
  | (true, true) => y

theorem slid_reads : ∀ (c : Bool × Bool) (r x : Place), c ≠ (false, false) → told r (slid c r x) = ownStep c (told r x) := by decide
theorem slid_twice : ∀ (c : Bool × Bool) (r x : Place), slid c r (slid c r x) = x := by decide
theorem slid_leaves : ∀ (c : Bool × Bool) (r x : Place), (c.1 = true → side false (told r (slid c r x)) = side false (told r x)) ∧ (c.2 = true → side true (told r (slid c r x)) = side true (told r x)) := by decide

/-- **what a stopped line still does:** the own line of a ring moves it as far as its records allow. The reference stays, and a mover does nothing -/
def held (ℓ : Line n m) (P : Page n) : Page n := match ℓ with
  | .hold (.inl i) => { P with ring := fun a => if a = i then Fin.cases (motive := fun _ => Place) (P.ring 0) (fun b => slid (recs P.book b) (P.ring 0) (P.ring b.succ)) a else P.ring a }
  | _ => P

/-- **to cross a line.** A record is made where the output stands marked, and nowhere else -/
def cross (ℓ : Line n m) (P : Page n) : Page n :=
  if Stopped σ P.book ℓ then held ℓ P else match ℓ with
  | .hold s => { P with ring := step σ s P.ring }
  | .record o => if P.shows o then { P with book := insert o P.book } else P

theorem held_book (ℓ : Line n m) (P : Page n) : (held ℓ P).book = P.book := by rcases ℓ with (i | j) | o <;> rfl
theorem held_mover (j : Fin m) (P : Page n) : held (.hold (.inr j)) P = P := rfl
theorem held_zero (ℓ : Line n m) (P : Page n) : (held ℓ P).ring 0 = P.ring 0 := by
  rcases ℓ with (i | j) | o
  · show (if (0 : Fin (n + 1)) = i then P.ring 0 else P.ring 0) = _; split_ifs <;> rfl
  · rfl
  · rfl
theorem held_succ (i : Fin (n + 1)) (P : Page n) (b : Fin n) : (held (.hold (.inl i) : Line n m) P).ring b.succ = if b.succ = i then slid (recs P.book b) (P.ring 0) (P.ring b.succ) else P.ring b.succ := rfl
/-- a ring that the line does not move keeps its place -/
theorem held_apply (s : Simple.Step (n + 1) m) (P : Page n) (a : Fin (n + 1)) (h : ¬ Moves σ s a) : (held (.hold s) P).ring a = P.ring a := by
  rcases s with i | j
  · exact if_neg h
  · rfl
/-- **a recorded output shows what it showed** -/
theorem held_shows (ℓ : Line n m) (P : Page n) (o : Output n) (h : o ∈ P.book) : (held ℓ P).shows o = P.shows o := by
  rcases ℓ with (i | j) | o'
  · show side o.2 (told _ ((held (.hold (.inl i) : Line n m) P).ring o.1.succ)) = side o.2 (told (P.ring 0) (P.ring o.1.succ))
    rw [held_succ, show (held (.hold (.inl i) : Line n m) P).ring 0 = P.ring 0 from held_zero _ P]
    split_ifs
    · obtain ⟨a, b⟩ := o; cases b
      · exact (slid_leaves _ _ _).1 (decide_eq_true h)
      · exact (slid_leaves _ _ _).2 (decide_eq_true h)
    · rfl
  · rfl
  · rfl
theorem held_twice (ℓ : Line n m) (P : Page n) : held ℓ (held ℓ P) = P := by
  rcases ℓ with (i | j) | o
  · refine Page.ext (funext fun a => ?_) rfl
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [held_zero, held_zero]
    · rw [held_succ, held_succ, held_zero, held_book]
      split_ifs
      · exact slid_twice _ _ _
      · rfl
  · rfl
  · rfl

/-- a run: lines crossed one after another -/
def run (w : List (Line n m)) (P : Page n) : Page n := w.foldl (fun P ℓ => cross σ ℓ P) P

@[simp] theorem run_nil (P : Page n) : run σ [] P = P := rfl
@[simp] theorem run_cons (ℓ : Line n m) (w : List (Line n m)) (P : Page n) : run σ (ℓ :: w) P = run σ w (cross σ ℓ P) := rfl
theorem run_append (w w' : List (Line n m)) (P : Page n) : run σ (w ++ w') P = run σ w' (run σ w P) := List.foldl_append

/-- what a step brings to a place -/
theorem step_apply (s : Simple.Step (n + 1) m) (x : Bits (n + 1)) (a : Fin (n + 1)) (h : ¬ Moves σ s a) : step σ s x a = x a := by
  rcases s with i | j
  · exact if_neg h
  · exact congrArg x (not_not.1 h)

/-! ## 4. Nothing recorded: the form of quantum theory -/

/-- **the page has some movers of the others among its own:** for each of them one of its own, that does the same to the others and leaves the reference -/
structure Has {k : ℕ} (τ : Fin k → Equiv.Perm (Fin n)) (J : Fin k → Fin m) : Prop where
  moves : ∀ j a, σ (J j) a.succ = (τ j a).succ
  leaves : ∀ j, σ (J j) 0 = 0

/-- any movers of the others can be had so -/
theorem can_be_had {k : ℕ} (τ : Fin k → Equiv.Perm (Fin n)) : ∃ θ : Fin k → Equiv.Perm (Fin (n + 1)), Has θ τ id :=
  ⟨fun j => (finSuccEquiv n).symm.permCongr (Equiv.optionCongr (τ j)), fun j a => by simp [Equiv.permCongr_apply], fun j => by simp [Equiv.permCongr_apply]⟩

/-- a step of the simple model, as a line of the page -/
def onPage {k : ℕ} (J : Fin k → Fin m) : Simple.Step n k → Line n m
  | .inl a => .hold (.inl a.succ)
  | .inr j => .hold (.inr (J j))

variable {σ} in
/-- **1. While no record stops it, the page reads as the simple model does,** step for step -/
theorem it_is_the_simple_model {k : ℕ} {τ : Fin k → Equiv.Perm (Fin n)} {J : Fin k → Fin m} (f : Has σ τ J) (u : List (Simple.Step n k)) : ∀ P : Page n, (∀ s ∈ u, ¬ Stopped σ P.book (onPage J s)) →
    (run σ (u.map (onPage J)) P).reads = steps τ u P.reads ∧ (run σ (u.map (onPage J)) P).book = P.book := by
  induction u with
  | nil => exact fun P _ => ⟨rfl, rfl⟩
  | cons s u ih =>
    intro P h
    have one : (cross σ (onPage J s) P).reads = step τ s P.reads ∧ (cross σ (onPage J s) P).book = P.book := by
      have ns := h s List.mem_cons_self
      rcases s with a | j
      · have e : cross σ (onPage J (.inl a)) P = { P with ring := step σ (.inl a.succ) P.ring } := if_neg ns
        rw [e]; refine ⟨funext fun b => ?_, rfl⟩
        show told (if (0 : Fin (n + 1)) = a.succ then turn (P.ring 0) else P.ring 0) (if b.succ = a.succ then turn (P.ring b.succ) else P.ring b.succ) = if b = a then _ else _
        rw [if_neg (Fin.succ_ne_zero a).symm]
        by_cases q : b = a
        · subst q; rw [if_pos rfl, if_pos rfl]; exact told_turn _ _
        · rw [if_neg q, if_neg fun e => q (Fin.succ_injective _ e)]; rfl
      · have e : cross σ (onPage J (.inr j)) P = { P with ring := step σ (.inr (J j)) P.ring } := if_neg ns
        rw [e]; refine ⟨funext fun b => ?_, rfl⟩
        show told (P.ring (σ (J j) 0)) (P.ring (σ (J j) b.succ)) = _
        rw [f.leaves, f.moves]; rfl
    have := ih (cross σ (onPage J s) P) fun s' hs => by rw [one.2]; exact h s' (List.mem_cons_of_mem _ hs)
    rw [List.map_cons, run_cons]
    exact ⟨this.1.trans (by rw [one.1]; rfl), this.2.trans one.2⟩

/-- with nothing recorded, nothing is stopped -/
theorem nothing_is_stopped (ℓ : Line n m) : ¬ Stopped σ ∅ ℓ := by cases ℓ <;> simp [Stopped]

/-- the page whose others read `x`, with the reference blank and nothing recorded -/
def blank (x : Bits n) : Page n := ⟨Fin.cons (false, false) x, ∅⟩
theorem blank_reads (x : Bits n) : (blank x).reads = x := funext fun a => told_blank _

variable {σ} in
/-- **2. So with nothing recorded it has the form of quantum theory:** `Simple.Quantum` is said of what these pages read. All it takes is that some of its movers leave the reference and join the others -/
theorem the_form_of_quantum_theory {k : ℕ} {τ : Fin k → Equiv.Perm (Fin n)} {J : Fin k → Fin m} (f : Has σ τ J) (h : Simple.Joined τ) :
    Simple.Quantum τ ∧ ∀ (u : List (Simple.Step n k)) (x : Bits n), (run σ (u.map (onPage J)) (blank x)).reads = steps τ u x :=
  ⟨Simple.the_simple_model τ h, fun u x => by
    rw [(it_is_the_simple_model f u _ fun s _ => nothing_is_stopped σ _).1, blank_reads]⟩

/-- what the page reads, with the reference among it, told against itself: blank -/
def Page.all (P : Page n) : Bits (n + 1) := Fin.cons (false, false) P.reads
theorem all_is (P : Page n) (a : Fin (n + 1)) : P.all a = told (P.ring 0) (P.ring a) := by
  refine Fin.cases ?_ (fun a => rfl) a
  exact (by decide : ∀ r : Place, ((false, false) : Place) = told r r) _

/-- **3. A mover may bring another ring to the place of the reference.** Then everything is read against that ring instead. What is read after goes by what was read before, and by nothing else -/
theorem read_against_another (j : Fin m) (P : Page n) (h : ¬ Stopped σ P.book (.hold (.inr j))) :
    (cross σ (.hold (.inr j)) P).reads = fun a => told (P.all (σ j 0)) (P.all (σ j a.succ)) := by
  rw [show cross σ (.hold (.inr j)) P = { P with ring := step σ (.inr j) P.ring } from if_neg h]
  funext a; rw [all_is, all_is, told_through]; rfl

/-! ### A mover for each exchange -/

/-- a mover for each two of `g` rings, that exchanges them -/
def everyExchange (g : ℕ) (i : Fin (g * g)) : Equiv.Perm (Fin g) := Equiv.swap (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- the page that has one for each two of its rings, the reference among them, has one for each two of the others -/
theorem every_exchange_has (n : ℕ) : Has (everyExchange (n + 1)) (everyExchange n) fun i => finProdFinEquiv ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ) := by
  refine ⟨fun j a => ?_, fun j => ?_⟩
  · rw [everyExchange, everyExchange, Equiv.symm_apply_apply]
    exact ((Fin.succ_injective n).swap_apply _ _ _)
  · rw [everyExchange, Equiv.symm_apply_apply]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm

theorem every_exchange_joins (n : ℕ) : Simple.Joined (everyExchange n) := fun a b =>
  Relation.ReflTransGen.single ⟨finProdFinEquiv (a, b), by rw [everyExchange, Equiv.symm_apply_apply]; exact Equiv.swap_apply_left a b⟩

/-- **4. The page with a mover for each exchange has the form of quantum theory** -/
theorem the_page_has_the_form (n : ℕ) : Simple.Quantum (everyExchange n) ∧
    ∀ (u : List (Simple.Step n (n * n))) (x : Bits n), (run (everyExchange (n + 1)) (u.map (onPage fun i => finProdFinEquiv ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ))) (blank x)).reads = steps (everyExchange n) u x :=
  the_form_of_quantum_theory (every_exchange_has n) (every_exchange_joins n)

/-! ## 5. A record -/

theorem book_cross (ℓ : Line n m) (P : Page n) : P.book ⊆ (cross σ ℓ P).book := by
  unfold cross; split_ifs
  · rw [held_book]
  · cases ℓ with
    | hold s => rfl
    | record o => dsimp only; split_ifs; exacts [Finset.subset_insert _ _, subset_rfl]

/-- **5. The book only grows** -/
theorem the_book_only_grows (w : List (Line n m)) : ∀ P : Page n, P.book ⊆ (run σ w P).book := by
  induction w with
  | nil => exact fun P => subset_rfl
  | cons ℓ w ih => exact fun P => (book_cross σ ℓ P).trans (ih _)

theorem hold_book (s : Simple.Step (n + 1) m) (P : Page n) : (cross σ (.hold s) P).book = P.book := by
  unfold cross; split_ifs
  · exact held_book _ P
  · rfl

theorem slid_goes_by_what_is_read : ∀ (c : Bool × Bool) (r x r' x' : Place), told r x = told r' x' → told r (slid c r x) = told r' (slid c r' x') := by decide
/-- what a stopped line does goes by what is read and by the book, and by nothing else about the rings -/
theorem held_by_what_is_read (ℓ : Line n m) (P Q : Page n) (h1 : P.reads = Q.reads) (h2 : P.book = Q.book) : (held ℓ P).reads = (held ℓ Q).reads := by
  rcases ℓ with (i | j) | o
  · funext a
    show told _ ((held (.hold (.inl i) : Line n m) P).ring a.succ) = told _ ((held (.hold (.inl i) : Line n m) Q).ring a.succ)
    rw [held_succ, held_succ, held_zero, held_zero, h2]
    split_ifs
    · exact slid_goes_by_what_is_read _ _ _ _ _ (congrFun h1 a)
    · exact congrFun h1 a
  · exact h1
  · exact h1

/-- **a line that moves neither the ring of an output nor the reference, and the line that records that output,** leave one page in either order -/
theorem hold_then_record (s : Simple.Step (n + 1) m) (o : Output n) (hs : ¬ (Moves σ s 0 ∨ Moves σ s o.1.succ)) (P : Page n) :
    cross σ (.hold s) (cross σ (.record o) P) = cross σ (.record o) (cross σ (.hold s) P) := by
  have rec' : ∀ Q : Page n, cross σ (.record o) Q = if Q.shows o then { Q with book := insert o Q.book } else Q := fun Q => if_neg fun h => h
  have stop : Stopped σ (insert o P.book) (.hold s) ↔ Stopped σ P.book (.hold s) := by
    constructor
    · rintro ⟨q, hq, r⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact (hs r).elim
      · exact ⟨q, hq, r⟩
    · rintro ⟨q, hq, r⟩; exact ⟨q, Finset.mem_insert_of_mem hq, r⟩
  have ring_ : (cross σ (.hold s) { P with book := insert o P.book }).ring = (cross σ (.hold s) P).ring := by
    by_cases st : Stopped σ P.book (.hold s)
    · rw [show cross σ (.hold s) P = held (.hold s) P from if_pos st, show cross σ (.hold s) { P with book := insert o P.book } = held (.hold s) { P with book := insert o P.book } from if_pos (stop.2 st)]
      funext a; refine Fin.cases ?_ (fun b => ?_) a
      · rw [held_zero, held_zero]
      · rcases s with i | j
        · rw [held_succ, held_succ]
          by_cases e : b.succ = i
          · rw [if_pos e, if_pos e]
            have ne : b ≠ o.1 := fun q => hs (.inr (show o.1.succ = i by rw [← q]; exact e))
            have : recs (insert o P.book) b = recs P.book b := by
              have h : ∀ c, (b, c) ∈ insert o P.book ↔ (b, c) ∈ P.book := fun c => by rw [Finset.mem_insert, or_iff_right]; rintro rfl; exact ne rfl
              simp only [recs, h]
            show slid (recs (insert o P.book) b) _ _ = _; rw [this]
          · rw [if_neg e, if_neg e]
        · rfl
    · rw [show cross σ (.hold s) P = { P with ring := step σ s P.ring } from if_neg st, show cross σ (.hold s) { P with book := insert o P.book } = { ({ P with book := insert o P.book } : Page n) with ring := step σ s P.ring } from if_neg fun q => st (stop.1 q)]
  have sh : (cross σ (.hold s) P).shows o = P.shows o := by
    have : ∀ a, ¬ Moves σ s a → (cross σ (.hold s) P).ring a = P.ring a := fun a h => by
      unfold cross; split_ifs
      · exact held_apply σ s P a h
      · exact step_apply σ s _ a h
    show side o.2 (told _ _) = side o.2 (told _ _)
    rw [this 0 fun q => hs (.inl q), this _ fun q => hs (.inr q)]
  rw [rec', rec', sh]
  split_ifs with d
  · exact Page.ext ring_ (by rw [hold_book]; show insert o P.book = insert o (cross σ (.hold s) P).book; rw [hold_book])
  · rfl

theorem side_stays_once (ℓ : Line n m) (P : Page n) (o : Output n) (h : o ∈ P.book) : (cross σ ℓ P).shows o = P.shows o := by
  unfold cross; split_ifs with s
  · exact held_shows ℓ P o h
  · cases ℓ with
    | hold s' =>
      show side o.2 (told (step σ s' P.ring 0) (step σ s' P.ring o.1.succ)) = side o.2 (told (P.ring 0) (P.ring o.1.succ))
      rw [step_apply σ s' _ 0 fun q => s ⟨o, h, .inl q⟩, step_apply σ s' _ _ fun q => s ⟨o, h, .inr q⟩]
    | record o' => dsimp only; split_ifs <;> rfl

/-- **6. A recorded output stays as it reads,** whatever lines are crossed after, in any order -/
theorem what_is_recorded_stays (w : List (Line n m)) : ∀ (P : Page n) (o : Output n), o ∈ P.book → (run σ w P).shows o = P.shows o := by
  induction w with
  | nil => exact fun P o _ => rfl
  | cons ℓ w ih => exact fun P o h => (ih _ o (book_cross σ ℓ P h)).trans (side_stays_once σ ℓ P o h)

/-- **the own line of a ring,** in what is read: it moves that ring as its records allow, and no other -/
theorem own_line (a : Fin n) (P : Page n) : (cross σ (.hold (.inl a.succ)) P).book = P.book ∧ (cross σ (.hold (.inl a.succ)) P).reads = Function.update P.reads a (ownStep (recs P.book a) (P.reads a)) := by
  by_cases s : Stopped σ P.book (.hold (.inl a.succ) : Line n m)
  · rw [show cross σ (.hold (.inl a.succ)) P = held (.hold (.inl a.succ) : Line n m) P from if_pos s]
    refine ⟨rfl, funext fun b => ?_⟩
    show told _ ((held (.hold (.inl a.succ) : Line n m) P).ring b.succ) = _
    rw [held_succ, show (held (.hold (.inl a.succ) : Line n m) P).ring 0 = P.ring 0 from held_zero _ P]
    by_cases e : b = a
    · subst e; rw [if_pos rfl, Function.update_self]
      refine slid_reads _ _ _ fun q => ?_
      obtain ⟨⟨a, c⟩, ho, h | h⟩ := s
      · exact Fin.succ_ne_zero b (show (0 : Fin (n + 1)) = b.succ from h).symm
      · have : a = b := Fin.succ_injective _ (show a.succ = b.succ from h)
        subst this; simp only [recs, Prod.mk.injEq, decide_eq_false_iff_not] at q
        cases c; exacts [q.1 ho, q.2 ho]
    · rw [if_neg fun q => e (Fin.succ_injective _ q), Function.update_of_ne e]; rfl
  · have c : recs P.book a = (false, false) := by
      simp only [recs, Prod.mk.injEq, decide_eq_false_iff_not]
      exact ⟨fun h => s ⟨_, h, .inr rfl⟩, fun h => s ⟨_, h, .inr rfl⟩⟩
    rw [show cross σ (.hold (.inl a.succ)) P = { P with ring := step σ (.inl a.succ) P.ring } from if_neg s, c]
    refine ⟨rfl, funext fun b => ?_⟩
    show told (if (0 : Fin (n + 1)) = a.succ then turn (P.ring 0) else P.ring 0) (if b.succ = a.succ then turn (P.ring b.succ) else P.ring b.succ) = _
    rw [if_neg (Fin.succ_ne_zero a).symm]
    by_cases e : b = a
    · subst e; rw [if_pos rfl, Function.update_self]; exact told_turn _ _
    · rw [if_neg fun q => e (Fin.succ_injective _ q), Function.update_of_ne e]; rfl

/-- a page tells the truth when every recorded output stands marked. A blank book does, and every run keeps it so -/
def Page.True (P : Page n) : Prop := ∀ o ∈ P.book, P.shows o = true

theorem truth_once (ℓ : Line n m) (P : Page n) (t : P.True) : (cross σ ℓ P).True := by
  intro o ho
  by_cases h : o ∈ P.book
  · rw [side_stays_once σ ℓ P o h]; exact t o h
  · by_cases s : Stopped σ P.book ℓ
    · rw [show cross σ ℓ P = held ℓ P from if_pos s, held_book] at ho; exact absurd ho h
    · cases ℓ with
      | hold t => rw [show cross σ (.hold t) P = { P with ring := step σ t P.ring } from if_neg s] at ho; exact absurd ho h
      | record o' =>
        have e : cross σ (.record o') P = if P.shows o' then { P with book := insert o' P.book } else P := if_neg s
        rw [e] at ho ⊢; split_ifs at ho ⊢ with d
        · rcases Finset.mem_insert.1 ho with rfl | q
          · exact d
          · exact absurd q h
        · exact absurd ho h

theorem the_truth_stays (w : List (Line n m)) : ∀ P : Page n, P.True → (run σ w P).True := by
  induction w with
  | nil => exact fun P t => t
  | cons ℓ w ih => exact fun P t => ih _ (truth_once σ ℓ P t)

/-- **7. Asked again, the answer is the same,** and nothing more is done -/
theorem asked_again_the_same (o : Output n) (P : Page n) : cross σ (.record o) (cross σ (.record o) P) = cross σ (.record o) P := by
  have ns : ∀ B, ¬ Stopped σ B (.record o) := fun B h => h
  simp only [cross, if_neg (ns _)]
  split_ifs
  · ext1 <;> simp
  · rfl
  · rfl

/-- **8. Two pages become one.** Where the output stands marked, the page with the record and the page without it are the same page after -/
theorem two_pages_become_one (o : Output n) (P : Page n) (h : o ∉ P.book) (d : P.shows o = true) :
    P ≠ { P with book := insert o P.book } ∧ cross σ (.record o) P = cross σ (.record o) { P with book := insert o P.book } := by
  have ns : ∀ B, ¬ Stopped σ B (.record o) := fun B h => h
  refine ⟨fun e => h ((congrArg Page.book e) ▸ Finset.mem_insert_self o _), ?_⟩
  have d' : Page.shows { P with book := insert o P.book } o = true := d
  simp only [cross, if_neg (ns _), d, d', if_true]; ext1 <;> simp

/-! ## 6. The arrow -/

theorem four_and_home : ∀ p : Place, turn^[3] (turn p) = p := by decide

theorem mover_again (j : Fin m) (k : ℕ) (x : Bits (n + 1)) : (step σ (.inr j))^[k] x = x ∘ ⇑(σ j ^ k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    show (x ∘ ⇑(σ j)) ∘ ⇑(σ j ^ k) = _
    rw [pow_succ']; rfl

/-- a step, taken so many times more, is home -/
theorem a_step_comes_home (s : Simple.Step (n + 1) m) : ∃ k : ℕ, ∀ x : Bits (n + 1), (step σ s)^[k] (step σ s x) = x := by
  rcases s with i | j
  · refine ⟨3, fun x => ?_⟩
    funext a; by_cases h : a = i
    · simpa [step, h] using four_and_home (x i)
    · simp [step, h]
  · refine ⟨orderOf (σ j) - 1, fun x => ?_⟩
    rw [← Function.iterate_succ_apply, mover_again, Nat.succ_eq_add_one, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]; rfl

theorem one_line_taken_back (ℓ : Line n m) (P : Page n) (h : (cross σ ℓ P).book = P.book) : ∃ w, run σ w (cross σ ℓ P) = P := by
  by_cases s : Stopped σ P.book ℓ
  · refine ⟨[ℓ], ?_⟩
    rw [run_cons, run_nil, show cross σ ℓ P = held ℓ P from if_pos s, show cross σ ℓ (held ℓ P) = held ℓ (held ℓ P) from if_pos (by rw [held_book]; exact s), held_twice]
  · cases ℓ with
    | hold t =>
      have again : ∀ (k : ℕ) (x : Bits (n + 1)), run σ (List.replicate k (.hold t)) { P with ring := x } = { P with ring := (step σ t)^[k] x } := by
        intro k; induction k with
        | zero => exact fun r => rfl
        | succ k ih => intro r; rw [List.replicate_succ, run_cons]; exact (congrArg (run σ (List.replicate k (.hold t))) (if_neg s)).trans (ih _)
      obtain ⟨k, hk⟩ := a_step_comes_home σ t
      refine ⟨List.replicate k (.hold t), ?_⟩
      rw [show cross σ (.hold t) P = { P with ring := step σ t P.ring } from if_neg s, again, hk]
    | record o =>
      refine ⟨[], ?_⟩
      rw [run_nil]; simp only [cross, if_neg s] at h ⊢
      split_ifs at h ⊢
      · exact Page.ext rfl h
      · rfl

theorem taken_back (w : List (Line n m)) : ∀ P : Page n, (run σ w P).book = P.book → ∃ w', run σ w' (run σ w P) = P := by
  induction w with
  | nil => exact fun P _ => ⟨[], rfl⟩
  | cons ℓ w ih =>
    intro P h; rw [run_cons] at h ⊢
    have b : (cross σ ℓ P).book = P.book := Finset.Subset.antisymm (h ▸ the_book_only_grows σ w _) (book_cross σ ℓ P)
    obtain ⟨w1, h1⟩ := ih (cross σ ℓ P) (h.trans b.symm)
    obtain ⟨w2, h2⟩ := one_line_taken_back σ ℓ P b
    exact ⟨w1 ++ w2, by rw [run_append, h1, h2]⟩

/-- **9. A run can be undone exactly when it has recorded nothing new** -/
theorem undone_exactly_when_nothing_new_is_recorded (w : List (Line n m)) (P : Page n) : (∃ w', run σ w' (run σ w P) = P) ↔ (run σ w P).book = P.book := by
  refine ⟨fun ⟨w', h⟩ => Finset.Subset.antisymm ?_ (the_book_only_grows σ w P), taken_back σ w P⟩
  have := the_book_only_grows σ w' (run σ w P); rwa [h] at this

/-- **10. The arrow runs out:** of any chain of pages, each come to from the last by a run that records something new, there are at most `2 n` steps -/
theorem the_arrow_runs_out (c : ℕ → Page n) (k : ℕ) (h : ∀ i < k, ∃ w, c (i + 1) = run σ w (c i) ∧ (c (i + 1)).book ≠ (c i).book) : k ≤ 2 * n := by
  have g : ∀ i ≤ k, i ≤ (c i).book.card := by
    intro i; induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨w, e, ne⟩ := h i hi
      have sub : (c i).book ⊆ (c (i + 1)).book := e ▸ the_book_only_grows σ w (c i)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun q => ne q.symm⟩)
      have := ih (Nat.le_of_succ_le hi); omega
  exact (g k le_rfl).trans ((Finset.card_le_univ _).trans (by simp [Fintype.card_prod, mul_comm]))

end Minimal
#print axioms Minimal.a_ring_is_the_strip
#print axioms Minimal.the_turn_is_the_only_one
#print axioms Minimal.and_both_conditions_are_needed
#print axioms Minimal.once_round_and_twice
#print axioms Minimal.it_is_no_plain_band
#print axioms Minimal.what_has_an_answer
#print axioms Minimal.raw_it_has_no_side
#print axioms Minimal.one_record_gives_it_a_side
#print axioms Minimal.where_the_cut_is
#print axioms Minimal.two_records_and_no_turn_is_left
#print axioms Minimal.told_both
#print axioms Minimal.it_is_the_simple_model
#print axioms Minimal.the_form_of_quantum_theory
#print axioms Minimal.read_against_another
#print axioms Minimal.the_page_has_the_form
#print axioms Minimal.the_book_only_grows
#print axioms Minimal.what_is_recorded_stays
#print axioms Minimal.own_line
#print axioms Minimal.the_truth_stays
#print axioms Minimal.asked_again_the_same
#print axioms Minimal.two_pages_become_one
#print axioms Minimal.undone_exactly_when_nothing_new_is_recorded
#print axioms Minimal.the_arrow_runs_out
