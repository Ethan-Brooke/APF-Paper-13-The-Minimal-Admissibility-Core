/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalAgain
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic.NoncommRing

/-!
**K1 to K5 and the closing theorem, of the minimal page, with nothing under them but this folder and Mathlib.**

In the chain the same statements stand on a drawing of a more general form. Here they are said of the minimal page's own runs, with its book, its reference and its movers.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root nat_inv_pos size_nonneg size_zero)

/-- **the movers,** for each number of rings: some that together make every exchange -/
class Movers where
  many : ℕ → ℕ
  mv : ∀ n, Fin (many n) → Equiv.Perm (Fin n)
  all : ∀ n, Subgroup.closure (Set.range (mv n)) = ⊤

/-- **the page with a mover for each two of its rings** -/
@[reducible] def aMoverForEachTwo : Movers where
  many g := g * g
  mv := everyExchange
  all g := by
    refine top_le_iff.mp (Equiv.Perm.closure_isSwap.symm.le.trans (Subgroup.closure_mono ?_))
    rintro _ ⟨a, b, -, rfl⟩
    exact ⟨finProdFinEquiv (a, b), by simp [everyExchange]⟩

variable [Movers] {k m n : ℕ}

/-! ## 1. Runs, families and what they are as numbers -/

abbrev Reading (n : ℕ) : Type := Bits n
/-- a run: rings turned and movers worked, one after another -/
abbrev Run (n : ℕ) : Type := List (Step n (Movers.many n))
/-- a family of readings, and runs merged -/
abbrev Fam (n : ℕ) : Type := List (Reading n)
abbrev Merged (n : ℕ) : Type := List (Run n)
/-- an event: runs merged, branch by branch. A state: some families -/
abbrev Event (n : ℕ) : Type := List (Merged n)
abbrev State (n : ℕ) : Type := List (Fam n)

def run (u : Run n) (x : Reading n) : Reading n := steps (Movers.mv n) u x
/-- the two outputs of each ring that two readings have alike -/
def alike (e x : Reading n) : ℕ := ∑ a, (((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat)
/-- **the score:** what is alike, less one for each ring -/
def score (e : Reading n) (u : Run n) (x : Reading n) : ℤ := alike e (run u x) - n
/-- a family scored against another, with runs merged between: every one with every one -/
def scores (E : Fam n) (S : Merged n) (P : Fam n) : ℤ := (E.map fun e => (S.map fun u => (P.map fun x => score e u x).sum).sum).sum
def after (S : Merged n) (P : Fam n) : Fam n := S.flatMap fun u => P.map (run u)
def andThen (S V : Merged n) : Merged n := S.flatMap fun u => V.map (u ++ ·)
def nothing : Merged n := [[]]

/-- the numbers: one for each ring of a reading, added up over a family. A run's matrix, and that of runs merged -/
def vec (x : Reading n) : Fin n → ℂ := fun r => val (x r)
def num (P : Fam n) : Fin n → ℂ := (P.map vec).sum
def line : Step n (Movers.many n) → Matrix (Fin n) (Fin n) ℂ := Simple.M1 (Movers.mv n)
def mat1 (u : Run n) : Matrix (Fin n) (Fin n) ℂ := (u.map line).reverse.prod
def mat (S : Merged n) : Matrix (Fin n) (Fin n) ℂ := (S.map mat1).sum

omit [Movers] in
theorem num_is (P : Fam n) : num P = Simple.zs P := rfl
theorem mat1_is (u : Run n) : mat1 u = Simple.M (Movers.mv n) u := rfl
theorem mat_is (S : Merged n) : mat S = Simple.Ms (Movers.mv n) S := rfl
theorem after_is (S : Merged n) (P : Fam n) : after S P = done (Movers.mv n) S P := rfl

omit [Movers] in
theorem val_on (p : Place) : val (turn p) = I * val p := Simple.val_turn p
omit [Movers] in
theorem val_ons (p : Place) (k : ℕ) : val (turn^[k] p) = I ^ k * val p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', val_on, ih, pow_succ]; ring
theorem mat1_append (u v : Run n) : mat1 (u ++ v) = mat1 v * mat1 u := by simp [mat1]
theorem mat1_nil : mat1 ([] : Run n) = 1 := rfl
theorem mat_append (S S' : Merged n) : mat (S ++ S') = mat S + mat S' := by simp [mat]
omit [Movers] in
theorem num_append (P Q : Fam n) : num (P ++ Q) = num P + num Q := by simp [num]
theorem run_append (u v : Run n) (x : Reading n) : run (u ++ v) x = run v (run u x) := List.foldl_append
theorem vec_run (u : Run n) (x : Reading n) : vec (run u x) = mat1 u *ᵥ vec x := Simple.run_is _ u x
theorem mat1_unitary (u : Run n) : (mat1 u)ᴴ * mat1 u = 1 := Simple.run_unitary _ u
theorem mat_nothing : mat (nothing : Merged n) = 1 := by simp [mat, nothing, mat1_nil]
theorem mat_single (u : Run n) : mat [u] = mat1 u := by simp [mat]
theorem num_after (S : Merged n) (P : Fam n) : num (after S P) = mat S *ᵥ num P := Simple.done_is _ S P
omit [Movers] in
theorem every_number (z : Fin n → GaussianInt) : ∃ P : Fam n, num P = fun r => 2 * (z r : ℂ) := Simple.every_number z

theorem mat_andThen (S V : Merged n) : mat (andThen S V) = mat V * mat S := by
  have one : ∀ u : Run n, mat (V.map (u ++ ·)) = mat V * mat1 u := fun u => by
    induction V with
    | nil => simp [mat]
    | cons v V ih => simp only [mat, List.map_cons, List.sum_cons, mat1_append, Matrix.add_mul] at ih ⊢; rw [ih]
  induction S with
  | nil => simp [andThen, mat]
  | cons u S ih => rw [show andThen (u :: S) V = V.map (u ++ ·) ++ andThen S V from rfl, mat_append, one, ih, show mat (u :: S) = mat1 u + mat S by simp [mat], Matrix.mul_add]

omit [Movers] in
theorem alike_is (e x : Reading n) : ((alike e x : ℕ) : ℤ) - n = Simple.score e x := by rw [Simple.score, alike]
theorem score_eq (e : Reading n) (u : Run n) (x : Reading n) : (score e u x : ℝ) = (star (vec e) ⬝ᵥ mat1 u *ᵥ vec x).re / 2 := by
  rw [score, alike_is, ← vec_run]; exact Simple.score_is e (run u x)

theorem scores_eq (E : Fam n) (S : Merged n) (P : Fam n) : (scores E S P : ℝ) = (star (num E) ⬝ᵥ mat S *ᵥ num P).re / 2 := by
  have h1 : ∀ (e : Reading n) (u : Run n), ((P.map fun x => score e u x).sum : ℝ) = (star (vec e) ⬝ᵥ mat1 u *ᵥ num P).re / 2 := fun e u => by
    induction P with
    | nil => simp [num]
    | cons x P ih => rw [List.map_cons, List.sum_cons, show num (x :: P) = vec x + num P by simp [num], mulVec_add, dotProduct_add, add_re, Int.cast_add, ih, score_eq]; ring
  have h2 : ∀ e : Reading n, ((S.map fun u => (P.map fun x => score e u x).sum).sum : ℝ) = (star (vec e) ⬝ᵥ mat S *ᵥ num P).re / 2 := fun e => by
    induction S with
    | nil => simp [mat]
    | cons u S ih => rw [List.map_cons, List.sum_cons, show mat (u :: S) = mat1 u + mat S by simp [mat], add_mulVec, dotProduct_add, add_re, Int.cast_add, ih, h1]; ring
  unfold scores
  induction E with
  | nil => simp [num]
  | cons e E ih => rw [List.map_cons, List.sum_cons, show num (e :: E) = vec e + num E by simp [num], star_add, add_dotProduct, add_re, Int.cast_add, ih, h2]; ring

/-! ### What the movers can do -/

/-- every way of moving the rings about is a run -/
theorem every_move_is_a_run (τ : Equiv.Perm (Fin n)) : ∃ u : Run n, ∀ x : Reading n, run u x = fun a => x (τ a) := by
  have h : τ ∈ Subgroup.closure (Set.range (Movers.mv n)) := by rw [Movers.all]; exact Subgroup.mem_top τ
  refine Subgroup.closure_induction (p := fun τ _ => ∃ u : Run n, ∀ x : Reading n, run u x = fun a => x (τ a)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j, rfl⟩; exact ⟨[.inr j], fun x => rfl⟩
  · exact ⟨[], fun x => rfl⟩
  · rintro σ τ - - ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨u ++ v, fun x => by rw [run_append, hu, hv]; rfl⟩
  · rintro σ - ⟨u, hu⟩
    have pow : ∀ k : ℕ, ∃ v : Run n, ∀ x : Reading n, run v x = fun a => x ((σ ^ k) a) := fun k => by
      induction k with
      | zero => exact ⟨[], fun x => rfl⟩
      | succ k ih => obtain ⟨v, hv⟩ := ih; exact ⟨u ++ v, fun x => by rw [run_append, hu, hv, pow_succ']; rfl⟩
    obtain ⟨v, hv⟩ := pow (orderOf σ - 1)
    refine ⟨v, fun x => ?_⟩
    rw [hv, show σ ^ (orderOf σ - 1) = σ⁻¹ from (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one])).symm]

theorem joined (n : ℕ) : Simple.Joined (Movers.mv n) := fun a b => by
  have go : ∀ τ ∈ Subgroup.closure (Set.range (Movers.mv n)), ∀ a, Relation.ReflTransGen (fun a c => ∃ j, Movers.mv n j a = c) a (τ a) := by
    intro τ h
    refine Subgroup.closure_induction (p := fun τ _ => ∀ a, Relation.ReflTransGen (fun a c => ∃ j, Movers.mv n j a = c) a (τ a)) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨j, rfl⟩ a; exact .single ⟨j, rfl⟩
    · exact fun a => .refl
    · intro σ τ _ _ h1 h2 a; exact (h2 a).trans (h1 (τ a))
    · intro σ _ h1 a
      have pow : ∀ (k : ℕ) (a), Relation.ReflTransGen (fun a c => ∃ j, Movers.mv n j a = c) a ((σ ^ k) a) := fun k => by
        induction k with
        | zero => exact fun a => .refl
        | succ k ih => intro a; rw [pow_succ', Equiv.Perm.mul_apply]; exact (ih a).trans (h1 _)
      rw [show σ⁻¹ = σ ^ (orderOf σ - 1) from inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one])]
      exact pow _ a
  have := go (Equiv.swap a b) (by rw [Movers.all]; exact Subgroup.mem_top _) a
  rwa [Equiv.swap_apply_left] at this

theorem every_doubled (G : Matrix (Fin n) (Fin n) GaussianInt) : ∃ S : Merged n, mat S = (2 : ℂ) • G.map GaussianInt.toComplex := Simple.twice (joined n) G

/-! ## 2. K1 and K2 -/

/-- what every test reads alike is alike -/
theorem tests_tell (v w : Fin n → ℂ) (h : ∀ E : Fam n, (star (num E) ⬝ᵥ v).re = (star (num E) ⬝ᵥ w).re) : v = w := by
  funext r
  have key : ∀ z : GaussianInt, (star (2 * (z : ℂ)) * v r).re = (star (2 * (z : ℂ)) * w r).re := fun z => by
    obtain ⟨E, hE⟩ := every_number (Pi.single r z)
    have := h E
    rw [hE] at this
    simp only [dotProduct, Pi.star_apply] at this
    rw [Finset.sum_eq_single r (fun a _ ha => by simp [ha]) (by simp), Finset.sum_eq_single r (fun a _ ha => by simp [ha]) (by simp)] at this
    simpa using this
  have a := key 1; have b := key ⟨0, 1⟩
  apply Complex.ext
  · simpa using a
  · simpa [GaussianInt.toComplex_def] using b

theorem vec_injective : Function.Injective (vec (n := n)) := fun x y h => by
  funext r
  have h := congrFun h r
  have h1 := congrArg re h; have h2 := congrArg im h
  rcases hx : x r with ⟨a, b⟩; rcases hy : y r with ⟨c, d⟩
  simp only [vec, hx, hy] at h1 h2
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> simp [val] <;> norm_num

/-- a matrix is told by what it does to readings -/
theorem mat_ext_vec (A B : Matrix (Fin n) (Fin n) ℂ) (h : ∀ x : Reading n, A *ᵥ vec x = B *ᵥ vec x) : A = B := by
  have fam : ∀ P : Fam n, A *ᵥ num P = B *ᵥ num P := fun P => by
    induction P with
    | nil => simp [num]
    | cons x P ih => simp only [num, List.map_cons, List.sum_cons, mulVec_add] at ih ⊢; rw [ih, h]
  ext a r
  obtain ⟨P, hP⟩ := every_number (Pi.single r 1)
  have := congrFun (fam P) a
  have e : (fun s : Fin n => 2 * ((Pi.single r (1 : GaussianInt) : Fin n → GaussianInt) s : ℂ)) = Pi.single r 2 := by
    funext s; by_cases h : s = r
    · subst h; simp
    · simp [h]
  rw [hP, e, mulVec_single, mulVec_single] at this
  simpa using this

/-! ### On the page -/

/-- with a blank book nothing is stopped, and lines of rings and movers do to the rings what a run does -/
theorem lines_go (w : Run (n + 1)) : ∀ P : Page n, P.book = ∅ → Minimal.run (Movers.mv (n + 1)) (w.map .hold) P = { P with ring := run w P.ring } := by
  induction w with
  | nil => exact fun P _ => rfl
  | cons s w ih =>
    intro P h
    have e : cross (Movers.mv (n + 1)) (.hold s) P = { P with ring := step (Movers.mv (n + 1)) s P.ring } := if_neg (by rw [h]; exact nothing_is_stopped _ _)
    rw [List.map_cons, run_cons, e]; exact ih _ h

/-- **every run of the rings that are read is done by lines of the page,** whatever the reference reads, and with nothing recorded -/
theorem lines_for (u : Run n) : ∃ w : Run (n + 1), ∀ x : Bits (n + 1), (fun a : Fin n => told (run w x 0) (run w x a.succ)) = run u fun a => told (x 0) (x a.succ) := by
  induction u with
  | nil => exact ⟨[], fun x => rfl⟩
  | cons s u ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ : ∃ v : Run (n + 1), ∀ x : Bits (n + 1), (fun a : Fin n => told (run v x 0) (run v x a.succ)) = step (Movers.mv n) s fun a => told (x 0) (x a.succ) := by
      rcases s with r | j
      · refine ⟨[.inl r.succ], fun x => funext fun a => ?_⟩
        show told (if (0 : Fin (n + 1)) = r.succ then turn (x 0) else x 0) (if a.succ = r.succ then turn (x a.succ) else x a.succ) = if a = r then turn _ else _
        rw [if_neg (Fin.succ_ne_zero r).symm]
        by_cases q : a = r
        · subst q; rw [if_pos rfl, if_pos rfl]; exact told_turn _ _
        · rw [if_neg q, if_neg fun e => q (Fin.succ_injective _ e)]
      · obtain ⟨θ, h1, h2⟩ := can_be_had (Movers.mv n)
        obtain ⟨v, hv⟩ := every_move_is_a_run (θ j)
        refine ⟨v, fun x => funext fun a => ?_⟩
        rw [hv]
        show told (x (θ j 0)) (x (θ j a.succ)) = _
        rw [show θ j 0 = 0 from h2 j, show θ j a.succ = (Movers.mv n j a).succ from h1 j a]; rfl
    exact ⟨v ++ w, fun x => by simp only [run_append]; rw [hw, hv]; rfl⟩

/-- how many turns bring a place to where both its outputs stand marked -/
def knocks : Place → ℕ
  | (true, true) => 0
  | (true, false) => 1
  | (false, false) => 2
  | (false, true) => 3
/-- **the test for a reading:** each ring turned so many times -/
def test (e : Reading n) : Run n := (List.finRange n).flatMap fun r => List.replicate (knocks (e r)) (.inl r)

theorem test_does (e x : Reading n) : run (test e) x = fun r => turn^[knocks (e r)] (x r) := by
  have rep : ∀ (r : Fin n) (k : ℕ) (x : Reading n), run (List.replicate k (.inl r)) x = Function.update x r (turn^[k] (x r)) := fun r k => by
    induction k with
    | zero => intro x; simp [run, steps]
    | succ k ih =>
      intro x
      rw [List.replicate_succ, show run (Sum.inl r :: List.replicate k (.inl r)) x = run (List.replicate k (.inl r)) (step (Movers.mv n) (.inl r) x) from rfl, ih, Function.iterate_succ_apply]
      funext a; by_cases h : a = r
      · subst h; simp [step]
      · simp [step, h]
  have go : ∀ (l : List (Fin n)), l.Nodup → ∀ x : Reading n, run (l.flatMap fun r => List.replicate (knocks (e r)) (.inl r)) x = fun r => if r ∈ l then turn^[knocks (e r)] (x r) else x r := fun l => by
    induction l with
    | nil => intro _ x; funext r; simp [run, steps]
    | cons a l ih =>
      intro h x
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons, run_append, rep, ih h2]
      funext r; by_cases q : r = a
      · subst q; simp [h1]
      · simp [q]
  rw [test, go _ (List.nodup_finRange n)]; funext r; simp

/-- every output, one after another -/
def outputs (n : ℕ) : List (Output n) := (List.finRange n).flatMap fun a => [(a, false), (a, true)]
omit [Movers] in
theorem mem_outputs (o : Output n) : o ∈ outputs n := by
  obtain ⟨a, b⟩ := o; rw [outputs, List.mem_flatMap]; exact ⟨a, List.mem_finRange a, by cases b <;> simp⟩

/-- **a whole trial on the page:** a run, the test, and every output tried for a record. The records it leaves are as many as the outputs that the two have alike -/
theorem a_whole_trial (e : Reading n) (u : Run n) : ∃ w : List (Line n (Movers.many (n + 1))), ∀ P : Page n, P.book = ∅ → (Minimal.run (Movers.mv (n + 1)) w P).book.card = alike e (run u P.reads) := by
  obtain ⟨w, hw⟩ := lines_for (u ++ test e)
  refine ⟨w.map .hold ++ (outputs n).map .record, fun P h => ?_⟩
  rw [Minimal.run_append, lines_go w P h]
  set Q : Page n := { P with ring := run w P.ring } with hQ
  have r : Q.reads = run (test e) (run u P.reads) := by rw [← run_append]; exact hw P.ring
  rw [(record_all (Movers.mv (n + 1)) (outputs n) Q).2, show Q.book = ∅ from h, Finset.empty_union]
  have all : (outputs n).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun o => List.mem_toFinset.2 (mem_outputs o)
  rw [all, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have one : ∀ p q : Place, (turn^[knocks p] q).1.toNat + (turn^[knocks p] q).2.toNat = (p.1 == q.1).toNat + (p.2 == q.2).toNat := by decide
  rw [← one, Fintype.sum_bool]
  simp only [Page.shows, r, test_does, side]
  generalize turn^[knocks (e a)] (run u P.reads a) = p
  obtain ⟨p1, p2⟩ := p; cases p1 <;> cases p2 <;> rfl

/-- how often an output stands marked in a family, less how often it does not -/
def count (F : Fam n) (o : Output n) : ℤ := (F.map fun x => if side o.2 (x o.1) then 1 else -1).sum

omit [Movers] in
theorem number_and_counts (F : Fam n) (a : Fin n) : num F a = (count F (a, false) : ℂ) + (count F (a, true) : ℂ) * I := by
  induction F with
  | nil => simp [num, count]
  | cons x F ih =>
    rw [show num (x :: F) = vec x + num F by simp [num], Pi.add_apply, ih]
    simp only [count, List.map_cons, List.sum_cons, vec, val, side]
    push_cast; split_ifs <;> simp_all <;> ring

omit [Movers] in
theorem told_by_counts (F F' : Fam n) : num F = num F' ↔ ∀ o, count F o = count F' o := by
  constructor
  · rintro h ⟨a, b⟩
    have := congrFun h a; rw [number_and_counts, number_and_counts] at this
    have h1 := congrArg re this; have h2 := congrArg im this
    simp at h1 h2; cases b
    · exact_mod_cast h1
    · exact_mod_cast h2
  · intro h; funext a; rw [number_and_counts, number_and_counts, h, h]

/-- **K1. What a score tells of a family** -/
structure K1 (n : ℕ) : Prop where
  /-- it is read off a bill. For any run and any test there are lines of the page that do the run, then the test, then try every output. From any page with a blank book they leave as many records as the two readings have outputs alike -/
  bill_is : ∀ (e : Reading n) (u : Run n), ∃ w : List (Line n (Movers.many (n + 1))), ∀ P : Page n, P.book = ∅ → (Minimal.run (Movers.mv (n + 1)) w P).book.card = alike e (run u P.reads)
  /-- the score of two families is the inner product of their numbers, halved -/
  score_is : ∀ E P : Fam n, (scores E nothing P : ℝ) = (star (num E) ⬝ᵥ num P).re / 2
  /-- it is the same whichever of the two is the test. On itself it is never less than nought, and nought only for the number nought -/
  either : ∀ E P : Fam n, scores E nothing P = scores P nothing E
  faithful : ∀ P : Fam n, 0 ≤ scores P nothing P ∧ (scores P nothing P = 0 ↔ num P = 0)
  /-- two families are told apart by some score exactly when their numbers differ, and so exactly when some output stands marked, on balance, more often in the one -/
  told : ∀ P P' : Fam n, ((∀ E, scores E nothing P = scores E nothing P') ↔ num P = num P') ∧ (num P = num P' ↔ ∀ o, count P o = count P' o)
  /-- and twice any whole Gaussian numbers are there -/
  there : ∀ z : Fin n → GaussianInt, ∃ P : Fam n, num P = fun r => 2 * (z r : ℂ)

theorem k1 (n : ℕ) : K1 n := by
  have score_is : ∀ E P : Fam n, (scores E nothing P : ℝ) = (star (num E) ⬝ᵥ num P).re / 2 := fun E P => by rw [scores_eq, mat_nothing, one_mulVec]
  refine ⟨a_whole_trial, score_is, fun E P => ?_, fun P => ?_, fun P P' => ⟨⟨fun h => tests_tell _ _ fun E => ?_, fun h E => ?_⟩, told_by_counts P P'⟩, every_number⟩
  · have : (scores E nothing P : ℝ) = scores P nothing E := by
      rw [score_is, score_is, ← conj_re (star (num P) ⬝ᵥ num E)]
      congr 2
      simp [dotProduct, map_sum, mul_comm]
    exact_mod_cast this
  · have h := score_is P P
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ scores P nothing P := by rw [h, size_nonneg]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) zero_le_two
      exact_mod_cast this
    · rw [← size_zero, ← Int.cast_eq_zero (α := ℝ), h]; constructor <;> intro h <;> linarith
  · have := congrArg (Int.cast (R := ℝ)) (h E); rw [score_is, score_is] at this; linarith
  · have : (scores E nothing P : ℝ) = scores E nothing P' := by rw [score_is, score_is, h]
    exact_mod_cast this

/-- what a score tells of a run, the first part of K2 -/
structure Runs (n : ℕ) : Prop where
  /-- a run acts on numbers by its matrix, and one after another multiply -/
  acts : ∀ (S : Merged n) (P : Fam n), num (after S P) = mat S *ᵥ num P
  in_turn : ∀ S V : Merged n, mat (andThen S V) = mat V * mat S
  /-- two runs, or runs merged, are told apart by some score exactly when their matrices differ -/
  told : ∀ S S' : Merged n, (∀ E P, scores E S P = scores E S' P) ↔ mat S = mat S'
  /-- runs added up with any real weights make every complex matrix, and nothing is lost but what every score reads as nought -/
  every_matrix : ∀ A : Matrix (Fin n) (Fin n) ℂ, ∃ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = A
  nothing_lost : ∀ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = 0 ↔ ∀ e x : Reading n, (c.sum fun u a => a * score e u x) = 0
  /-- and every run has a run back, to the last mark, whose matrix is the adjoint -/
  back : ∀ u : Run n, ∃ v : Run n, (∀ x, run v (run u x) = x ∧ run u (run v x) = x) ∧ mat1 v = (mat1 u)ᴴ

theorem runs (n : ℕ) : Runs n := by
  have tell : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (∀ e x : Reading n, (star (vec e) ⬝ᵥ A *ᵥ vec x).re = (star (vec e) ⬝ᵥ B *ᵥ vec x).re) → A = B := fun A B h => by
    refine mat_ext_vec A B fun x => tests_tell _ _ fun E => ?_
    induction E with
    | nil => simp [num]
    | cons e E ih => simp only [num, List.map_cons, List.sum_cons, star_add, add_dotProduct, add_re] at ih ⊢; rw [ih, h]
  have sums : ∀ (c : Run n →₀ ℝ) (e x : Reading n), (c.sum fun u a => a * (score e u x : ℝ)) = (star (vec e) ⬝ᵥ (c.sum fun u a => a • mat1 u) *ᵥ vec x).re / 2 := fun c e x => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), hf, hg, add_mulVec, dotProduct_add, add_re]; ring
    | single u a => rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), score_eq, smul_mulVec, dotProduct_smul, real_smul, re_ofReal_mul]; ring
  refine ⟨fun S P => num_after S P, mat_andThen, fun S S' => ⟨fun h => tell _ _ fun e x => ?_, fun h E P => ?_⟩, fun A => ?_, fun c => ⟨fun h e x => ?_, fun h => tell _ _ fun e x => ?_⟩, fun u => ?_⟩
  · have := congrArg (Int.cast (R := ℝ)) (h [e] [x])
    rw [scores_eq, scores_eq] at this; simp only [num, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  · have : (scores E S P : ℝ) = scores E S' P := by rw [scores_eq, scores_eq, h]
    exact_mod_cast this
  · let V : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℝ (Set.range mat1)
    have hS : ∀ S : Merged n, mat S ∈ V := fun S => by
      refine list_sum_mem fun M hM => ?_
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hM
      exact Submodule.subset_span ⟨u, rfl⟩
    have unit : ∀ r s (z : GaussianInt), single r s (z : ℂ) ∈ V := fun r s z => by
      obtain ⟨S, h⟩ := every_doubled (single r s z)
      have e : single r s (z : ℂ) = (1 / 2 : ℝ) • mat S := by
        rw [h]; ext a b; rw [Matrix.smul_apply, Matrix.smul_apply, map_apply, single_apply, single_apply]
        split <;> simp
      rw [e]; exact V.smul_mem _ (hS S)
    have hA : A ∈ V := by
      rw [matrix_eq_sum_single A]
      refine V.sum_mem fun r _ => V.sum_mem fun s _ => ?_
      have e : single r s (A r s) = (A r s).re • single r s (((1 : GaussianInt)) : ℂ) + (A r s).im • single r s (((⟨0, 1⟩ : GaussianInt)) : ℂ) := by
        ext a b; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, single_apply, single_apply, single_apply]
        split
        · simp [GaussianInt.toComplex_def, re_add_im]
        · simp
      rw [e]; exact V.add_mem (V.smul_mem _ (unit _ _ _)) (V.smul_mem _ (unit _ _ _))
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hA
    exact ⟨c, hc⟩
  · rw [sums, h]; simp
  · have := h e x; rw [sums] at this; simp only [zero_mulVec, dotProduct_zero, zero_re]; linarith
  · have inj : Function.Injective (run u) := fun x y h => vec_injective (by
      have := congrArg (fun z => (mat1 u)ᴴ *ᵥ vec z) h
      simpa only [vec_run, mulVec_mulVec, mat1_unitary, one_mulVec] using this)
    let σ : Equiv.Perm (Reading n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    let v : Run n := (List.replicate (orderOf σ - 1) u).flatten
    have hv : ∀ k x, run (List.replicate k u).flatten x = (σ ^ k) x := fun k => by
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [List.replicate_succ, List.flatten_cons, run_append, ih, pow_succ]; rfl
    have pos : 0 < orderOf σ := orderOf_pos σ
    have b1 : ∀ x, run v (run u x) = x := fun x => by
      rw [hv, show run u x = σ x from rfl, ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel pos, pow_orderOf_eq_one]; rfl
    have b2 : ∀ x, run u (run v x) = x := fun x => by
      rw [hv, show ∀ y, run u y = σ y from fun _ => rfl, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel pos, pow_orderOf_eq_one]; rfl
    refine ⟨v, fun x => ⟨b1 x, b2 x⟩, ?_⟩
    have e : mat1 v * mat1 u = 1 := mat_ext_vec _ _ fun x => by rw [← mulVec_mulVec, ← vec_run, ← vec_run, b1, one_mulVec]
    have e' : mat1 u * (mat1 u)ᴴ = 1 := mul_eq_one_comm.mp (mat1_unitary u)
    calc mat1 v = mat1 v * (mat1 u * (mat1 u)ᴴ) := by rw [e', Matrix.mul_one]
      _ = (mat1 u)ᴴ := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]

/-! ## 3. Shares -/

/-- **the share** of an event on a state: what its branches make of the state's families, each scored against itself, out of `N` times what the families score themselves -/
noncomputable def share (N : ℕ) (E : Event n) (F : State n) : ℝ := Simple.share (Movers.mv n) N E F
/-- a state that is not nothing -/
def Live (F : State n) : Prop := ∃ P ∈ F, num P ≠ 0
/-- a state as a matrix. What an event does to a matrix, and what it asks -/
def raw (F : State n) : Matrix (Fin n) (Fin n) ℂ := (F.map fun P => vecMulVec (num P) (star (num P))).sum
noncomputable def density (F : State n) : Matrix (Fin n) (Fin n) ℂ := (raw F).trace⁻¹ • raw F
def sweep (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => mat S * X * (mat S)ᴴ).sum
def weigh (E : Event n) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => (mat S)ᴴ * mat S).sum
noncomputable def act (N : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (N : ℂ)⁻¹ • sweep E X
noncomputable def asks (N : ℕ) (E : Event n) : Matrix (Fin n) (Fin n) ℂ := (N : ℂ)⁻¹ • weigh E

theorem trace_sweep (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) : (sweep E X).trace = (X * weigh E).trace := Simple.trace_sweep _ E X
omit [Movers] in
theorem raw_pos (F : State n) : (raw F).PosSemidef := Simple.raw_pos F
theorem share_eq (N : ℕ) (E : Event n) {F : State n} (_ : Live F) : ((share N E F : ℝ) : ℂ) = (density F * asks N E).trace := Simple.share_is _ N E F
theorem share_is (N : ℕ) (E : Event n) {F : State n} (h : Live F) : share N E F = (density F * asks N E).trace.re := by rw [← share_eq N E h, ofReal_re]

theorem live_pos {F : State n} (h : Live F) : ∃ t : ℝ, 0 < t ∧ (raw F).trace = t := by
  obtain ⟨P, hP, h0⟩ := h
  have size : ∀ P : Fam n, (vecMulVec (num P) (star (num P))).trace.re = ∑ r, normSq (num P r) := fun P => by rw [trace_vecMulVec, dotProduct_comm, size_nonneg]
  have some : ∀ F : State n, P ∈ F → ∑ r, normSq (num P r) ≤ (raw F).trace.re := fun F => by
    induction F with
    | nil => intro h; simp at h
    | cons Q F ih =>
      intro h
      rw [show raw (Q :: F) = vecMulVec (num Q) (star (num Q)) + raw F from rfl, trace_add, add_re, size]
      have p1 : 0 ≤ ∑ r, normSq (num Q r) := Finset.sum_nonneg fun _ _ => normSq_nonneg _
      have p2 : 0 ≤ (raw F).trace.re := (Complex.le_def.mp (raw_pos F).trace_nonneg).1
      rcases List.mem_cons.mp h with rfl | h
      · linarith
      · linarith [ih h]
  refine ⟨(raw F).trace.re, lt_of_lt_of_le ?_ (some F hP), (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (raw_pos F).trace_nonneg)).symm ▸ by simp⟩
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => normSq_nonneg _) fun h => h0 ?_
  rw [← size_zero, size_nonneg, ← h]

theorem share_act (N : ℕ) (E : Event n) (F : State n) : (act N E (density F)).trace = (density F * asks N E).trace := by
  rw [act, trace_smul, trace_sweep, asks, Matrix.mul_smul, trace_smul]

theorem density_is {F : State n} (h : Live F) : (density F).PosSemidef ∧ (density F).trace = 1 := by
  obtain ⟨t, p, ht⟩ := live_pos h
  refine ⟨?_, ?_⟩
  · rw [density, ht, ← ofReal_inv]; exact (raw_pos F).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr p.le))
  · rw [density, trace_smul, smul_eq_mul, inv_mul_cancel₀]; rw [ht]; exact_mod_cast p.ne'

theorem raw_after (S : Merged n) (F : State n) : raw (F.map (after S)) = mat S * raw F * (mat S)ᴴ := by
  induction F with
  | nil => simp [raw]
  | cons P F ih =>
    rw [List.map_cons, show raw (after S P :: F.map (after S)) = vecMulVec (num (after S P)) (star (num (after S P))) + raw (F.map (after S)) from rfl, ih, num_after,
      show raw (P :: F) = vecMulVec (num P) (star (num P)) + raw F from rfl, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

theorem asks_nothing : asks 1 [nothing] = (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [asks, weigh, mat_nothing]

theorem nat_inv_pos (N : ℕ) : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by rw [show ((N : ℂ)⁻¹) = ((N : ℝ)⁻¹ : ℝ) by push_cast; rfl]; exact Complex.zero_le_real.mpr (by positivity)

theorem act_pos (N : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) (h : X.PosSemidef) : (act N E X).PosSemidef := by
  refine PosSemidef.smul ?_ (nat_inv_pos N)
  unfold sweep
  induction E with
  | nil => exact PosSemidef.zero
  | cons S E ih => exact (h.mul_mul_conjTranspose_same (mat S)).add ih

theorem asks_pos (N : ℕ) (E : Event n) : (asks N E).PosSemidef := by
  refine PosSemidef.smul ?_ (nat_inv_pos N)
  unfold weigh
  induction E with
  | nil => exact PosSemidef.zero
  | cons S E ih => exact (posSemidef_conjTranspose_mul_self (mat S)).add ih

/-- a form that no family reads below nought is positive -/
theorem form_tells (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (h : ∀ P : Fam n, 0 ≤ (star (num P) ⬝ᵥ M *ᵥ num P).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have cont : Continuous fun y : Fin n → ℂ => (star y ⬝ᵥ M *ᵥ y).re := by fun_prop
  have lim : Tendsto (fun D : ℕ => fun r => (cut D (x r) : ℂ) / D) atTop (𝓝 x) := tendsto_pi_nhds.mpr fun r => cut_near (x r)
  have nn : 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
    refine ge_of_tendsto ((cont.tendsto x).comp lim) (Eventually.of_forall fun D => ?_)
    obtain ⟨P, hP⟩ := every_number fun r => cut D (x r)
    have e : (fun r => (cut D (x r) : ℂ) / D) = (((2 * D : ℝ)⁻¹ : ℝ) : ℂ) • num P := by
      rw [hP]; funext r; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rw [mul_inv]; ring
    have h1 := h P
    show 0 ≤ (star (fun r => (cut D (x r) : ℂ) / D) ⬝ᵥ M *ᵥ fun r => (cut D (x r) : ℂ) / D).re
    rw [e, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, star_def, conj_ofReal, ← ofReal_mul, re_ofReal_mul]
    exact mul_nonneg (mul_self_nonneg _) h1
  have im0 : (star x ⬝ᵥ M *ᵥ x).im = 0 := hM.im_star_dotProduct_mulVec_self x
  exact Complex.le_def.mpr ⟨by simpa using nn, by simpa using im0.symm⟩

theorem single_state (N : ℕ) (E : Event n) (P : Fam n) (h : num P ≠ 0) :
    (star (num P) ⬝ᵥ (1 - asks N E) *ᵥ num P).re = (star (num P) ⬝ᵥ num P).re * (1 - share N E [P]) := by
  have live : Live [P] := ⟨P, by simp, h⟩
  have r : raw [P] = vecMulVec (num P) (star (num P)) := by simp [raw]
  have p : (star (num P) ⬝ᵥ num P).re ≠ 0 := fun h0 => h ((size_zero _).mp h0)
  have t : (raw [P]).trace = ((star (num P) ⬝ᵥ num P).re : ℂ) := by
    rw [r, trace_vecMulVec, dotProduct_comm]
    exact Complex.ext (by simp) (by simp [dotProduct, mul_comm])
  have e : share N E [P] = ((star (num P) ⬝ᵥ num P).re)⁻¹ * (star (num P) ⬝ᵥ asks N E *ᵥ num P).re := by
    rw [share_is N E live, density, Matrix.smul_mul, trace_smul, t, ← ofReal_inv, smul_eq_mul, re_ofReal_mul, r, vecMulVec_mul, trace_vecMulVec, dotProduct_comm (num P) (star (num P) ᵥ* _), ← dotProduct_mulVec]
  rw [e, sub_mulVec, one_mulVec, dotProduct_sub, sub_re]; field_simp

/-- K2's own share: a family is asked by `S` beside `L` times nothing and tested by itself, out of what twice `L` times nothing is paid -/
noncomputable def oneShare (L : ℕ) (S : Merged n) (P : Fam n) : ℝ := scores P (List.replicate L [] ++ S) P / scores P (List.replicate L [] ++ List.replicate L []) P

/-- the same as an event: each run merged with nothing makes a branch, and what is wanting to `L` is made up with nothing -/
def asEvent (L : ℕ) (S : Merged n) : Event n := (S.map fun u => [[], u]) ++ List.replicate (2 * (L - S.length)) [[]]

theorem mat_nothings (L : ℕ) : mat (List.replicate L ([] : Run n)) = (L : ℂ) • 1 := by
  rw [mat, List.map_replicate, List.sum_replicate, mat1_nil]; ext a b; simp

theorem weigh_append (E E' : Event n) : weigh (E ++ E') = weigh E + weigh E' := by simp [weigh]

theorem weigh_asEvent (L : ℕ) (S : Merged n) (h : S.length ≤ L) : weigh (asEvent L S) = (2 * L : ℂ) • 1 + (mat S + (mat S)ᴴ) := by
  have one : ∀ S : Merged n, weigh (S.map fun u => [[], u]) = (2 * S.length : ℂ) • 1 + (mat S + (mat S)ᴴ) := fun S => by
    induction S with
    | nil => simp [weigh, mat]
    | cons u S ih =>
      have e : mat [([] : Run n), u] = 1 + mat1 u := by simp [mat, mat1_nil]
      rw [List.map_cons, show weigh ([[], u] :: S.map fun u => [[], u]) = (mat [[], u])ᴴ * mat [[], u] + weigh (S.map fun u => [[], u]) from rfl, ih, e, conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_one, mat1_unitary, show mat (u :: S) = mat1 u + mat S by simp [mat], conjTranspose_add, List.length_cons]
      push_cast; rw [mul_add, add_smul, mul_one, two_smul]; abel
  have rest : ∀ j : ℕ, weigh (List.replicate j ([[]] : Merged n)) = (j : ℂ) • 1 := fun j => by
    rw [weigh, List.map_replicate, List.sum_replicate, show mat ([[]] : Merged n) = 1 from mat_nothing]; ext a b; simp
  rw [asEvent, weigh_append, one, rest, add_right_comm, ← add_smul]
  congr 2; push_cast [Nat.cast_sub h]; ring

theorem share_single (N : ℕ) (E : Event n) (P : Fam n) (h : num P ≠ 0) : share N E [P] = (star (num P) ⬝ᵥ asks N E *ᵥ num P).re / (star (num P) ⬝ᵥ num P).re := by
  have p : (star (num P) ⬝ᵥ num P).re ≠ 0 := fun h0 => h ((size_zero _).mp h0)
  have := single_state N E P h
  rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re] at this
  field_simp; linarith

theorem re_adjoint (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : (star v ⬝ᵥ Mᴴ *ᵥ v).re = (star v ⬝ᵥ M *ᵥ v).re := by
  rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct, star_def, conj_re]

/-- **there is one kind of share.** K2's is the share of an event, whose branches are the runs, each merged with nothing -/
theorem one_kind_of_share (L : ℕ) (S : Merged n) (P : Fam n) (hL : 1 ≤ L) (h : S.length ≤ L) (hP : num P ≠ 0) : oneShare L S P = share (4 * L) (asEvent L S) [P] := by
  have p : (star (num P) ⬝ᵥ num P).re ≠ 0 := fun h0 => hP ((size_zero _).mp h0)
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have a : ((scores P (List.replicate L [] ++ S) P : ℤ) : ℝ) = (L * (star (num P) ⬝ᵥ num P).re + (star (num P) ⬝ᵥ mat S *ᵥ num P).re) / 2 := by
    rw [scores_eq, mat_append, mat_nothings, add_mulVec, dotProduct_add, add_re, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_natCast, re_ofReal_mul]
  have b : ((scores P (List.replicate L [] ++ List.replicate L []) P : ℤ) : ℝ) = L * (star (num P) ⬝ᵥ num P).re := by
    rw [scores_eq, mat_append, mat_nothings, add_mulVec, dotProduct_add, add_re, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_natCast, re_ofReal_mul]; ring
  have c : (star (num P) ⬝ᵥ asks (4 * L) (asEvent L S) *ᵥ num P).re = (2 * L * (star (num P) ⬝ᵥ num P).re + 2 * (star (num P) ⬝ᵥ mat S *ᵥ num P).re) / (4 * L) := by
    rw [asks, weigh_asEvent L S h, smul_mulVec, dotProduct_smul, smul_eq_mul, show (((4 * L : ℕ) : ℂ))⁻¹ = ((4 * L : ℝ)⁻¹ : ℝ) by push_cast; rfl, re_ofReal_mul, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, add_re, add_re,
      re_adjoint, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, show (2 * L : ℂ) = ((2 * L : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    field_simp; ring
  rw [oneShare, a, b, share_single _ _ _ hP, c]; field_simp; ring

/-- it is a share of whole bills: do each run, do the test, and count what is recorded -/
theorem share_of_bills (S : Merged n) (x : Reading n) : oneShare S.length S [x] = (S.map fun u => (alike x (run u x) : ℝ)).sum / (S.length * (2 * n)) := by
  have one : ∀ T : Merged n, ((scores [x] T [x] : ℤ) : ℝ) = (T.map fun u => (alike x (run u x) : ℝ)).sum - T.length * n := fun T => by
    induction T with
    | nil => simp [scores]
    | cons u T ih =>
      simp only [scores, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons] at ih ⊢
      push_cast at ih ⊢; rw [ih, score]; push_cast; ring
  have full : (alike x (run ([] : Run n) x) : ℝ) = 2 * n := by
    rw [show run ([] : Run n) x = x from rfl]; simp [alike]; ring
  have app : ∀ T T' : Merged n, scores [x] (T ++ T') [x] = scores [x] T [x] + scores [x] T' [x] := fun T T' => by simp [scores]
  have nothings : ∀ L : ℕ, ((scores [x] (List.replicate L []) [x] : ℤ) : ℝ) = L * n := fun L => by
    rw [one, List.map_replicate, List.sum_replicate, full, List.length_replicate]; simp; ring
  rw [oneShare, app, app]; push_cast; rw [nothings, one]
  congr 1 <;> ring

/-- the effect that one run asks, and they span every self-adjoint matrix -/
theorem effect_is (u : Run n) : asks 4 (asEvent 1 [u]) = (1 / 4 : ℂ) • ((2 : ℂ) • 1 + (mat1 u + (mat1 u)ᴴ)) := by
  rw [asks, weigh_asEvent 1 [u] (by simp), mat_single]; norm_num

theorem effects_span (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = A) : A ∈ Submodule.span ℝ (Set.range fun u : Run n => asks 4 (asEvent 1 [u])) := by
  let V := Submodule.span ℝ (Set.range fun u : Run n => asks 4 (asEvent 1 [u]))
  have eff : ∀ u : Run n, asks 4 (asEvent 1 [u]) ∈ V := fun u => Submodule.subset_span ⟨u, rfl⟩
  have half : ∀ u : Run n, mat1 u + (mat1 u)ᴴ ∈ V := fun u => by
    have e : mat1 u + (mat1 u)ᴴ = (4 : ℝ) • asks 4 (asEvent 1 [u]) - (2 : ℝ) • asks 4 (asEvent 1 [([] : Run n)]) := by
      rw [effect_is, effect_is, mat1_nil, conjTranspose_one]; ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, real_smul, smul_eq_mul]; push_cast; ring
    rw [e]; exact V.sub_mem (V.smul_mem _ (eff u)) (V.smul_mem _ (eff []))
  obtain ⟨c, hc⟩ := (runs n).every_matrix A
  have e : A = (1 / 2 : ℝ) • c.sum fun u a => a • (mat1 u + (mat1 u)ᴴ) := by
    have : (c.sum fun u a => a • (mat1 u)ᴴ) = Aᴴ := by
      rw [← hc, Finsupp.sum, Finsupp.sum, conjTranspose_sum]; exact Finset.sum_congr rfl fun u _ => by rw [conjTranspose_smul, star_trivial]
    simp only [smul_add]; rw [Finsupp.sum_add, hc, this, hA, ← two_smul ℝ A, smul_smul]; norm_num
  rw [e]; exact V.smul_mem _ (V.sum_mem fun u _ => V.smul_mem _ (half u))

/-- two runs scored alike have one future -/
theorem one_future (u v : Run n) : (∀ e x : Reading n, score e u x = score e v x) ↔ ∀ x, run u x = run v x := by
  constructor
  · intro h x
    have e : mat1 u = mat1 v := by
      have := ((runs n).nothing_lost (Finsupp.single u 1 - Finsupp.single v 1)).mpr fun e x => by
        rw [Finsupp.sum_sub_index (by intros; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), h]; ring
      rw [Finsupp.sum_sub_index (by intros; rw [sub_smul]), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul] at this
      exact sub_eq_zero.mp this
    exact vec_injective (by rw [vec_run, vec_run, e])
  · intro h e x; rw [score, score, h]

/-- two families score alike, each tested by itself, exactly when one turn takes the one number to the other -/
theorem one_turn_unseen (P P' : Fam n) : (∀ S : Merged n, scores P S P = scores P' S P') ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ num P' = u • num P := by
  constructor
  · intro h
    have key : ∀ a b, num P b * star (num P a) = num P' b * star (num P' a) := fun a b => by
      have one : ∀ z : GaussianInt, ((star (num P a) * ((z : ℂ) * num P b)).re = (star (num P' a) * ((z : ℂ) * num P' b)).re) := fun z => by
        obtain ⟨S, hS⟩ := every_doubled (single a b z)
        have := congrArg (Int.cast (R := ℝ)) (h S)
        have e : ∀ v : Fin n → ℂ, star v ⬝ᵥ mat S *ᵥ v = 2 * (star (v a) * ((z : ℂ) * v b)) := fun v => by
          rw [hS, smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
          simp [dotProduct, mulVec, single_apply, apply_ite, ite_and, Finset.sum_ite_eq]
        rw [scores_eq, scores_eq, e, e] at this
        simp only [mul_re (2 : ℂ), re_ofNat, im_ofNat, zero_mul, sub_zero] at this; linarith
      have r := one 1; have i := one ⟨0, 1⟩
      apply Complex.ext
      · simp at r ⊢; linarith
      · simp [GaussianInt.toComplex_def] at i ⊢; linarith
    by_cases h0 : num P = 0
    · refine ⟨1, by simp, ?_⟩
      rw [one_smul, h0]; funext a
      have := key a a; rw [h0] at this; simpa using this.symm
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp h0
      have ha : num P a ≠ 0 := ha
      have n2 : normSq (num P' a) = normSq (num P a) := by
        have := key a a; simp only [star_def, mul_conj] at this; exact_mod_cast this.symm
      have ha' : num P' a ≠ 0 := fun h => ha (normSq_eq_zero.mp (by rw [← n2, h, map_zero]))
      refine ⟨num P' a / num P a, ?_, ?_⟩
      · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr ha)]
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at n2; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp n2
      · funext b
        have k1 := key a b; have k2 := key a a
        have hs : star (num P' a) ≠ 0 := star_ne_zero.mpr ha'
        rw [Pi.smul_apply, smul_eq_mul]
        refine mul_right_cancel₀ hs ?_
        rw [← k1, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff ha]; linear_combination (num P b) * k2
  · rintro ⟨u, hu, h⟩ S
    have hu2 : star u * u = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, hu]; simp
    have : ((scores P S P : ℤ) : ℝ) = scores P' S P' := by
      rw [scores_eq, scores_eq, h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, hu2, one_smul]
    exact_mod_cast this

/-- any reading is reached from any other by a run -/
theorem reached (x y : Reading n) : ∃ u : Run n, run u x = y := by
  have full : ∀ x : Reading n, run (test x) x = fun _ => (true, true) := fun x => by
    rw [test_does]; funext r; exact (by decide : ∀ p : Place, turn^[knocks p] p = (true, true)) (x r)
  obtain ⟨v, hv, -⟩ := (runs n).back (test y)
  exact ⟨test x ++ v, by rw [run_append, full, ← full y, (hv y).1]⟩

/-- families come as near as asked to any numbers -/
theorem numbers_near (x : Fin n → ℂ) (δ : ℝ) (hδ : 0 < δ) : ∃ (P : Fam n) (L : ℕ), 1 ≤ L ∧ ∀ r, ‖num P r / L - x r‖ < δ := by
  have ev : ∀ᶠ D : ℕ in atTop, ∀ r, ‖(cut D (x r) : ℂ) / D - x r‖ < δ := eventually_all.mpr fun r => by
    have := ((cut_near (x r)).sub_const (x r)).norm
    rw [sub_self, norm_zero] at this; exact this.eventually_lt tendsto_const_nhds hδ
  obtain ⟨D, h, hD⟩ := (ev.and (eventually_ge_atTop 1)).exists
  obtain ⟨P, hP⟩ := every_number fun r => cut D (x r)
  exact ⟨P, 2 * D, by omega, fun r => by rw [hP]; push_cast; rw [mul_div_mul_left _ _ two_ne_zero]; exact h r⟩

theorem span_numbers (n : ℕ) : Submodule.span ℝ (Set.range (num (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro v -
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun r _ => ?_
  have unit : ∀ z : GaussianInt, Pi.single r (z : ℂ) ∈ Submodule.span ℝ (Set.range (num (n := n))) := fun z => by
    obtain ⟨P, hP⟩ := every_number (Pi.single r z : Fin n → GaussianInt)
    have e : (Pi.single r (z : ℂ) : Fin n → ℂ) = (1 / 2 : ℝ) • num P := by
      rw [hP]; funext a; by_cases h : a = r
      · subst h; simp
      · simp [h]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  have e : (Pi.single r (v r) : Fin n → ℂ) = (v r).re • (Pi.single r (((1 : GaussianInt)) : ℂ) : Fin n → ℂ) + (v r).im • (Pi.single r (((⟨0, 1⟩ : GaussianInt)) : ℂ) : Fin n → ℂ) := by
    funext a; by_cases h : a = r
    · subst h; simp [GaussianInt.toComplex_def, re_add_im]
    · simp [h]
  rw [e]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (unit _)) (Submodule.smul_mem _ _ (unit _))

theorem span_runs (n : ℕ) : Submodule.span ℝ (Set.range (mat1 (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro A -
  obtain ⟨c, hc⟩ := (runs n).every_matrix A
  rw [← hc]; exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

/-- the scores are read off numbers and matrices by one form and no other -/
theorem one_form (f g : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (h : ∀ (E P : Fam n) (u : Run n), f (num E) (num P) (mat1 u) = scores E [u] P) (h' : ∀ (E P : Fam n) (u : Run n), g (num E) (num P) (mat1 u) = scores E [u] P) : f = g :=
  LinearMap.ext_on (span_numbers n) (by
    rintro _ ⟨E, rfl⟩
    exact LinearMap.ext_on (span_numbers n) (by
      rintro _ ⟨P, rfl⟩
      exact LinearMap.ext_on (span_runs n) (by rintro _ ⟨u, rfl⟩; exact (h E P u).trans (h' E P u).symm)))

/-- **K2. What a score tells of a run** -/
structure K2 (n : ℕ) : Prop extends Runs n where
  /-- on the page a run draws nothing: lines do it, and from a blank book they leave a blank book -/
  draws_nothing : ∀ u : Run n, ∃ w : Run (n + 1), ∀ P : Page n, P.book = ∅ →
    (Minimal.run (Movers.mv (n + 1)) (w.map .hold) P).reads = run u P.reads ∧ (Minimal.run (Movers.mv (n + 1)) (w.map .hold) P).book = ∅
  /-- any reading is reached from any other by a run, and families come as near as asked to any numbers -/
  reached : ∀ x y : Reading n, ∃ u : Run n, run u x = y
  near : ∀ (x : Fin n → ℂ) (δ : ℝ), 0 < δ → ∃ (P : Fam n) (L : ℕ), 1 ≤ L ∧ ∀ r, ‖num P r / L - x r‖ < δ
  /-- two runs scored alike have one future: they do the same to every reading -/
  one_future : ∀ u v : Run n, (∀ e x : Reading n, score e u x = score e v x) ↔ ∀ x, run u x = run v x
  /-- scores are read off numbers and matrices by one form and no other -/
  one_form : ∀ f g : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
    (∀ (E P : Fam n) (u : Run n), f (num E) (num P) (mat1 u) = scores E [u] P) → (∀ (E P : Fam n) (u : Run n), g (num E) (num P) (mat1 u) = scores E [u] P) → f = g
  /-- two families score alike, each tested by itself, exactly when one turn takes the one number to the other -/
  one_turn_unseen : ∀ P P' : Fam n, (∀ S : Merged n, scores P S P = scores P' S P') ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ num P' = u • num P
  /-- a family's own share is a share of whole bills, and it is the share of an event -/
  share_is_of_bills : ∀ (S : Merged n) (x : Reading n), oneShare S.length S [x] = (S.map fun u => (alike x (run u x) : ℝ)).sum / (S.length * (2 * n))
  one_kind_of_share : ∀ (L : ℕ) (S : Merged n) (P : Fam n), 1 ≤ L → S.length ≤ L → num P ≠ 0 → oneShare L S P = share (4 * L) (asEvent L S) [P]
  /-- what single runs ask spans every self-adjoint matrix -/
  effects_span : ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun u : Run n => asks 4 (asEvent 1 [u]))

theorem k2 (n : ℕ) : K2 n where
  toRuns := runs n
  draws_nothing u := by
    obtain ⟨w, hw⟩ := lines_for u
    exact ⟨w, fun P h => by rw [lines_go w P h]; exact ⟨hw P.ring, h⟩⟩
  reached := reached
  near := numbers_near
  one_future := one_future
  one_form := one_form
  one_turn_unseen := one_turn_unseen
  share_is_of_bills := share_of_bills
  one_kind_of_share := one_kind_of_share
  effects_span := effects_span

/-! ## 4. K3, the turn -/

/-- **the knock:** every ring that is read turned once -/
def knock (n : ℕ) : Run n := (List.finRange n).map .inl

/-- how far a ring's two outputs stand marked in a family, more often than not -/
def tilt (r : Fin n) (P : Fam n) : ℤ := (P.map fun x => ((x r).1.toNat + (x r).2.toNat : ℤ) - 1).sum

/-- one ring turned by `z`, the others let be -/
def turnOne (r : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := diagonal (Function.update 1 r z)

/-- the turns there are: runs merged that come to `L` times a turn -/
def Turn (z : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ‖z‖ = 1 ∧ ∃ (S : Merged n) (L : ℕ), 1 ≤ L ∧ mat S = (L : ℂ) • M

/-- the turn, the first part of K3 -/
structure TheTurn (n : ℕ) : Prop where
  /-- the knock is `i`. Done twice it turns every mark over, and it goes with every run, on the page itself -/
  knock_is : mat1 (knock n) = I • 1
  twice : ∀ x : Reading n, run (knock n) (run (knock n) x) = fun r => (!(x r).1, !(x r).2)
  goes_with_all : ∀ (u : Run n) (x : Reading n), run u (run (knock n) x) = run (knock n) (run u x)
  /-- a ring's number is told by two counts, one before a knock and one after -/
  two_counts : ∀ (r : Fin n) (P P' : Fam n), num P r = num P' r ↔ tilt r P = tilt r P' ∧ tilt r (after [knock n] P) = tilt r (after [knock n] P')
  /-- and the count after a knock is the rate at which the count goes when the ring is turned -/
  rate : ∀ (r : Fin n) (P : Fam n), (tilt r P : ℝ) = (star (1 + I) * num P r).re / 2 ∧
    HasDerivAt (fun t : ℝ => (star (1 + I) * (exp (t * I) * num P r)).re / 2) (tilt r (after [knock n] P)) 0
  /-- **the turns come as near as asked to the whole circle,** for all rings together, and for one ring alone -/
  circle : closure {z : ℂ | Turn z (z • (1 : Matrix (Fin n) (Fin n) ℂ))} = Metric.sphere 0 1
  circle_one : ∀ r : Fin n, closure {z : ℂ | Turn z (turnOne r z)} = Metric.sphere 0 1
  /-- no share sees all rings turned together. Some share sees one ring turned alone beside another -/
  unseen : ∀ (z : ℂ) (S : Merged n) (L : ℕ), 1 ≤ L → ‖z‖ = 1 → mat S = (L : ℂ) • z • 1 → ∀ (N : ℕ) (E : Event n) (F : State n), Live F → share N E (F.map (after S)) = share N E F
  seen : ∀ (r a : Fin n), r ≠ a → ∀ (z : ℂ) (S : Merged n) (L : ℕ), 1 ≤ L → ‖z‖ = 1 → z ≠ 1 → mat S = (L : ℂ) • turnOne r z →
    ∃ (E : Event n) (F : State n), Live F ∧ share 1 E (F.map (after S)) ≠ share 1 E F

theorem mat1_test (e : Reading n) : mat1 (test e) = diagonal fun r => I ^ knocks (e r) :=
  mat_ext_vec _ _ fun x => by rw [← vec_run, test_does]; funext r; rw [mulVec_diagonal, vec, val_ons]; rfl

theorem mat1_knock : mat1 (knock n) = I • 1 := by
  have : knock n = test fun _ => (true, false) := by simp [knock, test, knocks, List.map_eq_flatMap]
  rw [this, mat1_test]; simp [knocks, smul_one_eq_diagonal]

theorem tilt_is (r : Fin n) (P : Fam n) : (tilt r P : ℝ) = (star (1 + I) * num P r).re / 2 := by
  induction P with
  | nil => simp [tilt, num]
  | cons x P ih =>
    simp only [tilt, num, List.map_cons, List.sum_cons, Pi.add_apply, mul_add, add_re] at ih ⊢
    rw [Int.cast_add, ih, vec]
    rcases x r with ⟨a, b⟩; cases a <;> cases b <;> simp [val] <;> ring

/-- the turns there are come near to every one -/
theorem turns_near (M : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ g : GaussianInt, g ≠ 0 → ∃ G : Matrix (Fin n) (Fin n) GaussianInt, G.map GaussianInt.toComplex = (normSq (g : ℂ) : ℂ) • M ((g : ℂ) ^ 2 / normSq (g : ℂ))) :
    closure {z : ℂ | Turn z (M z)} = Metric.sphere 0 1 := by
  refine subset_antisymm (closure_minimal (fun z h => by simpa using h.1) Metric.isClosed_sphere) fun w hw => ?_
  have hw : ‖w‖ = 1 := by simpa using hw
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 2 = w := ⟨exp ((w.arg / 2 : ℝ) * I), by
    rw [← exp_nat_mul]; conv_rhs => rw [← norm_mul_exp_arg_mul_I w, hw]
    push_cast; rw [one_mul]; congr 1; ring⟩
  have nv : ‖v‖ = 1 := by have := congrArg norm hv; rw [norm_pow, hw] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp this
  have sv : (normSq v : ℂ) = 1 := by rw [normSq_eq_norm_sq, nv]; simp
  have lim := cut_near v
  have lim2 : Tendsto (fun D : ℕ => ((cut D v : ℂ) / D) ^ 2 / (normSq ((cut D v : ℂ) / D) : ℂ)) atTop (𝓝 w) := by
    have a := (lim.pow 2).div ((continuous_ofReal.tendsto _).comp ((continuous_normSq.tendsto v).comp lim)) (by rw [sv]; exact one_ne_zero)
    rw [sv, div_one, hv] at a; exact a
  refine mem_closure_of_tendsto lim2 ?_
  have ne : ∀ᶠ D : ℕ in atTop, (cut D v : ℂ) / D ≠ 0 := lim.eventually_ne (fun h => by rw [h] at nv; simp at nv)
  filter_upwards [ne] with D hD
  have hc : (cut D v : ℂ) ≠ 0 := fun h => hD (by rw [h, zero_div])
  have hD0 : (D : ℂ) ≠ 0 := fun h => hD (by rw [h, div_zero])
  have hg : cut D v ≠ 0 := fun h => hc (by rw [h]; simp)
  have np : (normSq (cut D v : ℂ) : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.mpr hc).ne'
  have e : ((cut D v : ℂ) / D) ^ 2 / (normSq ((cut D v : ℂ) / D) : ℂ) = (cut D v : ℂ) ^ 2 / normSq (cut D v : ℂ) := by
    rw [normSq_div]; push_cast; rw [show (normSq (D : ℂ) : ℂ) = (D : ℂ) ^ 2 by rw [normSq_natCast]; push_cast; ring]; field_simp
  rw [e]
  obtain ⟨G, hG⟩ := hM _ hg
  obtain ⟨S, hS⟩ := every_doubled G
  have nn : ((cut D v).norm.natAbs : ℂ) = (normSq (cut D v : ℂ) : ℂ) := by
    rw [← GaussianInt.intCast_real_norm]
    have := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg (cut D v))
    rw [← Int.cast_natCast, this]; norm_cast
  refine ⟨?_, S, 2 * (cut D v).norm.natAbs, ?_, ?_⟩
  · rw [norm_div, norm_pow, normSq_eq_norm_sq, norm_real, norm_pow, norm_norm, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]
  · have : (cut D v).norm.natAbs ≠ 0 := fun h => np (by rw [← nn, h]; simp)
    omega
  · rw [hS, hG, smul_smul]; push_cast; rw [nn]

theorem knocked (x : Reading n) : run (knock n) x = fun r => turn (x r) := vec_injective (by
    rw [vec_run, mat1_knock]; funext r; simp [vec, val_on, smul_mulVec])

theorem the_turn (n : ℕ) : TheTurn n := by
  have after_tilt : ∀ (r : Fin n) (P : Fam n), (tilt r (after [knock n] P) : ℝ) = (star (1 + I) * (I * num P r)).re / 2 := fun r P => by
    rw [tilt_is, num_after, mat_single, mat1_knock]; simp [smul_mulVec]
  refine ⟨mat1_knock, fun x => ?_, fun u x => ?_, fun r P P' => ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩, fun r P => ⟨tilt_is r P, ?_⟩, ?_, fun r => ?_, fun z S L hL hz hS N E F hF => ?_, ?_⟩
  · rw [knocked, knocked]; rfl
  · refine vec_injective ?_
    rw [vec_run, vec_run, vec_run, vec_run, mat1_knock, mulVec_mulVec, mulVec_mulVec]; simp
  · have a : (tilt r P : ℝ) = tilt r P' := by rw [tilt_is, tilt_is, h]
    have b : (tilt r (after [knock n] P) : ℝ) = tilt r (after [knock n] P') := by rw [after_tilt, after_tilt, h]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · have a := congrArg (Int.cast (R := ℝ)) h1; have b := congrArg (Int.cast (R := ℝ)) h2
    rw [tilt_is, tilt_is] at a; rw [after_tilt, after_tilt] at b
    simp at a b
    apply Complex.ext <;> linarith
  · have h : HasDerivAt (fun t : ℝ => star (1 + I) * (exp (t * I) * num P r)) (star (1 + I) * (I * num P r)) 0 := by
      have e := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
      have := (e.mul_const (num P r)).const_mul (star (1 + I))
      simpa using this
    rw [after_tilt]
    exact ((reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)).div_const 2
  · refine turns_near (fun z => z • 1) fun g hg => ⟨g ^ 2 • 1, ?_⟩
    have : (normSq (g : ℂ) : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.mpr (fun h => hg (GaussianInt.toComplex_eq_zero.mp h))).ne'
    rw [smul_smul, mul_div_cancel₀ _ this]
    ext a b; by_cases h : a = b <;> simp [h]
  · refine turns_near (turnOne r) fun g hg => ⟨diagonal (Function.update (fun _ => g * star g) r (g ^ 2)), ?_⟩
    have : (normSq (g : ℂ) : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.mpr (fun h => hg (GaussianInt.toComplex_eq_zero.mp h))).ne'
    rw [diagonal_map (by simp), turnOne, ← diagonal_smul]; congr 1; funext a
    by_cases h : a = r
    · subst h; simp [mul_div_cancel₀ _ this]
    · simp [h, mul_conj]
  · have hz2 : z * star z = 1 := by rw [star_def, mul_conj, normSq_eq_norm_sq, hz]; simp
    have e : raw (F.map (after S)) = ((L : ℂ) ^ 2) • raw F := by
      rw [raw_after, hS]; simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, star_mul', star_natCast]
      congr 1; linear_combination (L : ℂ) ^ 2 * hz2
    have hL0 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : L ≠ 0))
    have live : Live (F.map (after S)) := by
      obtain ⟨P, hP, h0⟩ := hF
      refine ⟨_, List.mem_map_of_mem hP, ?_⟩
      rw [num_after, hS, smul_mulVec, smul_mulVec, one_mulVec]
      exact smul_ne_zero (by exact_mod_cast (by omega : L ≠ 0)) (smul_ne_zero (fun h => by rw [h] at hz; simp at hz) h0)
    rw [share_is _ _ live, share_is _ _ hF]
    congr 3
    rw [density, density, e, trace_smul, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hL0, one_mul]
  · intro r a hra z S L hL hz hz1 hS
    obtain ⟨P, hP⟩ := every_number (Pi.single r 1 + Pi.single a 1)
    obtain ⟨T, hT⟩ := every_doubled (single r r 1 + single r a 1)
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have one : ∀ (Q : Fam n) (c w : ℂ), c ≠ 0 → ‖w‖ = 1 → (num Q = fun s => c * (Pi.single r w + Pi.single a 1 : Fin n → ℂ) s) → share 1 [T] [Q] = 2 * normSq (w + 1) := fun Q c w hc hw hQ => by
      have p : ∀ T' : Merged n, (self (after T' Q) : ℝ) = (∑ s, normSq ((mat T' *ᵥ num Q) s)) / 2 := fun T' => by
        rw [Simple.self_is, ← num_is, num_after, size_nonneg]
      have hw2 : normSq w = 1 := by rw [normSq_eq_norm_sq, hw]; simp
      have two : ∀ f : Fin n → ℝ, (∀ s, s ≠ r → s ≠ a → f s = 0) → ∑ s, f s = f r + f a := fun f hf =>
        Finset.sum_eq_add r a hra (fun s _ h => hf s h.1 h.2) (by simp) (by simp)
      have hT' : ∀ s, (mat T *ᵥ num Q) s = if s = r then 2 * (c * (w + 1)) else 0 := fun s => by
        rw [hT, hQ, smul_mulVec, Matrix.map_add _ (by simp), add_mulVec]
        by_cases h : s = r
        · subst h; simp [mulVec, dotProduct, single_apply, Pi.single_apply, hra, Ne.symm hra, mul_add, Finset.sum_add_distrib, eq_comm]
        · simp [mulVec, dotProduct, h, Ne.symm h]
      have p0 : (self Q : ℝ) = (∑ s, normSq (num Q s)) / 2 := by rw [Simple.self_is, ← num_is, size_nonneg]
      rw [show share 1 [T] [Q] = (self (after T Q) : ℝ) / (self Q : ℝ) by simp [share, Simple.share, after_is], p, p0, two _ (fun s h _ => by rw [hT', if_neg h, map_zero]), hT', hT', if_pos rfl, if_neg (Ne.symm hra), hQ,
        two _ (fun s h h' => by simp [h, h'])]
      have hc2 : normSq c ≠ 0 := (normSq_pos.mpr hc).ne'
      simp [hra, Ne.symm hra, hw2]; field_simp
    refine ⟨[T], [P], ⟨P, by simp, fun h => by have := congrFun h r; rw [hP] at this; simp [hra] at this⟩, ?_⟩
    rw [List.map_singleton, one (after S P) (2 * L) z (mul_ne_zero two_ne_zero hL0) hz ?_, one P 2 1 two_ne_zero (by simp) ?_]
    · intro h
      have hz2 : normSq z = 1 := by rw [normSq_eq_norm_sq, hz]; simp
      have h1 : z.re = 1 := by rw [normSq_add, hz2] at h; norm_num at h; linarith
      rw [normSq_apply, h1] at hz2
      exact hz1 (Complex.ext (by simpa using h1) (by simpa using hz2))
    · rw [hP]; funext s; by_cases h : s = r <;> by_cases h' : s = a <;> simp_all [Pi.single_apply]
    · rw [num_after, hS, hP, smul_mulVec, turnOne]; funext s
      rw [Pi.smul_apply, mulVec_diagonal]
      by_cases h : s = r <;> by_cases h' : s = a <;> simp_all [Pi.single_apply] <;> ring

/-- **the turns there are:** the unitary matrices that runs merged come to, so many times over -/
def turns (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {V | Vᴴ * V = 1 ∧ ∃ (S : Merged n) (L : ℕ), 1 ≤ L ∧ mat S = (L : ℂ) • V}

/-- runs merged have a way back -/
theorem way_back (S : Merged n) : ∃ S' : Merged n, S'.length = S.length ∧ mat S' = (mat S)ᴴ := by
  induction S with
  | nil => exact ⟨[], rfl, by simp [mat]⟩
  | cons u S ih =>
    obtain ⟨S', h, h'⟩ := ih; obtain ⟨v, -, hv⟩ := (runs n).back u
    exact ⟨v :: S', by simp [h], by rw [show mat (v :: S') = mat1 v + mat S' by simp [mat], show mat (u :: S) = mat1 u + mat S by simp [mat], h', hv, conjTranspose_add]⟩

/-- **a loop:** done and then taken back, runs merged are `L` times `L` times nothing for every score, exactly when they are `L` times a turn -/
theorem loops (S S' : Merged n) (h : mat S' = (mat S)ᴴ) (L : ℕ) (hL : 1 ≤ L) :
    (∀ E P, scores E (andThen S S') P = scores E (List.replicate (L * L) []) P) ↔ ∃ V ∈ turns n, mat S = (L : ℂ) • V := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [(runs n).told, mat_andThen, h, mat_nothings]
  constructor
  · intro e
    refine ⟨(L : ℂ)⁻¹ • mat S, ⟨?_, S, L, hL, by rw [smul_smul, mul_inv_cancel₀ hL0, one_smul]⟩, by rw [smul_smul, mul_inv_cancel₀ hL0, one_smul]⟩
    rw [conjTranspose_smul, smul_mul_smul_comm, e, smul_smul, star_inv₀, star_natCast]; push_cast
    rw [show (L : ℂ)⁻¹ * (L : ℂ)⁻¹ * (L * L) = 1 by field_simp, one_smul]
  · rintro ⟨V, ⟨hV, -⟩, e⟩
    rw [e, conjTranspose_smul, smul_mul_smul_comm, hV, star_natCast]; push_cast; rfl

/-- the turns are a group -/
theorem a_group (n : ℕ) : ∃ H : Subgroup (unitaryGroup (Fin n) ℂ), ∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n := by
  have uni : ∀ V : unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = 1 := fun V => by
    rw [← star_eq_conjTranspose]; exact (Unitary.mem_iff.mp V.2).1
  refine ⟨{ carrier := {V | (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun V => Iff.rfl⟩
  · rintro V W ⟨-, S, L, hL, h⟩ ⟨-, S', L', hL', h'⟩
    exact ⟨uni _, andThen S' S, L * L', Nat.mul_pos hL hL', by rw [mat_andThen, h, h', smul_mul_smul_comm]; push_cast; rfl⟩
  · exact ⟨uni _, [[]], 1, le_refl 1, by rw [show mat ([[]] : Merged n) = 1 from mat_nothing]; simp⟩
  · rintro V ⟨-, S, L, hL, h⟩
    obtain ⟨S', -, h'⟩ := way_back S
    exact ⟨uni _, S', L, hL, by rw [h', h, conjTranspose_smul, star_natCast]; rfl⟩

/-- a unitary matrix that is whole Gaussian numbers, over a whole number, is a turn -/
theorem whole_turn (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (d : ℕ) (hd : 1 ≤ d) (G : Matrix (Fin n) (Fin n) GaussianInt) (h : G.map GaussianInt.toComplex = (d : ℂ) • V) : V ∈ turns n := by
  obtain ⟨S, hS⟩ := every_doubled G
  exact ⟨hV, S, 2 * d, by omega, by rw [hS, h, smul_smul]; push_cast; rfl⟩

/-- a matrix that is its own adjoint turned round never takes a vector to its opposite -/
theorem skew_det (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = -A) : (1 + A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine hv ((size_zero v).mp ?_)
  have a : (star v ⬝ᵥ A *ᵥ v).re = 0 := by
    have := re_adjoint A v
    rw [hA, neg_mulVec, dotProduct_neg, neg_re] at this; linarith
  have := congrArg (fun w => (star v ⬝ᵥ w).re) h0
  simp only [add_mulVec, one_mulVec, dotProduct_add, add_re, a, dotProduct_zero, zero_re, add_zero] at this
  exact this

/-- Cayley's form -/
noncomputable def cay (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 - A) * (1 + A)⁻¹

theorem cay_unitary (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = -A) : (cay A)ᴴ * cay A = 1 := by
  have h1 : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr (skew_det A hA)
  have h2 : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr (by have := skew_det (-A) (by rw [conjTranspose_neg, hA]); rwa [← sub_eq_add_neg] at this)
  have c : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
  rw [cay, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hA, sub_neg_eq_add, ← sub_eq_add_neg,
    Matrix.mul_assoc, ← Matrix.mul_assoc (1 + A), c, Matrix.mul_assoc (1 - A), mul_nonsing_inv _ h1, Matrix.mul_one, nonsing_inv_mul _ h2]

theorem cay_whole (D : ℕ) (hD : 1 ≤ D) (K : Matrix (Fin n) (Fin n) GaussianInt) (hK : Kᴴ = -K) : cay ((D : ℂ)⁻¹ • K.map GaussianInt.toComplex) ∈ turns n := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have star_map : ∀ G : Matrix (Fin n) (Fin n) GaussianInt, (G.map GaussianInt.toComplex)ᴴ = Gᴴ.map GaussianInt.toComplex := fun G => by ext a b; simp [conjTranspose_apply, GaussianInt.toComplex_star]
  have skew : ((D : ℂ)⁻¹ • K.map GaussianInt.toComplex)ᴴ = -((D : ℂ)⁻¹ • K.map GaussianInt.toComplex) := by
    rw [conjTranspose_smul, star_map, hK, star_inv₀, star_natCast, ← smul_neg]; congr 1; ext a b; simp
  let P : Matrix (Fin n) (Fin n) GaussianInt := ((D : ℕ) : GaussianInt) • 1 + K
  let M : Matrix (Fin n) (Fin n) GaussianInt := ((D : ℕ) : GaussianInt) • 1 - K
  have hP : P.map GaussianInt.toComplex = (D : ℂ) • (1 + (D : ℂ)⁻¹ • K.map GaussianInt.toComplex) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hD0, one_smul]; ext a b; by_cases h : a = b <;> simp [P, one_apply, h]
  have hM : M.map GaussianInt.toComplex = (D : ℂ) • (1 - (D : ℂ)⁻¹ • K.map GaussianInt.toComplex) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hD0, one_smul]; ext a b; by_cases h : a = b <;> simp [M, one_apply, h]
  have det_is : (P.det : ℂ) = (P.map GaussianInt.toComplex).det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have g0 : (P.det : ℂ) ≠ 0 := by
    rw [det_is, hP, det_smul]; exact mul_ne_zero (pow_ne_zero _ hD0) (skew_det _ skew)
  have hg : P.det ≠ 0 := fun h => g0 (by rw [h]; simp)
  have nn : ((P.det.norm.natAbs : ℕ) : ℂ) = star (P.det : ℂ) * P.det := by
    have := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg P.det)
    rw [← Int.cast_natCast, this, star_def, mul_comm, mul_conj, ← GaussianInt.intCast_real_norm]; norm_cast
  have inv : (1 + (D : ℂ)⁻¹ • K.map GaussianInt.toComplex)⁻¹ = (D : ℂ) • (P.map GaussianInt.toComplex)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hP]; exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [← det_is]; exact g0))
  refine whole_turn _ (cay_unitary _ skew) P.det.norm.natAbs ?_ (star P.det • (M * P.adjugate)) ?_
  · have : P.det.norm.natAbs ≠ 0 := fun h => g0 (by have := nn; rw [h] at this; simpa using this)
    omega
  · have adj : (P.adjugate).map GaussianInt.toComplex = (P.map GaussianInt.toComplex).adjugate := RingHom.map_adjugate GaussianInt.toComplex P
    have two : (star P.det • (M * P.adjugate)).map GaussianInt.toComplex = star (P.det : ℂ) • (M.map GaussianInt.toComplex * (P.map GaussianInt.toComplex).adjugate) := by
      rw [← adj, ← Matrix.map_mul]; ext a b
      rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, GaussianInt.toComplex_star, map_apply]; rfl
    have R : cay ((D : ℂ)⁻¹ • K.map GaussianInt.toComplex) = M.map GaussianInt.toComplex * (P.map GaussianInt.toComplex)⁻¹ := by
      rw [cay, inv, Matrix.mul_smul, ← Matrix.smul_mul, ← hM]
    rw [two, R, Matrix.inv_def, Ring.inverse_eq_inv', ← det_is, Matrix.mul_smul, smul_smul, nn, mul_assoc, mul_inv_cancel₀ g0, mul_one]

theorem cay_back (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (h : (1 + V).det ≠ 0) : ∃ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = -A ∧ cay A = V := by
  have u : IsUnit (1 + V).det := isUnit_iff_ne_zero.mpr h
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  let B := (1 + V)⁻¹
  have b1 : (1 + V) * B = 1 := mul_nonsing_inv _ u
  have b2 : B * (1 + V) = 1 := nonsing_inv_mul _ u
  have c : V * B = B * V := by
    have e1 : V * B = 1 - B := by rw [← b1, Matrix.add_mul, Matrix.one_mul]; abel
    have e2 : B * V = 1 - B := by rw [← b2, Matrix.mul_add, Matrix.mul_one]; abel
    rw [e1, e2]
  have vb : V * B = 1 - B := by rw [← b1, Matrix.add_mul, Matrix.one_mul]; abel
  have bs : Bᴴ = V * B := by
    -- the adjoint of `(1 + V)⁻¹` is `V (1 + V)⁻¹`
    have e : Bᴴ * (1 + V)ᴴ = 1 := by rw [← conjTranspose_mul, b1, conjTranspose_one]
    have f : (1 + V)ᴴ * (V * B) = 1 := by
      rw [conjTranspose_add, conjTranspose_one, ← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, hV, add_comm, b1]
    calc Bᴴ = Bᴴ * ((1 + V)ᴴ * (V * B)) := by rw [f, Matrix.mul_one]
      _ = V * B := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  -- `A = 1 - 2 V B`
  have p : 1 + (1 - (2 : ℂ) • (V * B)) = (2 : ℂ) • B := by rw [vb, smul_sub, two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)]; abel
  refine ⟨1 - (2 : ℂ) • (V * B), ?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, bs, vb, show (star (2 : ℂ)) = 2 by simp]
    rw [show (1 - B) * Vᴴ = B by rw [← vb, c, Matrix.mul_assoc, hV', Matrix.mul_one], smul_sub, two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)]; abel
  · have i : ((2 : ℂ) • B)⁻¹ = (1 / 2 : ℂ) • (1 + V) := Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, b1]; norm_num)
    rw [cay, p, i, sub_sub_cancel, smul_mul_smul_comm, Matrix.mul_assoc, b2, Matrix.mul_one]; norm_num

/-- **the turns come as near as asked to every unitary matrix** -/
theorem whole_unitary (n : ℕ) : closure (turns n) = {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1} := by
  have cl : IsClosed {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1} := isClosed_eq (by fun_prop) continuous_const
  refine subset_antisymm (closure_minimal (fun V h => h.1) cl) fun V hV => ?_
  -- where no vector goes to its opposite, by Cayley's form
  have good : ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → (1 + V).det ≠ 0 → V ∈ closure (turns n) := fun V hV h => by
    obtain ⟨A, hA, rfl⟩ := cay_back V hV h
    let G : ℕ → Matrix (Fin n) (Fin n) GaussianInt := fun D => of fun a b => cut D (A a b / 2)
    let K : ℕ → Matrix (Fin n) (Fin n) GaussianInt := fun D => G D - (G D)ᴴ
    have lim : Tendsto (fun D : ℕ => (D : ℂ)⁻¹ • (K D).map GaussianInt.toComplex) atTop (𝓝 A) := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      have h1 := (cut_near (A a b / 2)).sub ((continuous_star.tendsto _).comp (cut_near (A b a / 2)))
      have e : A a b / 2 - star (A b a / 2) = A a b := by
        have : star (A b a) = -A a b := congrFun (congrFun hA a) b
        rw [star_div₀, this, show star (2 : ℂ) = 2 by simp]; ring
      rw [e] at h1
      refine h1.congr fun D => ?_
      simp only [K, G, Function.comp, Matrix.smul_apply, map_apply, Matrix.sub_apply, conjTranspose_apply, of_apply, map_sub, GaussianInt.toComplex_star, star_div₀, star_natCast, smul_eq_mul, star_def]; ring
    have lim2 : Tendsto (fun D : ℕ => cay ((D : ℂ)⁻¹ • (K D).map GaussianInt.toComplex)) atTop (𝓝 (cay A)) := by
      have c1 : Tendsto (fun D : ℕ => 1 + (D : ℂ)⁻¹ • (K D).map GaussianInt.toComplex) atTop (𝓝 (1 + A)) := tendsto_const_nhds.add lim
      have c2 : Tendsto (fun D : ℕ => 1 - (D : ℂ)⁻¹ • (K D).map GaussianInt.toComplex) atTop (𝓝 (1 - A)) := tendsto_const_nhds.sub lim
      have d := ((continuous_id.matrix_det.tendsto (1 + A)).comp c1).inv₀ (skew_det A hA)
      have ad := (continuous_id.matrix_adjugate.tendsto (1 + A)).comp c1
      have := c2.mul (d.smul ad)
      simp only [cay, Matrix.inv_def, Ring.inverse_eq_inv']; exact this
    refine mem_closure_of_tendsto lim2 ?_
    filter_upwards [eventually_ge_atTop 1] with D hD
    exact cay_whole D hD (K D) (by simp [K])
  -- and a turn of the whole, as slight as asked, brings every one there
  let w : ℕ → ℂ := fun j => ((j : ℂ) + 1 + I) / ((j : ℂ) + 1 - I)
  have d0 : ∀ j : ℕ, ((j : ℂ) + 1 - I) ≠ 0 := fun j h => by simpa using congrArg im h
  have w1 : ∀ j, star (w j) * w j = 1 := fun j => by
    have d1 : ((j : ℂ) + 1 + I) ≠ 0 := fun h => by simpa using congrArg im h
    simp only [w, star_div₀, star_add, star_sub, star_natCast, star_one, star_def, conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [d0 j, d1]
  have inj : Function.Injective w := fun j l h => by
    have := (div_eq_div_iff (d0 j) (d0 l)).mp h
    have e : (2 * I) * ((l : ℂ) - j) = 0 := by linear_combination this
    have : (l : ℂ) - j = 0 := (mul_eq_zero.mp e).resolve_left (by simp)
    exact_mod_cast (sub_eq_zero.mp this).symm
  have wlim : Tendsto w atTop (𝓝 1) := by
    have wis : ∀ j : ℕ, w j = 1 + 2 * I * ((j : ℂ) + 1 - I)⁻¹ := fun j => by simp only [w]; field_simp [d0 j]; ring
    have t : Tendsto (fun j : ℕ => ((j : ℂ) + 1 - I)⁻¹) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      rw [norm_inv, one_div]; refine inv_anti₀ (by positivity) ?_
      have := abs_re_le_norm ((j : ℂ) + 1 - I)
      simp at this; exact (le_abs_self _).trans this
    have := (t.const_mul (2 * I)).const_add 1
    simp only [mul_zero, add_zero] at this
    exact this.congr fun j => (wis j).symm
  have fin : {z : ℂ | (1 + z • V).det = 0}.Finite := by
    -- the roots of a polynomial that is one at nought
    let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • V.map Polynomial.C).det
    have ev : ∀ z, p.eval z = (1 + z • V).det := fun z => by
      simp only [p]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      split
      · rw [Polynomial.eval_one]
      · rw [Polynomial.eval_zero]
    have p0 : p ≠ 0 := fun h => by have := ev 0; rw [h, zero_smul, add_zero, det_one, Polynomial.eval_zero] at this; exact zero_ne_one this
    refine (p.roots.toFinset.finite_toSet).subset fun z hz => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots p0).mpr (by rw [Polynomial.IsRoot, ev]; exact hz)
  have ok : ∀ᶠ j : ℕ in atTop, (1 + w j • V).det ≠ 0 := by
    have := (inj.tendsto_cofinite).eventually fin.compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at this; exact this
  have lim : Tendsto (fun j => w j • V) atTop (𝓝 V) := by have := wlim.smul_const V; rwa [one_smul] at this
  refine isClosed_closure.mem_of_tendsto lim ?_
  filter_upwards [ok] with j hj
  exact good _ (by rw [conjTranspose_smul, smul_mul_smul_comm, w1, one_smul]; exact hV) hj

/-- **a dense group, and what its sequences settle to.** Sequences in it that settle, told apart only by where they settle, are the whole group -/
theorem settle {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G] (H : Subgroup G) (hd : Dense (H : Set G)) :
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* G), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : G)) atTop (𝓝 g)) ∧ (∀ s : K, Tendsto (fun j => (s.1 j : G)) atTop (𝓝 (φ s))) ∧ Nonempty ((K ⧸ φ.ker) ≃* G) := by
  let K : Subgroup (ℕ → H) :=
    { carrier := {s | ∃ g, Tendsto (fun j => (s j : G)) atTop (𝓝 g)}
      mul_mem' := by rintro s t ⟨g, hg⟩ ⟨h, hh⟩; exact ⟨g * h, hg.mul hh⟩
      one_mem' := ⟨1, tendsto_const_nhds⟩
      inv_mem' := by rintro s ⟨g, hg⟩; exact ⟨g⁻¹, hg.inv⟩ }
  have lim : ∀ s : K, Tendsto (fun j => (s.1 j : G)) atTop (𝓝 s.2.choose) := fun s => s.2.choose_spec
  let φ : K →* G :=
    { toFun := fun s => s.2.choose
      map_one' := tendsto_nhds_unique (lim 1) tendsto_const_nhds
      map_mul' := fun s t => tendsto_nhds_unique (lim (s * t)) ((lim s).mul (lim t)) }
  refine ⟨K, φ, fun s => Iff.rfl, lim, ⟨QuotientGroup.quotientKerEquivOfSurjective φ fun g => ?_⟩⟩
  obtain ⟨x, hx, hg⟩ := mem_closure_iff_seq_limit.mp (hd g)
  let s : K := ⟨fun j => ⟨x j, hx j⟩, g, hg⟩
  exact ⟨s, tendsto_nhds_unique (lim s) hg⟩

/-- **the circle, exactly:** the turns of one ring that runs come to make a group, and its sequences that settle, told apart only by where they settle, are the circle -/
theorem the_circle (r : Fin n) : ∃ H : Subgroup Circle, (∀ z : Circle, z ∈ H ↔ Turn (z : ℂ) (turnOne r (z : ℂ))) ∧
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* Circle), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : Circle)) atTop (𝓝 g)) ∧ (∀ s : K, Tendsto (fun j => (s.1 j : Circle)) atTop (𝓝 (φ s))) ∧
      Nonempty ((K ⧸ φ.ker) ≃* Circle) := by
  have mul : ∀ z w : ℂ, turnOne r z * turnOne r w = turnOne r (z * w) := fun z w => by
    rw [turnOne, turnOne, diagonal_mul_diagonal, turnOne]; congr 1; funext a; by_cases h : a = r <;> simp [h]
  have one : turnOne r 1 = 1 := by simp [turnOne]
  let H : Subgroup Circle :=
    { carrier := {z | Turn (z : ℂ) (turnOne r (z : ℂ))}
      mul_mem' := by
        rintro z w ⟨-, S, L, hL, h⟩ ⟨-, S', L', hL', h'⟩
        exact ⟨Circle.norm_coe _, andThen S' S, L * L', Nat.mul_pos hL hL', by rw [mat_andThen, h, h', smul_mul_smul_comm, mul]; push_cast; rfl⟩
      one_mem' := ⟨by simp, [[]], 1, le_refl 1, by rw [show mat ([[]] : Merged n) = 1 from mat_nothing]; simp [one]⟩
      inv_mem' := by
        rintro z ⟨-, S, L, hL, h⟩
        obtain ⟨S', -, h'⟩ := way_back S
        refine ⟨Circle.norm_coe _, S', L, hL, ?_⟩
        rw [h', h, conjTranspose_smul, star_natCast, turnOne, diagonal_conjTranspose, turnOne]; congr 2; funext a
        by_cases e : a = r <;> simp [e, ← Circle.coe_inv_eq_conj] }
  refine ⟨H, fun z => Iff.rfl, settle H fun z => ?_⟩
  have hz : (z : ℂ) ∈ closure {z : ℂ | Turn z (turnOne r z)} := by rw [(the_turn n).circle_one r]; simpa using Circle.norm_coe z
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp hz
  refine mem_closure_iff_seq_limit.mpr ⟨fun j => ⟨x j, mem_sphere_zero_iff_norm.mpr (hx j).1⟩, fun j => hx j, ?_⟩
  exact tendsto_subtype_rng.mpr lim

/-- **and the whole unitary group, exactly,** in the same way -/
theorem the_unitary_group (n : ℕ) : ∃ H : Subgroup (unitaryGroup (Fin n) ℂ), (∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n) ∧
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* unitaryGroup (Fin n) ℂ), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g)) ∧
      (∀ s : K, Tendsto (fun j => (s.1 j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 (φ s))) ∧ Nonempty ((K ⧸ φ.ker) ≃* unitaryGroup (Fin n) ℂ) := by
  obtain ⟨H, hH⟩ := a_group n
  have : IsTopologicalGroup (unitaryGroup (Fin n) ℂ) :=
    { continuous_mul := (continuous_subtype_val.comp continuous_fst |>.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _ }
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  have : FirstCountableTopology (unitaryGroup (Fin n) ℂ) := Topology.IsInducing.subtypeVal.firstCountableTopology
  refine ⟨H, hH, settle H fun V => ?_⟩
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) ∈ closure (turns n) := by
    rw [whole_unitary]; show _ = _; rw [← star_eq_conjTranspose]; exact (Unitary.mem_iff.mp V.2).1
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp hV
  refine mem_closure_iff_seq_limit.mpr ⟨fun j => ⟨x j, Unitary.mem_iff.mpr ⟨(hx j).1, mul_eq_one_comm.mp (hx j).1⟩⟩, fun j => (hH _).mpr (hx j), ?_⟩
  exact tendsto_subtype_rng.mpr lim

/-- a turn of one ring, carried to another ring by a turn, is the same turn there -/
theorem carried_over (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (r s : Fin n) (c : ℂ) (h : V *ᵥ Pi.single r 1 = c • Pi.single s 1) (z : ℂ) : V * turnOne r z * Vᴴ = turnOne s z := by
  have t : ∀ a : Fin n, turnOne a z = 1 + (z - 1) • vecMulVec (Pi.single a 1) (star (Pi.single a 1)) := fun a => by
    ext x y; rw [turnOne, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, diagonal_apply, one_apply]
    by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases e : x = y <;> simp_all
  have hc : c * star c = 1 := by
    have a := congrArg (fun w => star w ⬝ᵥ w) h
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at a
    simpa [mul_comm] using a.symm
  rw [t, t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_eq_one_comm.mp hV, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, h, star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul, smul_smul, mul_assoc, mul_comm (star c) c, hc, mul_one]

/-- **K3. The quarter turn** -/
structure K3 (n : ℕ) : Prop extends TheTurn n where
  /-- **the reference turned once is the others turned three times,** on the page: what is read is the other way round of the same turn -/
  reference_turned : ∀ (σ : Fin m → Equiv.Perm (Fin (n + 1))) (P : Page n), P.book = ∅ → (cross σ (.hold (.inl 0)) P).reads = run (knock n ++ knock n ++ knock n) P.reads
  /-- runs merged that, done and taken back, are `L` times `L` times nothing for every score are `L` times a turn, and no others are. They make a group -/
  loops : ∀ S S' : Merged n, mat S' = (mat S)ᴴ → ∀ L : ℕ, 1 ≤ L → ((∀ E P, scores E (andThen S S') P = scores E (List.replicate (L * L) []) P) ↔ ∃ V ∈ turns n, mat S = (L : ℂ) • V)
  way_back : ∀ S : Merged n, ∃ S' : Merged n, S'.length = S.length ∧ mat S' = (mat S)ᴴ
  /-- **the turns come as near as asked to every unitary matrix** -/
  near_all : closure (turns n) = {V : Matrix (Fin n) (Fin n) ℂ | Vᴴ * V = 1}
  /-- and exactly: they are a group, and its sequences that settle, told apart only by where they settle, are the whole unitary group; and for one ring the circle -/
  settled : ∃ H : Subgroup (unitaryGroup (Fin n) ℂ), (∀ V : unitaryGroup (Fin n) ℂ, V ∈ H ↔ (V : Matrix (Fin n) (Fin n) ℂ) ∈ turns n) ∧
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* unitaryGroup (Fin n) ℂ), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 g)) ∧
      (∀ s : K, Tendsto (fun j => (s.1 j : unitaryGroup (Fin n) ℂ)) atTop (𝓝 (φ s))) ∧ Nonempty ((K ⧸ φ.ker) ≃* unitaryGroup (Fin n) ℂ)
  settled_one : ∀ r : Fin n, ∃ H : Subgroup Circle, (∀ z : Circle, z ∈ H ↔ Turn (z : ℂ) (turnOne r (z : ℂ))) ∧
    ∃ (K : Subgroup (ℕ → H)) (φ : K →* Circle), (∀ s : ℕ → H, s ∈ K ↔ ∃ g, Tendsto (fun j => (s j : Circle)) atTop (𝓝 g)) ∧ (∀ s : K, Tendsto (fun j => (s.1 j : Circle)) atTop (𝓝 (φ s))) ∧
      Nonempty ((K ⧸ φ.ker) ≃* Circle)
  /-- a turn of one ring, carried to another ring by a turn, is the same turn there -/
  carried_over : ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → ∀ (r s : Fin n) (c : ℂ), V *ᵥ Pi.single r 1 = c • Pi.single s 1 → ∀ z : ℂ, V * turnOne r z * Vᴴ = turnOne s z

theorem k3 (n : ℕ) : K3 (m := m) n where
  toTheTurn := the_turn n
  reference_turned σ P h := by
    have k : ∀ x : Reading n, run (knock n) x = fun r => turn (x r) := fun x => knocked x
    rw [run_append, run_append, k, k, k, show cross σ (.hold (.inl 0)) P = { P with ring := step σ (.inl 0) P.ring } from if_neg (by rw [h]; exact nothing_is_stopped _ _)]
    funext a
    show told (if (0 : Fin (n + 1)) = 0 then turn (P.ring 0) else P.ring 0) (if a.succ = 0 then turn (P.ring a.succ) else P.ring a.succ) = turn (turn (turn (told (P.ring 0) (P.ring a.succ))))
    rw [if_pos rfl, if_neg (Fin.succ_ne_zero a)]
    exact (by decide : ∀ r x : Place, told (turn r) x = turn (turn (turn (told r x)))) _ _
  loops := loops
  way_back := way_back
  near_all := whole_unitary n
  settled := the_unitary_group n
  settled_one := the_circle
  carried_over V hV r s c h z := carried_over V hV r s c h z

/-! ## 5. K4, two members -/

/-- two matrices beside each other: ring `(i, j)` of `m` times `n` is ring `n i + j` -/
def beside (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- **a pair:** ring `(i, j)` reads what `x` reads at `i`, turned as far as `y` stands turned at `j` -/
def pair (x : Reading m) (y : Reading n) : Reading (m * n) := fun a => turn^[3 * knocks (y (finProdFinEquiv.symm a).2)] (x (finProdFinEquiv.symm a).1)

/-- families and states of pairs: every one with every one -/
def pairs (F : Fam m) (G : Fam n) : Fam (m * n) := F.flatMap fun x => G.map (pair x)

def pairStates (F : State m) (G : State n) : State (m * n) := F.flatMap fun P => G.map (pairs P)

theorem beside_mul (A A' : Matrix (Fin m) (Fin m) ℂ) (B B' : Matrix (Fin n) (Fin n) ℂ) : beside A B * beside A' B' = beside (A * A') (B * B') := by
  rw [beside, beside, submatrix_mul_equiv, ← mul_kronecker_mul]; rfl

theorem beside_star (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : (beside A B)ᴴ = beside Aᴴ Bᴴ := by
  rw [beside, conjTranspose_submatrix, conjTranspose_kronecker]; rfl

theorem beside_one : beside (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [beside, one_kronecker_one, submatrix_one_equiv]

theorem beside_trace (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : (beside A B).trace = A.trace * B.trace := by
  rw [← trace_kronecker, trace, trace, ← Equiv.sum_comp finProdFinEquiv]; simp [beside]

theorem beside_smul (a b : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : beside (a • A) (b • B) = (a * b) • beside A B := by
  ext x y; simp [beside]; ring

theorem beside_add_left (A A' : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : beside (A + A') B = beside A B + beside A' B := by
  ext x y; simp [beside, add_mul]

theorem beside_add_right (A : Matrix (Fin m) (Fin m) ℂ) (B B' : Matrix (Fin n) (Fin n) ℂ) : beside A (B + B') = beside A B + beside A B' := by
  ext x y; simp [beside, mul_add]

theorem beside_zero_left (B : Matrix (Fin n) (Fin n) ℂ) : beside (0 : Matrix (Fin m) (Fin m) ℂ) B = 0 := by ext x y; simp [beside]

theorem beside_zero_right (A : Matrix (Fin m) (Fin m) ℂ) : beside A (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by ext x y; simp [beside]

theorem beside_vec (u : Fin m → ℂ) (v : Fin n → ℂ) : beside (vecMulVec u (star u)) (vecMulVec v (star v)) =
    vecMulVec (fun a => u (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm a).2) (star fun a => u (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm a).2) := by
  ext x y; simp [beside, vecMulVec_apply]; ring

theorem num_pairs (F : Fam m) (G : Fam n) (a : Fin (m * n)) : num (pairs F G) a = num F (finProdFinEquiv.symm a).1 * num G (finProdFinEquiv.symm a).2 / (1 + I) := by
  have h2 : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have back : ∀ p : Place, I ^ (3 * knocks p) * (1 + I) = val p := by
    rintro ⟨a, b⟩; cases a <;> cases b <;> simp [val, knocks, pow_succ, mul_add] <;> ring
  have one : ∀ x : Reading m, num (G.map (pair x)) a = vec x (finProdFinEquiv.symm a).1 * num G (finProdFinEquiv.symm a).2 / (1 + I) := fun x => by
    induction G with
    | nil => simp [num]
    | cons y G ih =>
      simp only [num, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
      rw [ih, vec, pair, val_ons, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2, mul_right_comm, back]; simp only [vec]; ring
  induction F with
  | nil => simp [pairs, num]
  | cons x F ih =>
    rw [show pairs (x :: F) G = G.map (pair x) ++ pairs F G from rfl, num_append, Pi.add_apply, ih, one, show num (x :: F) = vec x + num F from rfl, Pi.add_apply]; ring

theorem raw_append (F G : State n) : raw (F ++ G) = raw F + raw G := by simp [raw]

theorem raw_pairs (F : State m) (G : State n) : raw (pairStates F G) = (1 / 2 : ℂ) • beside (raw F) (raw G) := by
  have h2 : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have h3 : (1 + I)⁻¹ * star ((1 + I : ℂ)⁻¹) = 1 / 2 := by
    rw [star_inv₀, ← mul_inv, show (1 + I) * star (1 + I) = 2 by simp [mul_add, add_mul]; ring]; norm_num
  have one : ∀ P : Fam m, raw (G.map (pairs P)) = (1 / 2 : ℂ) • beside (vecMulVec (num P) (star (num P))) (raw G) := fun P => by
    induction G with
    | nil => simp [raw, beside_zero_right]
    | cons Q G ih =>
      rw [List.map_cons, show raw (pairs P Q :: G.map (pairs P)) = vecMulVec (num (pairs P Q)) (star (num (pairs P Q))) + raw (G.map (pairs P)) from rfl, ih,
        show raw (Q :: G) = vecMulVec (num Q) (star (num Q)) + raw G from rfl, beside_add_right, smul_add, beside_vec]
      congr 1
      ext x y
      simp only [vecMulVec_apply, Pi.star_apply, num_pairs, Matrix.smul_apply, smul_eq_mul, ← h3, div_eq_mul_inv, star_mul']; ring
  induction F with
  | nil => simp [pairStates, raw, beside_zero_left]
  | cons P F ih =>
    rw [show pairStates (P :: F) G = G.map (pairs P) ++ pairStates F G from rfl, raw_append, ih, one, ← smul_add, ← beside_add_left]; rfl

theorem density_pairs (F : State m) (G : State n) : density (pairStates F G) = beside (density F) (density G) := by
  rw [density, density, density, raw_pairs, beside_smul, trace_smul, beside_trace, smul_smul, smul_eq_mul]; congr 1
  rw [mul_inv, mul_inv, one_div, inv_inv]; ring

theorem live_iff (F : State n) : Live F ↔ (raw F).trace ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, p, ht⟩ := live_pos h; rw [ht]; exact_mod_cast p.ne'
  · by_contra hn
    refine h ?_
    have : ∀ F : State n, (∀ P ∈ F, num P = 0) → raw F = 0 := fun F => by
      induction F with
      | nil => intro _; rfl
      | cons P F ih =>
        intro h
        rw [show raw (P :: F) = vecMulVec (num P) (star (num P)) + raw F from rfl, h P (by simp), ih fun Q hQ => h Q (by simp [hQ])]; simp
    rw [this F fun P hP => by by_contra h0; exact hn ⟨P, hP, h0⟩, trace_zero]

theorem live_pairs {F : State m} {G : State n} (hF : Live F) (hG : Live G) : Live (pairStates F G) := by
  rw [live_iff] at *; rw [raw_pairs, trace_smul, beside_trace]; simp [hF, hG]

/-- what runs do is in whole Gaussian numbers -/
theorem mat_whole (S : Merged n) : ∃ G : Matrix (Fin n) (Fin n) GaussianInt, G.map GaussianInt.toComplex = mat S := by
  have line' : ∀ s : Step n (Movers.many n), ∃ G : Matrix (Fin n) (Fin n) GaussianInt, G.map GaussianInt.toComplex = line s := fun s => by
    rcases s with r | j
    · exact ⟨diagonal fun a => if a = r then ⟨0, 1⟩ else 1, by
        rw [diagonal_map (by simp), line, Simple.M1]; congr 1; funext a; by_cases h : a = r <;> simp [h, GaussianInt.toComplex_def]⟩
    · exact ⟨of fun a b => if b = Movers.mv n j a then 1 else 0, by ext a b; simp [line, Simple.M1, apply_ite]⟩
  have one : ∀ u : Run n, ∃ G : Matrix (Fin n) (Fin n) GaussianInt, G.map GaussianInt.toComplex = mat1 u := fun u => by
    induction u with
    | nil => exact ⟨1, by rw [mat1_nil]; exact Matrix.map_one _ (by simp) (by simp)⟩
    | cons ℓ u ih =>
      obtain ⟨G, h⟩ := ih; obtain ⟨G', h'⟩ := line' ℓ
      exact ⟨G * G', by rw [Matrix.map_mul, h, h', ← List.singleton_append (l := u), mat1_append]; simp [mat1]⟩
  induction S with
  | nil => exact ⟨0, by simp [mat]⟩
  | cons u S ih =>
    obtain ⟨G, h⟩ := ih; obtain ⟨G', h'⟩ := one u
    exact ⟨G' + G, by rw [Matrix.map_add _ (by simp), h, h']; simp [mat]⟩

/-- what one does at the first place and another at the second is done, twice, by runs on the two together -/
theorem both_run (S : Merged m) (T : Merged n) : ∃ Z : Merged (m * n), mat Z = (2 : ℂ) • beside (mat S) (mat T) := by
  obtain ⟨G, h⟩ := mat_whole S; obtain ⟨H, h'⟩ := mat_whole T
  obtain ⟨Z, hZ⟩ := every_doubled ((G ⊗ₖ H).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
  exact ⟨Z, by rw [hZ, ← h, ← h']; congr 1; ext a b; simp [beside]⟩

/-- two events asked together, each branch of the one with each of the other -/
theorem both_events (E : Event m) (E' : Event n) : ∃ Z : Event (m * n), weigh Z = (4 : ℂ) • beside (weigh E) (weigh E') ∧
    ∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), sweep Z (beside X Y) = (4 : ℂ) • beside (sweep E X) (sweep E' Y) := by
  have step : ∀ (Z Z' : Event (m * n)), weigh (Z ++ Z') = weigh Z + weigh Z' ∧ ∀ X, sweep (Z ++ Z') X = sweep Z X + sweep Z' X := fun Z Z' => by simp [weigh, sweep]
  have one : ∀ S : Merged m, ∃ Z : Event (m * n), weigh Z = (4 : ℂ) • beside ((mat S)ᴴ * mat S) (weigh E') ∧
      ∀ X Y, sweep Z (beside X Y) = (4 : ℂ) • beside (mat S * X * (mat S)ᴴ) (sweep E' Y) := fun S => by
    induction E' with
    | nil => exact ⟨[], by simp [weigh, sweep, beside_zero_right]⟩
    | cons T E' ih =>
      obtain ⟨Z, h1, h2⟩ := ih; obtain ⟨Z', h'⟩ := both_run S T
      refine ⟨Z' :: Z, ?_, fun X Y => ?_⟩
      · rw [show weigh (Z' :: Z) = (mat Z')ᴴ * mat Z' + weigh Z from rfl, show weigh (T :: E') = (mat T)ᴴ * mat T + weigh E' from rfl, h1, h', beside_add_right, smul_add,
          conjTranspose_smul, beside_star, smul_mul_smul_comm, beside_mul]; congr 2; simp; norm_num
      · rw [show sweep (Z' :: Z) (beside X Y) = mat Z' * beside X Y * (mat Z')ᴴ + sweep Z (beside X Y) from rfl, show sweep (T :: E') Y = mat T * Y * (mat T)ᴴ + sweep E' Y from rfl,
          h2, h', beside_add_right, smul_add, conjTranspose_smul, beside_star, Matrix.smul_mul, beside_mul, smul_mul_smul_comm, beside_mul]; congr 2; simp; norm_num
  induction E with
  | nil => exact ⟨[], by simp [weigh, sweep, beside_zero_left]⟩
  | cons S E ih =>
    obtain ⟨Z, h1, h2⟩ := ih; obtain ⟨Z', h3, h4⟩ := one S
    refine ⟨Z' ++ Z, ?_, fun X Y => ?_⟩
    · rw [(step _ _).1, h1, h3, ← smul_add, ← beside_add_left]; rfl
    · rw [(step _ _).2, h2, h4, ← smul_add, ← beside_add_left]; rfl

/-- two members, the first part of K4 -/
structure TwoPlaces (m n : ℕ) : Prop where
  /-- a pair of families has the product of their numbers, over one fixed number -/
  pair_is : ∀ (F : Fam m) (G : Fam n) (i : Fin m) (j : Fin n), num (pairs F G) (finProdFinEquiv (i, j)) = num F i * num G j / (1 + I)
  /-- a question at each place can be asked of both together, and on pairs the share is the product of the shares -/
  together : ∀ (N N' : ℕ) (E : Event m) (E' : Event n), 1 ≤ N → 1 ≤ N' → ∃ (M : ℕ) (Z : Event (m * n)), 1 ≤ M ∧ asks M Z = beside (asks N E) (asks N' E') ∧
    ∀ F G, Live F → Live G → share M Z (pairStates F G) = share N E F * share N' E' G
  /-- what is done at one place and what is done at the other go in either order -/
  either_order : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), beside A 1 * beside 1 B = beside A B ∧ beside 1 B * beside A 1 = beside A B
  /-- a question at one place gets the share it gets there alone, whatever turn is made at the other, and whatever state the two are in -/
  no_word : ∀ (M : ℕ) (Z : Event (m * n)) (V : Merged (m * n)) (c : ℂ), c ≠ 0 → ∀ Q, Live Q →
    (∀ (A : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin n) (Fin n) ℂ), asks M Z = beside A 1 → Uᴴ * U = 1 → mat V = c • beside 1 U → share M Z (Q.map (after V)) = share M Z Q) ∧
    ∀ (B : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ), asks M Z = beside 1 B → Uᴴ * U = 1 → mat V = c • beside U 1 → share M Z (Q.map (after V)) = share M Z Q
  /-- and what the two do makes everything that is done on both together -/
  everything : Submodule.span ℂ (Set.range fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ => beside p.1 p.2) = ⊤

theorem two_places (m n : ℕ) : TwoPlaces m n := by
  refine ⟨fun F G i j => by rw [num_pairs]; simp, fun N N' E E' hN hN' => ?_, fun A B => by simp [beside_mul], fun M Z V c hc Q hQ => ?_, ?_⟩
  · obtain ⟨Z, hZ, -⟩ := both_events E E'
    have e : asks (4 * (N * N')) Z = beside (asks N E) (asks N' E') := by
      rw [asks, asks, asks, hZ, beside_smul, smul_smul]; congr 1; push_cast; rw [mul_inv, mul_inv]; ring
    refine ⟨4 * (N * N'), Z, by have := Nat.mul_pos hN hN'; omega, e, fun F G hF hG => ?_⟩
    have := share_eq (4 * (N * N')) Z (live_pairs hF hG)
    rw [e, density_pairs, beside_mul, beside_trace, ← share_eq N E hF, ← share_eq N' E' hG] at this
    exact_mod_cast this
  · have key : ∀ W : Matrix (Fin (m * n)) (Fin (m * n)) ℂ, Wᴴ * W = 1 → mat V = c • W → Wᴴ * asks M Z * W = asks M Z → share M Z (Q.map (after V)) = share M Z Q := fun W hW hV hA => by
      have hc2 : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
      have e : raw (Q.map (after V)) = (c * star c) • (W * raw Q * Wᴴ) := by
        rw [raw_after, hV, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have t : (W * raw Q * Wᴴ).trace = (raw Q).trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
      have live : Live (Q.map (after V)) := by rw [live_iff] at *; rw [e, trace_smul, t]; exact smul_ne_zero hc2 hQ
      have : (density (Q.map (after V)) * asks M Z).trace = (density Q * asks M Z).trace := by
        rw [density, density, e, trace_smul, t, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc2, one_mul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hA]
      rw [share_is _ _ live, share_is _ _ hQ, this]
    refine ⟨fun A U hA hU hV => key _ ?_ hV ?_, fun B U hB hU hV => key _ ?_ hV ?_⟩
    · rw [beside_star, beside_mul, hU, conjTranspose_one, Matrix.one_mul, beside_one]
    · rw [hA, beside_star, beside_mul, beside_mul]; simp [hU]
    · rw [beside_star, beside_mul, hU, conjTranspose_one, Matrix.one_mul, beside_one]
    · rw [hB, beside_star, beside_mul, beside_mul]; simp [hU]
  · rw [eq_top_iff]; rintro M -
    rw [matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have e : single a b (M a b) = M a b • beside (single (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 1) (single (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 1) := by
      rw [beside, single_kronecker_single]
      ext x y
      simp only [Matrix.smul_apply, submatrix_apply, single_apply, Prod.mk.eta, EmbeddingLike.apply_eq_iff_eq]
      split <;> simp
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)

/-- a run on the two together that does at the first place what `u` does, and nothing at the second; and one for the second -/
def AtFirst (n : ℕ) (u : Run m) (W : Run (m * n)) : Prop := ∀ (x : Reading m) (y : Reading n), run W (pair x y) = pair (run u x) y

def AtSecond (m : ℕ) (v : Run n) (W : Run (m * n)) : Prop := ∀ (x : Reading m) (y : Reading n), run W (pair x y) = pair x (run v y)

theorem vec_pair (x : Reading m) (y : Reading n) (a : Fin (m * n)) : vec (pair x y) a = vec x (finProdFinEquiv.symm a).1 * vec y (finProdFinEquiv.symm a).2 / (1 + I) := by
  have := num_pairs [x] [y] a
  simpa [pairs, num] using this

theorem beside_mulVec (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) (a : Fin (m * n)) :
    (beside A B *ᵥ fun a => u (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm a).2) a = (A *ᵥ u) (finProdFinEquiv.symm a).1 * (B *ᵥ v) (finProdFinEquiv.symm a).2 := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [beside, submatrix_apply, kroneckerMap_apply, Equiv.symm_apply_apply]; ring

/-- a matrix on the two together is told by what it does to pairs -/
theorem told_by_pairs (A B : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (h : ∀ (x : Reading m) (y : Reading n), A *ᵥ vec (pair x y) = B *ᵥ vec (pair x y)) : A = B := by
  have fam : ∀ (F : Fam m) (G : Fam n), A *ᵥ num (pairs F G) = B *ᵥ num (pairs F G) := fun F G => by
    have one : ∀ x, A *ᵥ num (G.map (pair x)) = B *ᵥ num (G.map (pair x)) := fun x => by
      induction G with
      | nil => simp [num]
      | cons y G ih => simp only [num, List.map_cons, List.sum_cons, mulVec_add] at ih ⊢; rw [ih, h]
    induction F with
    | nil => simp [pairs, num]
    | cons x F ih => rw [show pairs (x :: F) G = G.map (pair x) ++ pairs F G from rfl, num_append, mulVec_add, mulVec_add, one, ih]
  have h2 : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  ext a b
  obtain ⟨F, hF⟩ := every_number (Pi.single (finProdFinEquiv.symm b).1 1); obtain ⟨G, hG⟩ := every_number (Pi.single (finProdFinEquiv.symm b).2 1)
  have e : num (pairs F G) = Pi.single b (4 / (1 + I)) := by
    funext c
    rw [num_pairs, hF, hG]
    by_cases hc : c = b
    · subst hc; simp; norm_num
    · have : ¬((finProdFinEquiv.symm c).1 = (finProdFinEquiv.symm b).1 ∧ (finProdFinEquiv.symm c).2 = (finProdFinEquiv.symm b).2) := fun e =>
        hc (finProdFinEquiv.symm.injective (Prod.ext e.1 e.2))
      rw [not_and_or] at this
      rcases this with h | h <;> simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hc, map_zero, mul_zero, zero_mul, zero_div]
  have := congrFun (fam F G) a
  rw [e, mulVec_single, mulVec_single] at this
  have c0 : (4 / (1 + I) : ℂ) ≠ 0 := div_ne_zero (by norm_num) h2
  simpa [c0, h2] using this

/-- **a run is at one place exactly when its matrix is that place's beside one** -/
theorem at_first_iff (u : Run m) (W : Run (m * n)) : AtFirst n u W ↔ mat1 W = beside (mat1 u) 1 := by
  have v : ∀ (x : Reading m) (y : Reading n), vec (pair (run u x) y) = beside (mat1 u) 1 *ᵥ vec (pair x y) := fun x y => by
    funext a
    have := beside_mulVec (mat1 u) (1 : Matrix (Fin n) (Fin n) ℂ) (vec x) (fun j => vec y j / (1 + I)) a
    rw [vec_pair, vec_run, show vec (pair x y) = fun a => vec x (finProdFinEquiv.symm a).1 * (vec y (finProdFinEquiv.symm a).2 / (1 + I)) from funext fun a => by rw [vec_pair]; ring, this, one_mulVec]; ring
  exact ⟨fun h => told_by_pairs _ _ fun x y => by rw [← vec_run, h, v], fun h x y => vec_injective (by rw [vec_run, h, v])⟩

theorem at_second_iff (w : Run n) (W : Run (m * n)) : AtSecond m w W ↔ mat1 W = beside 1 (mat1 w) := by
  have v : ∀ (x : Reading m) (y : Reading n), vec (pair x (run w y)) = beside 1 (mat1 w) *ᵥ vec (pair x y) := fun x y => by
    funext a
    have := beside_mulVec (1 : Matrix (Fin m) (Fin m) ℂ) (mat1 w) (fun i => vec x i / (1 + I)) (vec y) a
    rw [vec_pair, vec_run, show vec (pair x y) = fun a => (vec x (finProdFinEquiv.symm a).1 / (1 + I)) * vec y (finProdFinEquiv.symm a).2 from funext fun a => by rw [vec_pair]; ring, this, one_mulVec]; ring
  exact ⟨fun h => told_by_pairs _ _ fun x y => by rw [← vec_run, h, v], fun h x y => vec_injective (by rw [vec_run, h, v])⟩

/-- the knock on the two together is the knock at either one -/
theorem one_knock (m n : ℕ) : AtFirst n (knock m) (knock (m * n)) ∧ AtSecond m (knock n) (knock (m * n)) := by
  rw [at_first_iff, at_second_iff, mat1_knock, mat1_knock, mat1_knock]
  constructor
  · rw [show beside (I • (1 : Matrix (Fin m) (Fin m) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ) = beside (I • 1) ((1 : ℂ) • 1) by rw [one_smul], beside_smul, beside_one, mul_one]
  · rw [show beside (1 : Matrix (Fin m) (Fin m) ℂ) (I • (1 : Matrix (Fin n) (Fin n) ℂ)) = beside ((1 : ℂ) • 1) (I • 1) by rw [one_smul], beside_smul, beside_one, one_mul]

/-- a question at one place, asked of pairs, has the share it has there alone -/
theorem as_if_alone (N M : ℕ) (E : Event m) (Z : Event (m * n)) (h : asks M Z = beside (asks N E) 1) (F : State m) (G : State n) (hF : Live F) (hG : Live G) : share M Z (pairStates F G) = share N E F := by
  have := share_eq M Z (live_pairs hF hG)
  rw [h, density_pairs, beside_mul, Matrix.mul_one, beside_trace, (density_is hG).2, mul_one, ← share_eq N E hF] at this
  exact_mod_cast this

/-- **each run of either member is a run of the two together** -/
theorem first_is_there (n : ℕ) (u : Run m) : ∃ W : Run (m * n), AtFirst n u W := by
  induction u with
  | nil => exact ⟨[], fun x y => rfl⟩
  | cons s u ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ : ∃ V : Run (m * n), ∀ (x : Reading m) (y : Reading n), run V (pair x y) = pair (step (Movers.mv m) s x) y := by
      rcases s with r | j
      · have go : ∀ l : List (Fin n), l.Nodup → ∀ z : Reading (m * n), run (l.map fun j => Sum.inl (finProdFinEquiv (r, j))) z =
            fun a => if (finProdFinEquiv.symm a).1 = r ∧ (finProdFinEquiv.symm a).2 ∈ l then turn (z a) else z a := fun l => by
          induction l with
          | nil => intro _ z; funext a; simp [run, steps]
          | cons b l ih =>
            intro h z
            obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
            rw [List.map_cons, show run (Sum.inl (finProdFinEquiv (r, b)) :: l.map fun j => Sum.inl (finProdFinEquiv (r, j))) z = run (l.map fun j => Sum.inl (finProdFinEquiv (r, j))) (step (Movers.mv (m * n)) (.inl (finProdFinEquiv (r, b))) z) from rfl, ih h2]
            funext a
            obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
            simp only [Equiv.symm_apply_apply, step, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, List.mem_cons]
            by_cases q1 : i = r <;> by_cases q2 : c = b
            · subst q1 q2; simp [h1]
            · simp [q1, q2]
            · simp [q1]
            · simp [q1]
        refine ⟨(List.finRange n).map fun j => .inl (finProdFinEquiv (r, j)), fun x y => ?_⟩
        rw [go _ (List.nodup_finRange n)]; funext a
        simp only [List.mem_finRange, and_true, pair, step]
        split_ifs with q
        · exact (Function.iterate_succ_apply' turn _ _).symm.trans (Function.iterate_succ_apply turn _ _)
        · rfl
      · obtain ⟨V, hV⟩ := every_move_is_a_run ((finProdFinEquiv.symm.trans ((Movers.mv m j).prodCongr (Equiv.refl (Fin n)))).trans finProdFinEquiv)
        refine ⟨V, fun x y => ?_⟩
        rw [hV]; funext a; simp [pair, step]
    exact ⟨V ++ W, fun x y => by rw [run_append, hV, hW]; rfl⟩

theorem second_is_there (m : ℕ) (v : Run n) : ∃ W : Run (m * n), AtSecond m v W := by
  induction v with
  | nil => exact ⟨[], fun x y => rfl⟩
  | cons s v ih =>
    obtain ⟨W, hW⟩ := ih
    have back : ∀ p q : Place, turn (turn^[3 * knocks p] q) = turn^[3 * knocks (turn p)] q := by decide
    obtain ⟨V, hV⟩ : ∃ V : Run (m * n), ∀ (x : Reading m) (y : Reading n), run V (pair x y) = pair x (step (Movers.mv n) s y) := by
      rcases s with r | j
      · have go : ∀ l : List (Fin m), l.Nodup → ∀ z : Reading (m * n), run (l.map fun i => Sum.inl (finProdFinEquiv (i, r))) z =
            fun a => if (finProdFinEquiv.symm a).1 ∈ l ∧ (finProdFinEquiv.symm a).2 = r then turn (z a) else z a := fun l => by
          induction l with
          | nil => intro _ z; funext a; simp [run, steps]
          | cons b l ih =>
            intro h z
            obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
            rw [List.map_cons, show run (Sum.inl (finProdFinEquiv (b, r)) :: l.map fun i => Sum.inl (finProdFinEquiv (i, r))) z = run (l.map fun i => Sum.inl (finProdFinEquiv (i, r))) (step (Movers.mv (m * n)) (.inl (finProdFinEquiv (b, r))) z) from rfl, ih h2]
            funext a
            obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
            simp only [Equiv.symm_apply_apply, step, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, List.mem_cons]
            by_cases q1 : i = b <;> by_cases q2 : c = r
            · subst q1 q2; simp [h1]
            · simp [q2]
            · simp [q1, q2]
            · simp [q2]
        refine ⟨(List.finRange m).map fun i => .inl (finProdFinEquiv (i, r)), fun x y => ?_⟩
        rw [go _ (List.nodup_finRange m)]; funext a
        simp only [List.mem_finRange, true_and, pair, step]
        split_ifs with q
        · exact back _ _
        · rfl
      · obtain ⟨V, hV⟩ := every_move_is_a_run ((finProdFinEquiv.symm.trans ((Equiv.refl (Fin m)).prodCongr (Movers.mv n j))).trans finProdFinEquiv)
        refine ⟨V, fun x y => ?_⟩
        rw [hV]; funext a; simp [pair, step]
    exact ⟨V ++ W, fun x y => by rw [run_append, hV, hW]; rfl⟩

/-- **K4. Two members of one context** -/
structure K4 (m n : ℕ) : Prop extends TwoPlaces m n where
  /-- **each run of either member is a run of the two together,** and it is one exactly when its matrix is that member's beside one -/
  is_there : (∀ u : Run m, ∃ W : Run (m * n), AtFirst n u W) ∧ ∀ v : Run n, ∃ W : Run (m * n), AtSecond m v W
  is_beside_one : (∀ (u : Run m) (W : Run (m * n)), AtFirst n u W ↔ mat1 W = beside (mat1 u) 1) ∧ ∀ (v : Run n) (W : Run (m * n)), AtSecond m v W ↔ mat1 W = beside 1 (mat1 v)
  /-- the knock of the two together is the knock at either one -/
  one_knock : AtFirst n (knock m) (knock (m * n)) ∧ AtSecond m (knock n) (knock (m * n))
  /-- where one run is at the first and one at the second, all is the same whichever goes first, on pairs or not, and so is every bill after -/
  one_bill : ∀ (u : Run m) (v : Run n) (U V : Run (m * n)), AtFirst n u U → AtSecond m v V → ∀ z : Reading (m * n), run (U ++ V) z = run (V ++ U) z ∧
    ∀ (t : Run (m * n)) (e : Reading (m * n)), alike e (run (U ++ V ++ t) z) = alike e (run (V ++ U ++ t) z)
  /-- a question at one member, asked of pairs, has the share that it has there alone -/
  as_if_alone : ∀ (N M : ℕ) (E : Event m) (Z : Event (m * n)), asks M Z = beside (asks N E) 1 → ∀ (F : State m) (G : State n), Live F → Live G → share M Z (pairStates F G) = share N E F

theorem k4 (m n : ℕ) : K4 m n where
  toTwoPlaces := two_places m n
  is_there := ⟨first_is_there n, second_is_there m⟩
  is_beside_one := ⟨at_first_iff, at_second_iff⟩
  one_knock := one_knock m n
  one_bill u v U V hU hV z := by
    have e : run (U ++ V) z = run (V ++ U) z := vec_injective (by
      rw [vec_run, vec_run, mat1_append, mat1_append, (at_first_iff u U).mp hU, (at_second_iff v V).mp hV, beside_mul, beside_mul]; simp)
    exact ⟨e, fun t e' => by rw [run_append (U ++ V), e, ← run_append]⟩
  as_if_alone := as_if_alone

/-! ## 6. K5, the event -/

/-- the families the branches make of the families of a state -/
def made (E : Event n) (F : State n) : State n := E.flatMap fun S => F.map (after S)

/-- the event, the first part of K5. `N` is how many times nothing is taken beside it -/
structure TheEvent (n : ℕ) : Prop where
  /-- its share is a trace: of the state with what it asks, and of what it does to the state -/
  share_is : ∀ (N : ℕ) (E : Event n) (F : State n), Live F → ((share N E F : ℝ) : ℂ) = (density F * asks N E).trace ∧ ((share N E F : ℝ) : ℂ) = (act N E (density F)).trace
  /-- what it does to a state is the state its branches make, as often as its share -/
  made_is : ∀ (N : ℕ) (E : Event n) (F : State n), Live F → act N E (density F) = ((share N E F : ℝ) : ℂ) • density (made E F)
  /-- no share is more than the whole exactly when what it asks lies between nought and one; every share is the whole exactly when it asks one -/
  no_more : ∀ (N : ℕ) (E : Event n), ((∀ F, Live F → share N E F ≤ 1) ↔ (1 - asks N E).PosSemidef) ∧ (asks N E).PosSemidef
  whole : ∀ (N : ℕ) (E : Event n), (∀ F, Live F → share N E F = 1) ↔ asks N E = 1
  /-- **it can be done beside anything, which is let be, and there too it keeps what is positive positive** -/
  beside_any : ∀ (k N : ℕ) (E : Event n), 1 ≤ N → ∃ (M : ℕ) (Z : Event (k * n)), 1 ≤ M ∧ (∀ X Y, act M Z (beside X Y) = beside X (act N E Y)) ∧ asks M Z = beside 1 (asks N E) ∧
    ∀ R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ, R.PosSemidef → (act M Z R).PosSemidef

theorem the_event (n : ℕ) : TheEvent n := by
  have herm : ∀ N (E : Event n), (1 - asks N E).IsHermitian := fun N E => isHermitian_one.sub (asks_pos N E).1
  have no_more : ∀ (N : ℕ) (E : Event n), (∀ F, Live F → share N E F ≤ 1) ↔ (1 - asks N E).PosSemidef := fun N E => by
    refine ⟨fun h => form_tells _ (herm N E) fun P => ?_, fun h F hF => ?_⟩
    · rcases eq_or_ne (num P) 0 with h0 | h0
      · simp [h0]
      · rw [single_state N E P h0]; exact mul_nonneg (by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _) (by linarith [h [P] ⟨P, by simp, h0⟩])
    · obtain ⟨t, p, ht⟩ := live_pos hF
      have : ∀ F : State n, 0 ≤ (raw F * (1 - asks N E)).trace.re := fun F => by
        induction F with
        | nil => simp [raw]
        | cons P F ih =>
          rw [show raw (P :: F) = vecMulVec (num P) (star (num P)) + raw F from rfl, Matrix.add_mul, trace_add, add_re, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
          exact add_nonneg (Complex.le_def.mp (h.dotProduct_mulVec_nonneg (num P))).1 ih
      have h2 := this F
      have h3 : (raw F * (1 - asks N E)).trace.re = t * (1 - share N E F) := by
        have : raw F = (t : ℂ) • density F := by rw [density, ht, smul_smul, mul_inv_cancel₀ (by exact_mod_cast p.ne'), one_smul]
        rw [this, Matrix.smul_mul, trace_smul, smul_eq_mul, re_ofReal_mul, Matrix.mul_sub, Matrix.mul_one, trace_sub, (density_is hF).2, sub_re, ← share_is N E hF]; simp
      rw [h3] at h2
      linarith [(mul_nonneg_iff_of_pos_left p).mp h2]
  refine ⟨fun N E F h => ⟨share_eq N E h, by rw [share_act]; exact share_eq N E h⟩, fun N E F h => ?_, fun N E => ⟨no_more N E, asks_pos N E⟩, fun N E => ⟨fun h => ?_, fun h F hF => ?_⟩, fun k N E hN => ?_⟩
  · have s : sweep E (density F) = (raw F).trace⁻¹ • sweep E (raw F) := by
      rw [density]; generalize (raw F).trace⁻¹ = c
      unfold sweep
      induction E with
      | nil => simp
      | cons S E ih => simp only [List.map_cons, List.sum_cons, smul_add]; rw [ih, Matrix.mul_smul, Matrix.smul_mul]
    have r : raw (made E F) = sweep E (raw F) := by
      clear s
      induction E with
      | nil => rfl
      | cons S E ih => rw [show made (S :: E) F = F.map (after S) ++ made E F from rfl, raw_append, ih, raw_after]; rfl
    rw [share_eq N E h, ← share_act, show density (made E F) = (sweep E (raw F)).trace⁻¹ • sweep E (raw F) by rw [density, r], act, s, trace_smul, trace_smul]
    rcases eq_or_ne (sweep E (raw F)).trace 0 with h0 | h0
    · have : (sweep E (raw F)).PosSemidef := r ▸ raw_pos _
      rw [this.trace_eq_zero_iff.mp h0]; simp
    · simp only [smul_smul, smul_eq_mul]; congr 1; field_simp
  · have a := (no_more N E).mp fun F hF => (h F hF).le
    have b : (asks N E - 1).PosSemidef := form_tells _ (by rw [← neg_sub]; exact (herm N E).neg) fun P => by
      rcases eq_or_ne (num P) 0 with h0 | h0
      · simp [h0]
      · rw [← neg_sub, neg_mulVec, dotProduct_neg, neg_re, single_state N E P h0, h [P] ⟨P, by simp, h0⟩]; simp
    have : (1 - asks N E).trace = 0 := by
      refine le_antisymm ?_ a.trace_nonneg
      have := b.trace_nonneg
      rw [← neg_sub, trace_neg] at this
      exact neg_nonneg.mp this
    exact (sub_eq_zero.mp (a.trace_eq_zero_iff.mp this)).symm
  · have := share_eq N E hF
    rw [h, Matrix.mul_one, (density_is hF).2] at this; exact_mod_cast this
  · obtain ⟨Z, h1, h2⟩ := both_events ([nothing] : Event k) E
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    refine ⟨4 * N, Z, by omega, fun X Y => ?_, ?_, fun R hR => act_pos _ _ R hR⟩
    · rw [act, act, h2, smul_smul, show beside X ((N : ℂ)⁻¹ • sweep E Y) = beside ((1 : ℂ) • X) ((N : ℂ)⁻¹ • sweep E Y) by rw [one_smul], beside_smul]
      rw [show sweep ([nothing] : Event k) X = X by simp [sweep, mat_nothing]]; congr 1; push_cast; rw [mul_inv]; ring
    · rw [asks, asks, h1, smul_smul, show beside (1 : Matrix (Fin k) (Fin k) ℂ) ((N : ℂ)⁻¹ • weigh E) = beside ((1 : ℂ) • 1) ((N : ℂ)⁻¹ • weigh E) by rw [one_smul], beside_smul]
      rw [show weigh ([nothing] : Event k) = 1 by simp [weigh, mat_nothing]]; congr 1; push_cast; rw [mul_inv]; ring

/-- the maps of `n` rings' matrices -/
abbrev Maps (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ

/-- a map done beside `k` rings that are let be -/
def besideMap (k : ℕ) (Φ : Maps n) : Maps (k * n) where
  toFun R := of fun a b => Φ (of fun i j => R (finProdFinEquiv ((finProdFinEquiv.symm a).1, i)) (finProdFinEquiv ((finProdFinEquiv.symm b).1, j))) (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
  map_add' R R' := by
    ext a b
    exact congrFun (congrFun (Φ.map_add (of fun i j => R (finProdFinEquiv ((finProdFinEquiv.symm a).1, i)) (finProdFinEquiv ((finProdFinEquiv.symm b).1, j)))
      (of fun i j => R' (finProdFinEquiv ((finProdFinEquiv.symm a).1, i)) (finProdFinEquiv ((finProdFinEquiv.symm b).1, j)))) (finProdFinEquiv.symm a).2) (finProdFinEquiv.symm b).2
  map_smul' c R := by
    ext a b
    exact congrFun (congrFun (Φ.map_smul c (of fun i j => R (finProdFinEquiv ((finProdFinEquiv.symm a).1, i)) (finProdFinEquiv ((finProdFinEquiv.symm b).1, j)))) (finProdFinEquiv.symm a).2) (finProdFinEquiv.symm b).2

/-- positive, beside every number of rings -/
def Positive (Φ : Maps n) : Prop := ∀ (k : ℕ) (R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ), R.PosSemidef → (besideMap k Φ R).PosSemidef

theorem besideMap_beside (Φ : Maps n) (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : besideMap k Φ (beside X Y) = beside X (Φ Y) := by
  ext a b
  have : (of fun i j => beside X Y (finProdFinEquiv ((finProdFinEquiv.symm a).1, i)) (finProdFinEquiv ((finProdFinEquiv.symm b).1, j)) : Matrix (Fin n) (Fin n) ℂ) =
      X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 • Y := by ext i j; simp [beside]
  show Φ (of fun i j => _) _ _ = _
  rw [this, Φ.map_smul]; simp [beside]

/-- **what is done beside rings that are let be is settled by what it does on pairs** -/
theorem settled_on_pairs {V : Type} [AddCommMonoid V] [Module ℂ V] (f g : Matrix (Fin (k * n)) (Fin (k * n)) ℂ →ₗ[ℂ] V)
    (h : ∀ (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), f (beside X Y) = g (beside X Y)) : f = g :=
  LinearMap.ext_on (two_places k n).everything (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

/-- to turn by `W` and back -/
def round (W : Matrix (Fin n) (Fin n) ℂ) : Maps n where
  toFun X := W * X * Wᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem beside_sum {ι : Type} (s : Finset ι) (X : Matrix (Fin k) (Fin k) ℂ) (f : ι → Matrix (Fin n) (Fin n) ℂ) : beside X (∑ i ∈ s, f i) = ∑ i ∈ s, beside X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [beside_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, beside_add_right, ih]

/-- branches that add up make a map that is positive beside every number of rings -/
theorem branches_positive {ι : Type} [Fintype ι] (Φ : Maps n) (K : ι → Matrix (Fin n) (Fin n) ℂ) (h : ∀ X, Φ X = ∑ z, K z * X * (K z)ᴴ) : Positive Φ := fun k R hR => by
  have e : besideMap k Φ = ∑ z, round (beside 1 (K z)) := settled_on_pairs _ _ fun X Y => by
    rw [besideMap_beside, h, LinearMap.sum_apply, beside_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    show _ = beside 1 (K z) * beside X Y * (beside 1 (K z))ᴴ
    rw [beside_star, beside_mul, beside_mul, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  rw [e, LinearMap.sum_apply]
  exact posSemidef_sum _ fun z _ => hR.mul_mul_conjTranspose_same _

/-- **one family tells.** Beside as many rings again there is one family on which any map is tried: what it makes of it is positive exactly when the map is positive beside every number of rings -/
theorem one_family_tells (hn : 1 ≤ n) : ∃ D : Fam (n * n), Live [D] ∧ ∀ Φ : Maps n, (besideMap n Φ (density [D])).PosSemidef ↔ Positive Φ := by
  obtain ⟨D, hD⟩ := every_number fun a : Fin (n * n) => if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm a).2 then (1 : GaussianInt) else 0
  have live : Live [D] := ⟨D, by simp, fun h => by
    have := congrFun h (finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩)); rw [hD] at this; simp at this⟩
  refine ⟨D, live, fun Φ => ⟨fun h => ?_, fun h => h n _ (density_is live).1⟩⟩
  obtain ⟨t, p, ht⟩ := live_pos live
  have val_D : ∀ q i : Fin n, num D (finProdFinEquiv (q, i)) = if q = i then 2 else 0 := fun q i => by rw [hD]; simp only [Equiv.symm_apply_apply]; split <;> simp
  have dens : density [D] = (t : ℂ)⁻¹ • vecMulVec (num D) (star (num D)) := by rw [density, ht]; simp [raw]
  let c : ℝ := t⁻¹ * 4
  have hc : 0 < c := by positivity
  -- what the map makes of each unit matrix stands in what it makes of this one state
  have table : ∀ q r i j : Fin n, besideMap n Φ (density [D]) (finProdFinEquiv (q, i)) (finProdFinEquiv (r, j)) = (c : ℂ) * Φ (single q r 1) i j := fun q r i j => by
    have e : (of fun i j => density [D] (finProdFinEquiv (q, i)) (finProdFinEquiv (r, j)) : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • single q r 1 := by
      ext i j
      rw [of_apply, dens, Matrix.smul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, val_D, val_D, single_apply]
      by_cases h1 : q = i <;> by_cases h2 : r = j <;> (simp [h1, h2, c]; try norm_num)
    show Φ (of fun i' j' => density [D] (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (q, i))).1, i')) (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (r, j))).1, j')))
      (finProdFinEquiv.symm (finProdFinEquiv (q, i))).2 (finProdFinEquiv.symm (finProdFinEquiv (r, j))).2 = _
    simp only [Equiv.symm_apply_apply]
    rw [e, Φ.map_smul]; rfl
  obtain ⟨B, hB⟩ := root _ h
  let s : ℂ := ((Real.sqrt c⁻¹ : ℝ) : ℂ)
  have hs : s * star s = (c : ℂ)⁻¹ := by
    simp only [s, star_def, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hc.le), ofReal_inv]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine branches_positive Φ (fun z : Fin (n * n) => s • (of fun i q => star (B z (finProdFinEquiv (q, i))) : Matrix (Fin n) (Fin n) ℂ)) fun X => ?_
  have unit : ∀ q r i j : Fin n, Φ (single q r 1) i j = (c : ℂ)⁻¹ * ∑ z, star (B z (finProdFinEquiv (q, i))) * B z (finProdFinEquiv (r, j)) := fun q r i j => by
    have := table q r i j
    rw [← hB, mul_apply] at this
    simp only [conjTranspose_apply] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have split : Φ X = ∑ q, ∑ r, X q r • Φ (single q r 1) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Φ.map_smul, smul_single, smul_eq_mul, mul_one]
  ext i j
  have lhs : Φ X i j = ∑ z, ∑ r, ∑ q, (c : ℂ)⁻¹ * (star (B z (finProdFinEquiv (q, i))) * X q r * B z (finProdFinEquiv (r, j))) := by
    rw [split, Matrix.sum_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_))
    ring
  rw [lhs, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, smul_mul_smul_comm, hs, Matrix.smul_apply, smul_eq_mul, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [of_apply, conjTranspose_apply, star_star]

/-- an event done beside rings that are let be tells nothing on them, where its share is the whole -/
theorem let_be (N : ℕ) (E : Event n) (h : asks N E = 1) (Ψ : Matrix (Fin (k * n)) (Fin (k * n)) ℂ →ₗ[ℂ] Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (hΨ : ∀ X Y, Ψ (beside X Y) = beside X (act N E Y))
    (R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (X : Matrix (Fin k) (Fin k) ℂ) : (Ψ R * beside X 1).trace = (R * beside X 1).trace := by
  have := settled_on_pairs ((traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulRight ℂ (beside X (1 : Matrix (Fin n) (Fin n) ℂ))) ∘ₗ Ψ) ((traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulRight ℂ (beside X (1 : Matrix (Fin n) (Fin n) ℂ)))) fun X' Y => by
    show (Ψ (beside X' Y) * beside X 1).trace = (beside X' Y * beside X 1).trace
    rw [hΨ, beside_mul, beside_mul, beside_trace, beside_trace, Matrix.mul_one, Matrix.mul_one]
    congr 1
    have := trace_sweep E Y
    rw [act, trace_smul, this, ← trace_smul, ← Matrix.mul_smul]
    show (Y * asks N E).trace = _
    rw [h, Matrix.mul_one]
  exact congrFun (congrArg DFunLike.coe this) R

theorem beside_pos {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : (beside A B).PosSemidef := by
  obtain ⟨X, rfl⟩ := root A hA; obtain ⟨Y, rfl⟩ := root B hB
  rw [← beside_mul, ← beside_star]; exact posSemidef_conjTranspose_mul_self _

/-- where an event returns no more than the whole on every state, it returns no more beside any number of rings. So too with the whole -/
theorem no_more_beside (N M : ℕ) (E : Event n) (Z : Event (k * n)) (h : asks M Z = beside 1 (asks N E)) :
    ((∀ F, Live F → share N E F ≤ 1) → ∀ Q, Live Q → share M Z Q ≤ 1) ∧ ((∀ F, Live F → share N E F = 1) → ∀ Q, Live Q → share M Z Q = 1) := by
  constructor
  · intro a
    refine ((the_event (k * n)).no_more M Z).1.mpr ?_
    have := beside_pos (PosSemidef.one (n := Fin k) (R := ℂ)) (((the_event n).no_more N E).1.mp a)
    have e := beside_add_right (1 : Matrix (Fin k) (Fin k) ℂ) (1 - asks N E) (asks N E)
    rw [sub_add_cancel, beside_one] at e
    rw [h, e, add_sub_cancel_right]; exact this
  · intro a
    refine ((the_event (k * n)).whole M Z).mpr ?_
    rw [h, ((the_event n).whole N E).mp a, beside_one]

/-- and it raises no trace -/
theorem raises_no_trace (N : ℕ) (E : Event n) (h : ∀ F, Live F → share N E F ≤ 1) (R : Matrix (Fin n) (Fin n) ℂ) (hR : R.PosSemidef) : (act N E R).trace.re ≤ R.trace.re := by
  have p := ((the_event n).no_more N E).1.mp h
  obtain ⟨B, rfl⟩ := root R hR
  have t : (act N E (Bᴴ * B)).trace = (Bᴴ * B * asks N E).trace := by rw [act, trace_smul, trace_sweep, asks, Matrix.mul_smul, trace_smul]
  have := (Complex.le_def.mp (p.mul_mul_conjTranspose_same B).trace_nonneg).1
  rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, trace_sub, sub_re, ← t] at this
  simpa using this

/-- **K5. An event, done beside anything** -/
structure K5 (n : ℕ) : Prop extends TheEvent n where
  /-- **beside as many rings again there is one family on which any map is tried:** what the map makes of it is positive exactly when the map is positive beside every number of rings -/
  one_family_tells : 1 ≤ n → ∃ D : Fam (n * n), Live [D] ∧ ∀ Φ : Maps n, (besideMap n Φ (density [D])).PosSemidef ↔ Positive Φ
  /-- what is done beside rings that are let be is settled by what it does on pairs, and where its share is the whole it tells nothing on them -/
  let_be : ∀ (k N : ℕ) (E : Event n), asks N E = 1 → ∀ Ψ : Matrix (Fin (k * n)) (Fin (k * n)) ℂ →ₗ[ℂ] Matrix (Fin (k * n)) (Fin (k * n)) ℂ, (∀ X Y, Ψ (beside X Y) = beside X (act N E Y)) →
    ∀ (R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (X : Matrix (Fin k) (Fin k) ℂ), (Ψ R * beside X 1).trace = (R * beside X 1).trace
  /-- an event that returns no more than the whole on any state returns no more beside any number of rings, and raises no trace -/
  no_more_beside : ∀ (k N M : ℕ) (E : Event n) (Z : Event (k * n)), asks M Z = beside 1 (asks N E) →
    ((∀ F, Live F → share N E F ≤ 1) → ∀ Q, Live Q → share M Z Q ≤ 1) ∧ ((∀ F, Live F → share N E F = 1) → ∀ Q, Live Q → share M Z Q = 1)
  raises_no_trace : ∀ (N : ℕ) (E : Event n), (∀ F, Live F → share N E F ≤ 1) → ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (act N E R).trace.re ≤ R.trace.re

theorem k5 (n : ℕ) : K5 n where
  toTheEvent := the_event n
  one_family_tells := one_family_tells
  let_be k N E h Ψ hΨ R X := let_be N E h Ψ hΨ R X
  no_more_beside k N M E Z h := no_more_beside N M E Z h
  raises_no_trace := raises_no_trace

/-! ## 7. The closing theorem -/

/-- **The closing theorem.** On a page of `n` rings -/
structure Closing (n : ℕ) : Prop where
  /-- every state is a density, and every density is approached by states -/
  states : (∀ F : State n, Live F → (density F).PosSemidef ∧ (density F).trace = 1) ∧
    ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ.trace = 1 → ∀ δ : ℝ, 0 < δ → ∃ F : State n, Live F ∧ ∀ a b, ‖density F a b - ρ a b‖ < δ
  /-- every share is the trace of a density with what is asked -/
  shares : ∀ (N : ℕ) (E : Event n) (F : State n), Live F → ((share N E F : ℝ) : ℂ) = (density F * asks N E).trace
  /-- every measurement is approached by one whose shares add up to one on every state, on all states at once -/
  measurements : ∀ (k : ℕ) (A : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ), (∀ x, (A x).PosSemidef) → ∑ x, A x = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (E : Fin (k + 1) → Event n), 1 ≤ N ∧ (∀ F, Live F → ∑ x, share N (E x) F = 1) ∧
      (∀ x a b, ‖asks N (E x) a b - A x a b‖ < δ) ∧ ∀ F, Live F → ∀ x, |share N (E x) F - (density F * A x).trace.re| < δ
  /-- and every channel by an event whose share is the whole on every state, on all states at once -/
  channels : ∀ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (E : Event n), 1 ≤ N ∧ (∀ F, Live F → share N E F = 1) ∧ ∀ F, Live F → ∀ a b, ‖act N E (density F) a b - (∑ i, K i * density F * (K i)ᴴ) a b‖ < δ

theorem closing (n : ℕ) : Closing n := by
  refine ⟨⟨fun F h => density_is h, Simple.every_state⟩, fun N E F h => share_eq N E h, fun k A hA h1 δ hδ => ?_, fun r K hK δ hδ => ?_⟩
  · choose C hC using fun x => root (A x) (hA x)
    obtain ⟨N, E, h2, h3, h4, h5⟩ := Simple.approached (joined n) k 1 (fun x _ => C x) (by simpa [hC] using h1) (δ / (n + 1)) (by positivity)
    have le : δ / (n + 1) ≤ δ := div_le_self hδ.le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    refine ⟨N, E, h2, h3, fun x a b => ?_, fun F hF x => ?_⟩
    · have := h4 x a b; simp only [Finset.univ_unique, Finset.sum_singleton, hC] at this; exact this.trans_le le
    · have e : share N (E x) F - (density F * A x).trace.re = (∑ a, (act N (E x) (density F) a a - (∑ i : Fin 1, C x * density F * (C x)ᴴ) a a)).re := by
        have t1 : share N (E x) F = (act N (E x) (density F)).trace.re := by rw [share_act, share_is N (E x) hF]
        have t2 : (density F * A x).trace = (C x * density F * (C x)ᴴ).trace := by rw [← hC x, trace_mul_comm (density F), trace_mul_comm (C x * density F), Matrix.mul_assoc]
        rw [Finset.sum_sub_distrib, sub_re, t1, t2]; simp [trace]
      have b : ∀ a : Fin n, ‖act N (E x) (density F) a a - (∑ i : Fin 1, C x * density F * (C x)ᴴ) a a‖ < δ / (n + 1) := fun a => h5 F hF x a a
      rw [e]
      refine (abs_re_le_norm _).trans_lt ((norm_sum_le _ _).trans_lt ?_)
      have := Finset.sum_le_sum fun (a : Fin n) (_ : a ∈ Finset.univ) => (b a).le
      refine this.trans_lt ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · obtain ⟨N, E, h2, h3, -, h5⟩ := Simple.approached (joined n) 0 r (fun _ => K) (by simpa using hK) δ hδ
    exact ⟨N, E 0, h2, fun F hF => by have := h3 F hF; rw [Fin.sum_univ_one] at this; exact this, fun F hF => h5 F hF 0⟩

/-! ## 8. All of it, of the one page -/

/-- **K1 to K5 and the closing theorem,** for any movers that together make every exchange, and for any number of rings -/
theorem the_stages (m n : ℕ) : K1 n ∧ K2 n ∧ K3 (m := m) n ∧ K4 m n ∧ K5 n ∧ Closing n := ⟨k1 n, k2 n, k3 n, k4 m n, k5 n, closing n⟩

omit [Movers] in
/-- **and so of the page with a mover for each two of its rings** -/
theorem the_minimal_page_has_them_all (m n : ℕ) : letI := aMoverForEachTwo; K1 n ∧ K2 n ∧ K3 (m := m) n ∧ K4 m n ∧ K5 n ∧ Closing n := letI := aMoverForEachTwo; the_stages m n

end Minimal.Stages
#print axioms Minimal.Stages.a_whole_trial
#print axioms Minimal.Stages.k1
#print axioms Minimal.Stages.k2
#print axioms Minimal.Stages.k3
#print axioms Minimal.Stages.k4
#print axioms Minimal.Stages.k5
#print axioms Minimal.Stages.closing
#print axioms Minimal.Stages.the_stages
#print axioms Minimal.Stages.the_minimal_page_has_them_all
