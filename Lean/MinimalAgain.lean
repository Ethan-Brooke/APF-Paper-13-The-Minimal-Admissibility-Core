/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.Logic.Equiv.Fin.Basic

/-!
**Measure, mix, and measure again, on the small page.** On the page of rings, movers and a book, with whatever the reference reads.

Some rings are the ways. Others are spare, one for each measurement. A launch does a run on the ways, says on a spare ring which branch it was, and records that ring. Then the next run and the next spare ring, as often as one likes. At the end the ways are tested against another launch, and recorded.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Simple (Bits turn Step step steps score self done raw Ms ρ after)

variable {n m k M : ℕ} (σ : Fin m → Equiv.Perm (Fin k)) (θ : Fin M → Equiv.Perm (Fin (n + 1))) (way : Fin k → Fin n) (J : Fin m → Fin M)

/-- the page has the ways among its rings, and a mover for each of theirs, that moves nothing else, and so not the reference -/
structure Fits : Prop where
  apart : Function.Injective way
  moves : ∀ j a, θ (J j) (way a).succ = (way (σ j a)).succ
  leaves : ∀ j r, (∀ a, r ≠ (way a).succ) → θ (J j) r = r

/-- the line of the page that does a step of the ways -/
def lineOf : Step k m → Line n M
  | .inl a => .hold (.inl (way a).succ)
  | .inr j => .hold (.inr (J j))

/-- what the ways read -/
def atWays (P : Page n) : Bits k := fun a => P.reads (way a)

/-- every output of some rings has no record -/
def Clear (P : Page n) (r : Fin n) : Prop := ∀ o ∈ P.book, o.1 ≠ r

/-! ## 1. Lines that are not stopped -/

theorem a_turn (P : Page n) (r : Fin n) (h : Clear P r) :
    (cross θ (.hold (.inl r.succ)) P).reads = Function.update P.reads r (turn (P.reads r)) ∧ (cross θ (.hold (.inl r.succ)) P).book = P.book := by
  have e : cross θ (.hold (.inl r.succ)) P = { P with ring := step θ (.inl r.succ) P.ring } :=
    if_neg fun ⟨o, ho, q⟩ => q.elim (fun q => Fin.succ_ne_zero r (show (0 : Fin (n + 1)) = r.succ from q).symm) fun q => h o ho (Fin.succ_injective _ q)
  rw [e]; refine ⟨?_, rfl⟩
  funext a
  show told (if (0 : Fin (n + 1)) = r.succ then turn (P.ring 0) else P.ring 0) (if a.succ = r.succ then turn (P.ring a.succ) else P.ring a.succ) = _
  rw [if_neg (Fin.succ_ne_zero r).symm]
  by_cases q : a = r
  · subst q; rw [if_pos rfl, Function.update_self]; exact told_turn _ _
  · rw [if_neg fun e => q (Fin.succ_injective _ e), Function.update_of_ne q]; rfl

variable {σ θ way J} in
/-- **a run of the ways does on the page what it does in the model,** does nothing to any other ring, and records nothing -/
theorem a_run_of_the_ways (f : Fits σ θ way J) (u : List (Step k m)) : ∀ P : Page n, (∀ a, Clear P (way a)) →
    atWays way (run θ (u.map (lineOf way J)) P) = steps σ u (atWays way P) ∧ (∀ r, (∀ a, r ≠ way a) → (run θ (u.map (lineOf way J)) P).reads r = P.reads r) ∧ (run θ (u.map (lineOf way J)) P).book = P.book := by
  induction u with
  | nil => exact fun P _ => ⟨rfl, fun _ _ => rfl, rfl⟩
  | cons s u ih =>
    intro P c
    have one : atWays way (cross θ (lineOf way J s) P) = step σ s (atWays way P) ∧ (∀ r, (∀ a, r ≠ way a) → (cross θ (lineOf way J s) P).reads r = P.reads r) ∧ (cross θ (lineOf way J s) P).book = P.book := by
      cases s with
      | inl b =>
        obtain ⟨t1, t2⟩ := a_turn θ P (way b) (c b)
        refine ⟨?_, fun r hr => ?_, t2⟩
        · funext a; show (cross θ (.hold (.inl (way b).succ)) P).reads (way a) = _
          rw [t1]; by_cases q : a = b
          · subst q; simp [step, atWays]
          · rw [Function.update_of_ne fun e => q (f.apart e)]; simp [step, atWays, q]
        · show (cross θ (.hold (.inl (way b).succ)) P).reads r = _
          rw [t1, Function.update_of_ne (hr b)]
      | inr j =>
        have ns : ¬ Stopped θ P.book (.hold (.inr (J j))) := by
          rintro ⟨o, ho, q | q⟩
          · exact q (f.leaves j _ fun a => (Fin.succ_ne_zero _).symm)
          · exact q (f.leaves j _ fun a e => c a o ho (Fin.succ_injective _ e))
        have e : cross θ (lineOf way J (.inr j)) P = { P with ring := step θ (.inr (J j)) P.ring } := if_neg ns
        rw [e]; refine ⟨?_, fun r hr => ?_, rfl⟩
        · funext a; show told (P.ring (θ (J j) 0)) (P.ring (θ (J j) (way a).succ)) = _; rw [f.leaves j 0 fun a => (Fin.succ_ne_zero _).symm, f.moves]; rfl
        · show told (P.ring (θ (J j) 0)) (P.ring (θ (J j) r.succ)) = _; rw [f.leaves j 0 fun a => (Fin.succ_ne_zero _).symm, f.leaves j _ fun a e => hr a (Fin.succ_injective _ e)]; rfl
    obtain ⟨o1, o2, o3⟩ := one
    obtain ⟨a1, a2, a3⟩ := ih (cross θ (lineOf way J s) P) fun a o ho => c a o (o3 ▸ ho)
    exact ⟨a1.trans (by rw [o1]; rfl), fun r hr => (a2 r hr).trans (o2 r hr), a3.trans o3⟩

/-- some outputs recorded one after another: each that stands marked is in the book after, and nothing is moved -/
theorem record_all (L : List (Output n)) : ∀ P : Page n, (run θ (L.map .record) P).reads = P.reads ∧ (run θ (L.map .record) P).book = P.book ∪ L.toFinset.filter fun o => P.shows o = true := by
  induction L with
  | nil => intro P; simp
  | cons o L ih =>
    intro P
    have e : cross θ (.record o) P = if P.shows o then { P with book := insert o P.book } else P := if_neg fun h => h
    obtain ⟨i1, i2⟩ := ih (cross θ (.record o) P)
    rw [List.map_cons, run_cons]
    have same : (cross θ (.record o) P).reads = P.reads := by rw [e]; split_ifs <;> rfl
    have shows' : ∀ q, (cross θ (.record o) P).shows q = P.shows q := fun q => by unfold Page.shows; rw [same]
    refine ⟨i1.trans same, i2.trans ?_⟩
    simp only [shows']; rw [e]
    ext q
    split_ifs with d
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.toFinset_cons]
      constructor
      · rintro ((rfl | h) | h); exacts [.inr ⟨.inl rfl, d⟩, .inl h, .inr ⟨.inr h.1, h.2⟩]
      · rintro (h | ⟨rfl | h, w⟩); exacts [.inl (.inr h), .inl (.inl rfl), .inr ⟨h, w⟩]
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.toFinset_cons]
      constructor
      · rintro (h | h); exacts [.inl h, .inr ⟨.inr h.1, h.2⟩]
      · rintro (h | ⟨rfl | h, w⟩); exacts [.inl h, absurd w d, .inr ⟨h, w⟩]

/-! ## 2. One measurement, and any number -/

/-- **one measurement in a launch:** a run on the ways, the spare ring turned half round if the branch is the second, and both its outputs recorded -/
structure Measured (n k m : ℕ) where
  run : List (Step k m)
  spare : Fin n
  second : Bool

def itsLines (T : Measured n k m) : List (Line n M) :=
  T.run.map (lineOf way J) ++ ((if T.second then [.hold (.inl T.spare.succ), .hold (.inl T.spare.succ)] else []) ++ [(T.spare, false), (T.spare, true)].map .record)

/-- the record that it leaves: which of the two outputs of its spare ring says which branch -/
def itsRecord (T : Measured n k m) : Output n := (T.spare, T.second)

/-- how a launch stands before a measurement: no record on a way, and each spare ring to come with its first output marked and no record on it -/
structure Ready (Ts : List (Measured n k m)) (P : Page n) : Prop where
  clear : ∀ a, Clear P (way a)
  spares : ∀ T ∈ Ts, P.reads T.spare = (true, false) ∧ (∀ a, T.spare ≠ way a) ∧ Clear P T.spare
  once : (Ts.map Measured.spare).Nodup

variable {σ θ way J}

/-- **one measurement.** The ways do what they do in the model. One record is made, and it says which branch. All is ready for the next -/
theorem one_measurement (f : Fits σ θ way J) (T : Measured n k m) (Ts : List (Measured n k m)) (P : Page n) (h : Ready way (T :: Ts) P) :
    (run θ (itsLines way J T) P).book = insert (itsRecord T) P.book ∧ atWays way (run θ (itsLines way J T) P) = steps σ T.run (atWays way P) ∧ Ready way Ts (run θ (itsLines way J T) P) := by
  obtain ⟨s1, s2, s3⟩ := h.spares T List.mem_cons_self
  obtain ⟨r1, r2, r3⟩ := a_run_of_the_ways f T.run P h.clear
  set P1 := run θ (T.run.map (lineOf way J)) P with hP1
  have c1 : Clear P1 T.spare := fun o ho => s3 o (r3 ▸ ho)
  obtain ⟨P2, e2, b2, there, away⟩ : ∃ P2, run θ (if T.second then [.hold (.inl T.spare.succ), .hold (.inl T.spare.succ)] else []) P1 = P2 ∧ P2.book = P.book ∧
      P2.reads T.spare = (if T.second then (false, true) else (true, false)) ∧ ∀ r, r ≠ T.spare → P2.reads r = P1.reads r := by
    refine ⟨_, rfl, ?_⟩
    have at1 : P1.reads T.spare = (true, false) := (r2 _ s2).trans s1
    split_ifs with q
    · obtain ⟨t1, t2⟩ := a_turn θ P1 T.spare c1
      obtain ⟨t3, t4⟩ := a_turn θ (cross θ (.hold (.inl T.spare.succ)) P1) T.spare fun o ho => c1 o (t2 ▸ ho)
      rw [run_cons, run_cons, run_nil]
      refine ⟨t4.trans (t2.trans r3), ?_, fun r hr => ?_⟩
      · rw [t3, t1, at1]; simp [turn]
      · rw [t3, t1, Function.update_of_ne hr, Function.update_of_ne hr]
    · exact ⟨r3, at1, fun _ _ => rfl⟩
  obtain ⟨d1, d2⟩ := record_all θ [(T.spare, false), (T.spare, true)] P2
  have all : run θ (itsLines way J T) P = run θ ([(T.spare, false), (T.spare, true)].map .record) P2 := by rw [itsLines, run_append, run_append, e2]
  have shows2 : ∀ b, P2.shows (T.spare, b) = (b == T.second) := fun b => by
    unfold Page.shows; rw [there]; cases b <;> cases T.second <;> rfl
  have bk : (run θ (itsLines way J T) P).book = insert (itsRecord T) P.book := by
    rw [all, d2, b2]; ext o
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, itsRecord]
    constructor
    · rintro (x | ⟨rfl | rfl, e⟩)
      · exact .inr x
      · rw [shows2] at e; exact .inl (Prod.ext rfl (beq_iff_eq.mp e))
      · rw [shows2] at e; exact .inl (Prod.ext rfl (beq_iff_eq.mp e))
    · rintro (rfl | x)
      · refine .inr ⟨?_, by rw [shows2]; simp⟩
        cases T.second <;> simp
      · exact .inl x
  have rd : ∀ r, r ≠ T.spare → (run θ (itsLines way J T) P).reads r = P1.reads r := fun r hr => by rw [all, d1]; exact away r hr
  refine ⟨bk, ?_, ⟨fun a o ho => ?_, fun T' hT' => ?_, ?_⟩⟩
  · rw [← r1]; funext a; exact rd _ (s2 a).symm
  · rw [bk] at ho; rcases Finset.mem_insert.mp ho with rfl | ho
    exacts [s2 a, h.clear a o ho]
  · have ne : T'.spare ≠ T.spare := by
      have := h.once; rw [List.map_cons, List.nodup_cons] at this
      exact fun e => this.1 (e ▸ List.mem_map_of_mem hT')
    obtain ⟨c1, c2, c3⟩ := h.spares T' (List.mem_cons_of_mem _ hT')
    refine ⟨((rd _ ne).trans (r2 _ c2)).trans c1, c2, fun o ho => ?_⟩
    rw [bk] at ho; rcases Finset.mem_insert.mp ho with rfl | ho
    exacts [ne.symm, c3 o ho]
  · have := h.once; rw [List.map_cons, List.nodup_cons] at this; exact this.2

/-- **any number of measurements, one after another, with any runs between.** The ways stand where the model puts them. There is one record for each measurement, and the records say every branch in turn -/
theorem any_number_of_measurements (f : Fits σ θ way J) (Ts : List (Measured n k m)) : ∀ P : Page n, Ready way Ts P →
    (run θ (Ts.flatMap (itsLines way J)) P).book = P.book ∪ (Ts.map itsRecord).toFinset ∧ (run θ (Ts.flatMap (itsLines way J)) P).book.card = P.book.card + Ts.length ∧
      atWays way (run θ (Ts.flatMap (itsLines way J)) P) = Ts.foldl (fun x T => steps σ T.run x) (atWays way P) ∧ Ready way ([] : List (Measured n k m)) (run θ (Ts.flatMap (itsLines way J)) P) := by
  induction Ts with
  | nil => exact fun P h => ⟨by simp, by simp, rfl, h⟩
  | cons T Ts ih =>
    intro P h
    obtain ⟨b1, w1, h1⟩ := one_measurement f T Ts P h
    obtain ⟨b, c, w, r⟩ := ih _ h1
    rw [List.flatMap_cons, run_append]
    refine ⟨?_, ?_, by rw [w, w1]; rfl, r⟩
    · rw [b, b1]; ext o; simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]; tauto
    · rw [c, b1, Finset.card_insert_of_notMem fun x => (h.spares T List.mem_cons_self).2.2 _ x rfl, List.length_cons]; omega

/-! ## 3. The test at the end, and the whole bill -/

/-- how many turns bring a pair to both marked -/
def toFull : Bool × Bool → ℕ
  | (true, true) => 0
  | (true, false) => 1
  | (false, false) => 2
  | (false, true) => 3

/-- turned so that `e` would stand marked on both, a pair shows as many marks as it has alike with `e` -/
theorem marks_are_what_is_alike : ∀ e x : Bool × Bool, (turn^[toFull e] x).1.toNat + (turn^[toFull e] x).2.toNat = (e.1 == x.1).toNat + (e.2 == x.2).toNat := by decide

/-- the turns of the test -/
def testRun (m : ℕ) (e : Bits k) : List (Step k m) := (List.finRange k).flatMap fun a => List.replicate (toFull (e a)) (.inl a)

theorem turned_once (a : Fin k) (c : ℕ) (x : Bits k) : steps σ (List.replicate c (.inl a)) x = Function.update x a (turn^[c] (x a)) := by
  induction c generalizing x with
  | zero => simp [steps]
  | succ c ih =>
    rw [List.replicate_succ]
    show steps σ _ (step σ (.inl a) x) = _
    rw [ih]; funext b
    by_cases h : b = a
    · subst h; simp [step, Function.iterate_succ_apply]
    · simp [step, h]

theorem the_test_turns (e x : Bits k) : steps σ (testRun m e) x = fun a => turn^[toFull (e a)] (x a) := by
  have go : ∀ (L : List (Fin k)) (_ : L.Nodup) (x : Bits k), steps σ (L.flatMap fun a => List.replicate (toFull (e a)) (.inl a)) x = fun a => if a ∈ L then turn^[toFull (e a)] (x a) else x a := by
    intro L; induction L with
    | nil => intro _ x; simp [steps]
    | cons b L ih =>
      intro nd x
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons, show ∀ u v, steps σ (u ++ v) x = steps σ v (steps σ u x) from fun u v => List.foldl_append .., turned_once, ih nd.2]
      funext a
      by_cases h : a = b
      · subst h; simp [nd.1]
      · simp [h]
  rw [testRun, go _ (List.nodup_finRange k)]; simp

/-- every output of the ways -/
def wayOutputs (way : Fin k → Fin n) : List (Output n) := (List.finRange k).flatMap fun a => [(way a, false), (way a, true)]

/-- **a whole launch:** the measurements, then the turns of the test against `e`, then every output of the ways recorded -/
def launch (way : Fin k → Fin n) (J : Fin m → Fin M) (Ts : List (Measured n k m)) (e : Bits k) : List (Line n M) :=
  Ts.flatMap (itsLines way J) ++ ((testRun m e).map (lineOf way J) ++ (wayOutputs way).map .record)

/-- **The whole bill of a launch.** One unit for each measurement, one for each way, and the score of the model between where the launch ends and what it is tested against. From a page with nothing recorded, for any number of measurements, with any runs between them -/
theorem the_whole_bill (f : Fits σ θ way J) (Ts : List (Measured n k m)) (P : Page n) (h : Ready way Ts P) (h0 : P.book = ∅) (e : Bits k) :
    ((run θ (launch way J Ts e) P).book.card : ℤ) = Ts.length + k + score e (Ts.foldl (fun x T => steps σ T.run x) (atWays way P)) := by
  obtain ⟨-, c, w, r⟩ := any_number_of_measurements f Ts P h
  rw [launch, run_append, run_append]
  set Q := run θ (Ts.flatMap (itsLines way J)) P with hQ
  obtain ⟨t1, -, t3⟩ := a_run_of_the_ways f (testRun m e) Q r.clear
  set Q' := run θ ((testRun m e).map (lineOf way J)) Q with hQ'
  have rd : ∀ a, Q'.reads (way a) = turn^[toFull (e a)] (atWays way Q a) := fun a => (congrFun t1 a).trans (congrFun (the_test_turns e _) a)
  rw [(record_all θ (wayOutputs way) Q').2, t3]
  have dis : Disjoint Q.book ((wayOutputs way).toFinset.filter fun o => Q'.shows o = true) := by
    rw [Finset.disjoint_left]; intro o ho x
    obtain ⟨a, -, x⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (Finset.mem_filter.mp x).1)
    have : o.1 = way a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at x
      rcases x with rfl | rfl <;> rfl
    exact r.clear a o ho this
  rw [Finset.card_union_of_disjoint dis, c, h0, Finset.card_empty, zero_add]
  have both : ∀ p : Bool × Bool, (if side true p = true then 1 else 0) + (if side false p = true then 1 else 0) = p.1.toNat + p.2.toNat := by decide
  have cnt : ((wayOutputs way).toFinset.filter fun o => Q'.shows o = true).card = ∑ a, ((turn^[toFull (e a)] (atWays way Q a)).1.toNat + (turn^[toFull (e a)] (atWays way Q a)).2.toNat) := by
    have im : (wayOutputs way).toFinset = (Finset.univ : Finset (Fin k × Bool)).map ⟨fun x => (way x.1, x.2), fun x y e => by
        have := Prod.mk.inj e; exact Prod.ext (f.apart this.1) this.2⟩ := by
      ext o
      constructor
      · intro x
        obtain ⟨a, -, x⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp x)
        rcases List.mem_pair.mp x with x | x
        exacts [Finset.mem_map.mpr ⟨(a, false), Finset.mem_univ _, x.symm⟩, Finset.mem_map.mpr ⟨(a, true), Finset.mem_univ _, x.symm⟩]
      · intro x
        obtain ⟨⟨a, c⟩, -, x⟩ := Finset.mem_map.mp x
        refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩)
        rw [← x]; cases c
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
    rw [im, Finset.filter_map, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    show (if side true (Q'.reads (way a)) = true then 1 else 0) + (if side false (Q'.reads (way a)) = true then 1 else 0) = _
    rw [rd]; exact both _
  rw [cnt, Finset.sum_congr rfl fun a _ => marks_are_what_is_alike (e a) (atWays way Q a), score, ← w]
  push_cast; ring

/-- **Two measurements with a mixing between them, scored from whole bills.** Take a heap of launches `H`, one branch `S` of the first event and one branch `S'` of the second. Launch every member with every run of each, and test it against every other that has gone the same way. Take off each bill the two records and one for each way. What is left, added up, is what the model gives for the two one after the other -/
theorem two_in_turn_from_whole_bills (f : Fits σ θ way J) (r r' : Fin n) (b b' : Bool) (start : Bits k → Page n) (hs : ∀ h, atWays way (start h) = h) (h0 : ∀ h, (start h).book = ∅)
    (hr : ∀ (h : Bits k) (u u' : List (Step k m)), Ready way [⟨u, r, b⟩, ⟨u', r', b'⟩] (start h)) (S S' : List (List (Step k m))) (H : List (Bits k)) :
    ((done σ S' (done σ S H)).map fun e => (S'.map fun u' => (S.map fun u => (H.map fun h =>
      ((run θ (launch way J [⟨u, r, b⟩, ⟨u', r', b'⟩] e) (start h)).book.card : ℤ) - 2 - k).sum).sum).sum).sum = self (done σ S' (done σ S H)) := by
  rw [self]; congr 1; refine List.map_congr_left fun e _ => ?_
  have flat : ∀ {α β : Type} (L : List α) (G : α → List β) (φ : β → ℤ), ((L.flatMap G).map φ).sum = (L.map fun a => ((G a).map φ).sum).sum := by
    intro α β L G φ; induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatMap_cons, ih]
  conv_rhs => rw [done, flat]
  congr 1; refine List.map_congr_left fun u' _ => ?_
  rw [done, List.map_map, flat]
  congr 1; refine List.map_congr_left fun u _ => ?_
  rw [List.map_map]
  congr 1; refine List.map_congr_left fun h _ => ?_
  rw [the_whole_bill f _ _ (hr h u u') (h0 h) e]
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil, hs, Function.comp]
  push_cast; ring

/-- **and out of the whole, that is quantum theory's share for the two in turn:** `tr (K' K ρ K* K'*)`, out of `N` and `N'` -/
theorem two_in_turn_is_quantum_theorys (S S' : List (List (Step k m))) (F : List (List (Bits k))) (N N' : ℕ) :
    ((((F.map fun H => self (done σ S' (done σ S H))).sum : ℤ) : ℂ) / (N' * (N * ((F.map self).sum : ℤ)))) =
      ((N' : ℂ)⁻¹ * (N : ℂ)⁻¹) * (Ms σ S' * (Ms σ S * ρ F * (Ms σ S)ᴴ) * (Ms σ S')ᴴ).trace := by
  have e : (F.map fun H => self (done σ S' (done σ S H))).sum = ((after σ [S'] (after σ [S] F)).map self).sum := by simp [after, Function.comp_def]
  have r1 : raw (after σ [S'] (after σ [S] F)) = Ms σ S' * (Ms σ S * raw F * (Ms σ S)ᴴ) * (Ms σ S')ᴴ := by rw [Simple.raw_after, Simple.raw_after]; simp
  rw [e, Simple.scored_is, Simple.scored_is, r1, show ρ F = (raw F).trace⁻¹ • raw F from rfl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  by_cases h : (raw F).trace = 0
  · simp [h]
  · field_simp

/-! ## 4. There is room for it -/

/-- **such a page there is,** for any movers of the ways and as many spare rings as one likes: the ways first, then the spare rings -/
theorem there_is_room (σ : Fin m → Equiv.Perm (Fin k)) (s : ℕ) : ∃ (θ : Fin m → Equiv.Perm (Fin (k + s + 1))) (start : Bits k → Page (k + s)), Fits σ θ (Fin.castAdd s) id ∧ (∀ h, atWays (Fin.castAdd s) (start h) = h) ∧ (∀ h, (start h).book = ∅) ∧
    ∀ (h : Bits k) (Ts : List (Measured (k + s) k m)), (∀ T ∈ Ts, ∃ i, T.spare = Fin.natAdd k i) → (Ts.map Measured.spare).Nodup → Ready (Fin.castAdd s) Ts (start h) := by
  let τ : Fin m → Equiv.Perm (Fin (k + s)) := fun j => finSumFinEquiv.permCongr (Equiv.sumCongr (σ j) (Equiv.refl _))
  obtain ⟨θ, hθ⟩ := can_be_had τ
  have apart : ∀ (i : Fin s) (a : Fin k), (Fin.natAdd k i : Fin (k + s)) ≠ Fin.castAdd s a := fun i a h => by have := congrArg Fin.val h; simp at this; omega
  refine ⟨θ, fun h => blank (Fin.addCases h fun _ => (true, false)), ⟨Fin.castAdd_injective k s, fun j a => ?_, fun j r hr => ?_⟩, fun h => ?_, fun h => rfl, fun h Ts sp nd => ⟨fun a o ho => absurd ho (by simp [blank]), fun T hT => ?_, nd⟩⟩
  · rw [hθ.moves]; congr 1; simp [τ, Equiv.permCongr_apply]
  · induction r using Fin.cases with
    | zero => exact hθ.leaves j
    | succ r =>
      rw [hθ.moves]; congr 1
      induction r using Fin.addCases with
      | left a => exact absurd rfl (hr a)
      | right i => simp [τ, Equiv.permCongr_apply]
  · funext a; rw [atWays, blank_reads, Fin.addCases_left]
  · obtain ⟨i, hi⟩ := sp T hT
    refine ⟨?_, fun a => hi ▸ apart i a, fun o ho => absurd ho (by simp [blank])⟩
    rw [blank_reads, hi, Fin.addCases_right]

end Minimal
#print axioms Minimal.a_run_of_the_ways
#print axioms Minimal.one_measurement
#print axioms Minimal.any_number_of_measurements
#print axioms Minimal.the_whole_bill
#print axioms Minimal.two_in_turn_from_whole_bills
#print axioms Minimal.two_in_turn_is_quantum_theorys
#print axioms Minimal.there_is_room
