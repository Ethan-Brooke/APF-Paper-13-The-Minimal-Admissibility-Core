/-
Paper 5, Theorem 6. The squares, from questions with at most three answers.

Suppose that an answer may be divided, and that the names of the answers do not matter. Questions with at most three answers are then enough, and the squares hold exactly. That equal pieces come equally often
need not be assumed. It is a consequence.

The first theorem says what the assumption of division contains: the chance of an answer is settled by its own size and by the whole, whatever the other answers are.
-/
import EqualPieces

set_option autoImplicit false

open Complex

namespace PaperFive

/-- **Names do not matter.** If the answers are given other names, or another order, each keeps its chance -/
def Names (P : ChanceRule) : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (a : ι → ℂ) (k : κ), P.chance (fun x => a (e x)) k = P.chance a (e k)

/-- division, for questions that have at most `M` answers after the division -/
def DivisionUpTo (M : ℕ) (P : ChanceRule) : Prop := ∀ {ι : Type} [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (a : ι → ℂ) (b : (Σ i, κ i) → ℂ), Fintype.card (Σ i, κ i) ≤ M →
  (∀ i, ∑ k, normSq (b ⟨i, k⟩) = normSq (a i)) → ∀ i, P.chance a i = ∑ k, P.chance b ⟨i, k⟩

/-- the chance of the first of two answers, whose sizes are `x` and `W - x` -/
noncomputable def ofTwo (P : ChanceRule) (W x : ℝ) : ℝ := P.chance (fun t : Bool => if t then ((√x : ℝ) : ℂ) else ((√(W - x) : ℝ) : ℂ)) true

variable {P : ChanceRule} {M : ℕ}

/-- **Its own size and the whole.** The chance of an answer does not depend on how the rest is divided among the other answers -/
theorem its_own_size (n : Names P) (d : DivisionUpTo M P) {ι : Type} [Fintype ι] (a : ι → ℂ) (few : Fintype.card ι ≤ M) (i : ι) :
    P.chance a i = ofTwo P (∑ j, normSq (a j)) (normSq (a i)) := by
  classical
  let κ : Bool → Type := fun t => {j : ι // (j = i) = (t = true)}
  have bij : Function.Bijective (fun x : Σ t, κ t => x.2.1) := by
    refine ⟨?_, fun j => ⟨⟨decide (j = i), ⟨j, by simp⟩⟩, rfl⟩⟩
    rintro ⟨t, j, h⟩ ⟨t', j', h'⟩ q
    obtain rfl : j = j' := q
    obtain rfl : t = t' := Bool.eq_iff_iff.2 (iff_of_eq (h.symm.trans h'))
    rfl
  let e : (Σ t, κ t) ≃ ι := Equiv.ofBijective _ bij
  have : Unique (κ true) := ⟨⟨⟨i, by simp⟩⟩, fun ⟨j, h⟩ => Subtype.ext (by simpa using h)⟩
  have t1 : ∀ f : κ true → ℝ, ∑ x, f x = f ⟨i, by simp⟩ := fun f => by
    rw [Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
  have all : ∑ j, normSq (a j) = normSq (a i) + ∑ x : κ false, normSq (a x.1) := by
    rw [← e.sum_comp fun j => normSq (a j), Fintype.sum_sigma, Fintype.sum_bool, t1]; rfl
  have rest : 0 ≤ ∑ x : κ false, normSq (a x.1) := Finset.sum_nonneg fun _ _ => normSq_nonneg _
  unfold ofTwo
  rw [d κ _ (fun x => a (e x)) ((Fintype.card_congr e).le.trans few) ?_ true, t1]
  · exact (n e a ⟨true, ⟨i, by simp⟩⟩).symm
  · intro t
    cases t
    · simp only [Bool.false_eq_true, if_false]; rw [size_sqrt (by linarith)]; change ∑ x : κ false, normSq (a x.1) = _; linarith
    · simp only [if_true]; rw [size_sqrt (normSq_nonneg _), t1]; rfl

/-- of two answers one comes -/
theorem two_make_one (n : Names P) (d : DivisionUpTo M P) (three : 3 ≤ M) {W x : ℝ} (W0 : 0 < W) (x0 : 0 ≤ x) (x1 : x ≤ W) : ofTwo P W x + ofTwo P W (W - x) = 1 := by
  let a : Bool → ℂ := fun t => if t then ((√x : ℝ) : ℂ) else ((√(W - x) : ℝ) : ℂ)
  have s : ∑ t, normSq (a t) = W := by rw [Fintype.sum_bool]; simp only [a, if_true, Bool.false_eq_true, if_false]; rw [size_sqrt x0, size_sqrt (sub_nonneg.2 x1)]; ring
  have := P.whole a (by rw [s]; exact W0.ne')
  rw [Fintype.sum_bool, its_own_size n d a (by simp; omega) true, its_own_size n d a (by simp; omega) false, s] at this
  simpa only [a, if_true, Bool.false_eq_true, if_false, size_sqrt x0, size_sqrt (sub_nonneg.2 x1)] using this

/-- **Additivity comes out.** It is the comparison of two answers with three -/
theorem sizes_add (n : Names P) (d : DivisionUpTo M P) (three : 3 ≤ M) {W x y : ℝ} (W0 : 0 < W) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (xy : x + y ≤ W) : ofTwo P W (x + y) = ofTwo P W x + ofTwo P W y := by
  let a : Fin 3 → ℂ := ![((√x : ℝ) : ℂ), ((√y : ℝ) : ℂ), ((√(W - (x + y)) : ℝ) : ℂ)]
  have s : ∑ t, normSq (a t) = W := by
    rw [Fin.sum_univ_three]; change normSq ((√x : ℝ) : ℂ) + normSq ((√y : ℝ) : ℂ) + normSq ((√(W - (x + y)) : ℝ) : ℂ) = W
    rw [size_sqrt x0, size_sqrt y0, size_sqrt (sub_nonneg.2 xy)]; ring
  have w := P.whole a (by rw [s]; exact W0.ne')
  have o := fun i => its_own_size n d a (by simpa using three) i
  rw [Fin.sum_univ_three, o 0, o 1, o 2, s] at w
  change ofTwo P W (normSq ((√x : ℝ) : ℂ)) + ofTwo P W (normSq ((√y : ℝ) : ℂ)) + ofTwo P W (normSq ((√(W - (x + y)) : ℝ) : ℂ)) = 1 at w
  rw [size_sqrt x0, size_sqrt y0, size_sqrt (sub_nonneg.2 xy)] at w
  linarith [two_make_one n d three W0 (add_nonneg x0 y0) xy]

/-- **Three answers are enough.** Let the names of the answers not matter, and let an answer be divided only in questions that have at most `M` answers afterwards, where `M` is at least three. Then in every question
with at most `M` answers the chances are the squares, exactly -/
theorem three_answers_are_enough (n : Names P) (d : DivisionUpTo M P) (three : 3 ≤ M) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (few : Fintype.card ι ≤ M) (i : ι) :
    P.chance a i = normSq (a i) / ∑ j, normSq (a j) := by
  classical
  rw [its_own_size n d a few i]
  have x0 := normSq_nonneg (a i)
  have x1 : normSq (a i) ≤ ∑ j, normSq (a j) := Finset.single_le_sum (f := fun j => normSq (a j)) (fun j _ => normSq_nonneg _) (Finset.mem_univ i)
  have W0 : 0 < ∑ j, normSq (a j) := (Finset.sum_nonneg fun j _ => normSq_nonneg (a j)).lt_of_ne' h
  generalize normSq (a i) = x at x0 x1 ⊢
  generalize ∑ j, normSq (a j) = W at x1 W0 ⊢
  set f := ofTwo P W with hf
  have add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y ≤ W → f (x + y) = f x + f y := fun x0 y0 xy => sizes_add n d three W0 x0 y0 xy
  have pos : ∀ x, 0 ≤ f x := fun x => P.nonneg _ _
  have zero : f 0 = 0 := by have := add le_rfl le_rfl (by simpa using W0.le); rw [add_zero] at this; linarith
  have one : f W = 1 := by have := two_make_one n d three W0 W0.le le_rfl; rw [sub_self] at this; change f W + f 0 = 1 at this; rwa [zero, add_zero] at this
  have mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ W → f x ≤ f y := fun {x y} x0 xy yW => by
    have := add x0 (sub_nonneg.2 xy) (by linarith); rw [add_sub_cancel] at this; linarith [pos (y - x)]
  have times : ∀ (k : ℕ) {z : ℝ}, 0 ≤ z → k * z ≤ W → f (k * z) = k * f z := fun k z z0 => by
    induction k with
    | zero => intro _; simp [zero]
    | succ k ih =>
      intro hk; push_cast at hk ⊢
      have kz : 0 ≤ k * z := by positivity
      rw [add_mul, one_mul, add kz z0 (by linarith), ih (by linarith)]; ring
  -- between two multiples of the `N`th part
  have near : ∀ N : ℕ, 0 < N → |f x - x / W| ≤ 1 / N := fun N hN => by
    have NR : (0 : ℝ) < N := by exact_mod_cast hN
    let z := W / N
    have z0 : 0 < z := div_pos W0 NR
    have Nz : N * z = W := by simp only [z]; field_simp
    have fz : f z = 1 / N := by have := times N z0.le Nz.le; rw [Nz, one] at this; field_simp; linarith
    let k := ⌊x / z⌋₊
    have k1 : k * z ≤ x := (le_div_iff₀ z0).1 (Nat.floor_le (div_nonneg x0 z0.le))
    have k2 : x < (k + 1) * z := (div_lt_iff₀ z0).1 (Nat.lt_floor_add_one _)
    have lo : k * (1 / N : ℝ) ≤ f x := by rw [← fz, ← times k z0.le (k1.trans x1)]; exact mono (by positivity) k1 x1
    have hi : f x ≤ k * (1 / N : ℝ) + 1 / N := by
      have r0 : 0 ≤ x - k * z := by linarith
      have := add (x := k * z) (y := x - k * z) (by positivity) r0 (by linarith)
      rw [add_sub_cancel, times k z0.le (k1.trans x1), fz] at this
      have r : f (x - k * z) ≤ f z := mono r0 (by linarith) (by rw [← Nz]; nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
      rw [fz] at r; linarith
    have xw : x / W = x / z * (1 / N) := by simp only [z]; field_simp
    have a1 : k * (1 / N : ℝ) ≤ x / W := by rw [xw]; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ z0).2 k1) (by positivity)
    have a2 : x / W ≤ k * (1 / N : ℝ) + 1 / N := by
      rw [xw]; have := mul_le_mul_of_nonneg_right ((div_lt_iff₀ z0).2 k2).le (show (0 : ℝ) ≤ 1 / N by positivity); linarith
    rw [abs_le]; constructor <;> linarith
  by_contra ne
  have g : 0 < |f x - x / W| := abs_pos.2 (sub_ne_zero.2 ne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |f x - x / W|)
  have N0 : 0 < N := by have : (0 : ℝ) < N := lt_trans (by positivity) hN; exact_mod_cast this
  have := near N N0
  rw [div_lt_iff₀ g] at hN
  rw [le_div_iff₀ (by exact_mod_cast N0)] at this
  linarith

/-- equal pieces come equally often, as a consequence -/
theorem equal_pieces_come_out (n : Names P) (d : ∀ M, DivisionUpTo M P) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (i j : ι) (same : normSq (a i) = normSq (a j)) :
    P.chance a i = P.chance a j := by
  rw [three_answers_are_enough n (d (Fintype.card ι + 3)) (by omega) a h (by omega) i, three_answers_are_enough n (d (Fintype.card ι + 3)) (by omega) a h (by omega) j, same]

/-- the squares satisfy both -/
theorem the_squares_do_it : Names squares ∧ ∀ M, DivisionUpTo M squares := by
  refine ⟨fun e a k => ?_, fun M ι _ κ _ a b _ h i => the_squares_do.1 κ a b h i⟩
  change _ / _ = _ / _
  rw [e.sum_comp fun j => normSq (a j)]

end PaperFive

#print axioms PaperFive.its_own_size
#print axioms PaperFive.three_answers_are_enough
#print axioms PaperFive.equal_pieces_come_out
#print axioms PaperFive.the_squares_do_it
