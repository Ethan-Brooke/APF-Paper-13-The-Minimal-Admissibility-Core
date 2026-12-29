/-
Paper 5, the account of chance. Each answer leaves something behind, and how much it leaves is the square of the size of its amplitude. Suppose that
an answer may be divided by asking further, so that its chance is the sum of the chances of its pieces, and that pieces which leave equally much come
equally often. Then the chances are the squares, for every experiment and with nothing said about continuity.
What is assumed is said in `Division` and `Equal`. Which answer comes in a single case is not said at all.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

open Complex

namespace PaperFive

/-- A rule of chance: for every experiment with finitely many answers, a number for each answer. -/
structure ChanceRule where
  chance : ∀ {ι : Type} [Fintype ι], (ι → ℂ) → ι → ℝ
  nonneg : ∀ {ι : Type} [Fintype ι] (a : ι → ℂ) (i : ι), 0 ≤ chance a i
  whole : ∀ {ι : Type} [Fintype ι] (a : ι → ℂ), ∑ i, normSq (a i) ≠ 0 → ∑ i, chance a i = 1

/-- **Division.** Ask further, so that answer `i` ends in the pieces `k`, and all the pieces together leave as much as the answer did. Then the chance of
the answer is the sum of the chances of its pieces. -/
def Division (P : ChanceRule) : Prop := ∀ {ι : Type} [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (a : ι → ℂ) (b : (Σ i, κ i) → ℂ),
  (∀ i, ∑ k, normSq (b ⟨i, k⟩) = normSq (a i)) → ∀ i, P.chance a i = ∑ k, P.chance b ⟨i, k⟩

/-- **Equal pieces come equally often.** -/
def Equal (P : ChanceRule) : Prop := ∀ {ι : Type} [Fintype ι] (a : ι → ℂ) (i j : ι), normSq (a i) = normSq (a j) → P.chance a i = P.chance a j

variable {P : ChanceRule}

theorem at_most_one (P : ChanceRule) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (s : Finset ι) : ∑ i ∈ s, P.chance a i ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg (P.nonneg a)).trans (P.whole a h).le

theorem size_sqrt {r : ℝ} (h : 0 ≤ r) : normSq ((√r : ℝ) : ℂ) = r := by rw [normSq_ofReal, Real.mul_self_sqrt h]

/-- An answer that leaves nothing never comes. -/
theorem nothing_left (d : Division P) (e : Equal P) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (j : ι) (hj : normSq (a j) = 0) : P.chance a j = 0 := by
  classical
  by_contra ne
  have pos : 0 < P.chance a j := (P.nonneg a j).lt_of_ne' ne
  obtain ⟨k, hk⟩ := exists_nat_gt (P.chance a j)⁻¹
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ij : i ≠ j := fun x => hi (x ▸ hj)
  -- every answer but `j` is divided into itself and `k` pieces that leave nothing
  let κ : ι → Type := fun i => {x : Option (Fin k) // i = j → x = none}
  let b : (Σ i, κ i) → ℂ := fun x => x.2.1.elim (a x.1) fun _ => 0
  have hb : ∀ i, ∑ x, normSq (b ⟨i, x⟩) = normSq (a i) := fun i => by
    refine (Fintype.sum_eq_single (⟨none, fun _ => rfl⟩ : κ i) ?_).trans rfl
    rintro ⟨_ | x, hx⟩ ne
    · exact absurd rfl ne
    · simp [b]
  have hb0 : ∑ x, normSq (b x) ≠ 0 := by rw [Fintype.sum_sigma]; simpa only [hb] using h
  have own : P.chance a j = P.chance b ⟨j, ⟨none, fun _ => rfl⟩⟩ := by
    rw [d κ a b hb j]
    refine Fintype.sum_eq_single (⟨none, fun _ => rfl⟩ : κ j) ?_
    rintro ⟨x, hx⟩ ne
    exact absurd (Subtype.ext (hx rfl)) ne
  let f : Fin k ↪ Σ i, κ i := ⟨fun x => ⟨i, ⟨some x, fun h => absurd h ij⟩⟩, fun x y h => Option.some_injective _ (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2))⟩
  have f0 : ∀ x, normSq (b (f x)) = 0 := fun x => (congrArg normSq (rfl : b (f x) = 0)).trans normSq_zero
  have := at_most_one P b hb0 (Finset.univ.map f)
  rw [Finset.sum_map, Finset.sum_congr rfl fun x _ => e b (f x) ⟨j, ⟨none, fun _ => rfl⟩⟩ ((f0 x).trans hj.symm), ← own, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  have := (inv_lt_iff_one_lt_mul₀ pos).1 hk
  linarith

/-- What leaves no more comes no more often. -/
theorem less_comes_less (d : Division P) (e : Equal P) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) {j k : ι} (ne : j ≠ k) (le : normSq (a j) ≤ normSq (a k)) :
    P.chance a j ≤ P.chance a k := by
  classical
  let b : (Σ _ : ι, Bool) → ℂ := fun x => if x.1 = k then (if x.2 then a j else (√(normSq (a k) - normSq (a j)) : ℝ)) else if x.2 then a x.1 else 0
  have hb : ∀ i, ∑ x, normSq (b ⟨i, x⟩) = normSq (a i) := fun i => by
    by_cases hi : i = k
    · subst hi; simp only [b, Fintype.sum_bool, if_true, if_false, Bool.false_eq_true]; rw [size_sqrt (by linarith)]; ring
    · simp [b, hi]
  have hb0 : ∑ x, normSq (b x) ≠ 0 := by rw [Fintype.sum_sigma]; simpa only [hb] using h
  have z : P.chance b ⟨j, false⟩ = 0 := nothing_left d e b hb0 _ (by simp [b, ne])
  have s : P.chance b ⟨j, true⟩ = P.chance b ⟨k, true⟩ := e b _ _ (by simp [b, ne])
  rw [d _ a b hb j, d _ a b hb k, Fintype.sum_bool, Fintype.sum_bool, z, s, add_zero]
  linarith [P.nonneg b ⟨k, false⟩]

/-- **Another proof of Theorem 6. The squares.** If an answer may be divided, and equal pieces come equally often, then in every experiment each answer has for its chance
its part of the whole of what is left behind. -/
theorem the_squares (d : Division P) (e : Equal P) {ι : Type} [Fintype ι] (a : ι → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (i : ι) :
    P.chance a i = normSq (a i) / ∑ j, normSq (a j) := by
  classical
  set W := ∑ j, normSq (a j) with hW
  have W0 : 0 < W := (Finset.sum_nonneg fun j _ => normSq_nonneg (a j)).lt_of_ne' h
  -- cut every answer into pieces of size `W / N`, with a rest smaller than that
  have low : ∀ i, ∀ N : ℕ, Fintype.card ι < N → (N * (normSq (a i) / W) - 1) / (N + Fintype.card ι) ≤ P.chance a i := fun i N hN => by
    have n0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hN
    let s : ℝ := W / N
    have s0 : 0 < s := div_pos W0 n0
    let m : ι → ℕ := fun i => ⌊normSq (a i) / s⌋₊
    have m1 : ∀ i, m i * s ≤ normSq (a i) := fun i => (le_div_iff₀ s0).1 (Nat.floor_le (div_nonneg (normSq_nonneg _) s0.le))
    have m2 : ∀ i, normSq (a i) < (m i + 1) * s := fun i => (div_lt_iff₀ s0).1 (Nat.lt_floor_add_one _)
    let b : (Σ i, Option (Fin (m i))) → ℂ := fun x => x.2.elim ((√(normSq (a x.1) - m x.1 * s) : ℝ) : ℂ) fun _ => ((√s : ℝ) : ℂ)
    have hb : ∀ i, ∑ x, normSq (b ⟨i, x⟩) = normSq (a i) := fun i => by
      rw [Fintype.sum_option]
      simp only [b, Option.elim, size_sqrt s0.le, size_sqrt (sub_nonneg.2 (m1 i)), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hb0 : ∑ x, normSq (b x) ≠ 0 := by rw [Fintype.sum_sigma]; simpa only [hb] using h
    let K : ℕ := ∑ i, m i
    have K1 : (N : ℝ) < K + Fintype.card ι := by
      have : W < ∑ i, ((m i : ℝ) + 1) * s := Finset.sum_lt_sum_of_nonempty (by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [hW, he, Finset.sum_empty] at W0; exact lt_irrefl _ W0) fun i _ => m2 i
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at this
      have : W / s < K + Fintype.card ι := (div_lt_iff₀ s0).2 this
      rwa [show W / s = N by simp only [s]; field_simp] at this
    have K2 : (K : ℝ) ≤ N := by
      have : ∑ i, (m i : ℝ) * s ≤ W := Finset.sum_le_sum fun i _ => m1 i
      rw [← Finset.sum_mul, ← Nat.cast_sum] at this
      have : (K : ℝ) ≤ W / s := (le_div_iff₀ s0).2 this
      rwa [show W / s = N by simp only [s]; field_simp] at this
    -- one full piece
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < m i₀ := by
      by_contra no; push Not at no
      have : K = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (no i)
      rw [this] at K1; push_cast at K1; rw [zero_add] at K1
      exact absurd (by exact_mod_cast K1 : N < Fintype.card ι) (by omega)
    let q := P.chance b ⟨i₀, some ⟨0, hi₀⟩⟩
    have full : ∀ i (x : Fin (m i)), P.chance b ⟨i, some x⟩ = q := fun i x => e b _ _ (by simp [b])
    have rest : ∀ i, P.chance b ⟨i, none⟩ ≤ q := fun i => less_comes_less d e b hb0 (fun h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h; exact absurd (eq_of_heq h) (by simp)) (by
      simp only [b, Option.elim, size_sqrt s0.le, size_sqrt (sub_nonneg.2 (m1 i))]; linarith [m2 i])
    have each : ∀ i, P.chance a i = P.chance b ⟨i, none⟩ + m i * q := fun i => by
      rw [d _ a b hb i, Fintype.sum_option, Finset.sum_congr rfl fun x _ => full i x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have q1 : 1 ≤ (N + Fintype.card ι) * q := by
      have q0 : 0 ≤ q := P.nonneg _ _
      have : ∑ i, P.chance a i ≤ ∑ i, (1 + (m i : ℝ)) * q := Finset.sum_le_sum fun i _ => by rw [each i]; linarith [rest i]
      rw [P.whole a h, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at this
      have k2 : ((∑ i, m i : ℕ) : ℝ) ≤ N := K2
      nlinarith
    have c0 : (0 : ℝ) < N + Fintype.card ι := by positivity
    have mi : N * (normSq (a i) / W) - 1 ≤ m i := by
      have : normSq (a i) / s < m i + 1 := (div_lt_iff₀ s0).2 (m2 i)
      rw [show normSq (a i) / s = N * (normSq (a i) / W) by simp only [s]; field_simp] at this; linarith
    rw [div_le_iff₀ c0]
    calc N * (normSq (a i) / W) - 1 ≤ m i := mi
      _ ≤ m i * ((N + Fintype.card ι) * q) := le_mul_of_one_le_right (Nat.cast_nonneg _) q1
      _ ≤ P.chance a i * (N + Fintype.card ι) := by rw [each i]; nlinarith [P.nonneg b ⟨i, none⟩]
  have ge : ∀ i, normSq (a i) / W ≤ P.chance a i := fun i => by
    by_contra lt; rw [not_le] at lt
    set u := normSq (a i) / W with hu
    set v := P.chance a i with hv
    have v0 : 0 ≤ v := P.nonneg a i
    obtain ⟨N, hN⟩ := exists_nat_gt (max (Fintype.card ι : ℝ) ((1 + v * Fintype.card ι) / (u - v)))
    have a1 := (max_lt_iff.1 hN).1; have a2 := (max_lt_iff.1 hN).2
    have := low i N (by exact_mod_cast a1)
    rw [div_le_iff₀ (by have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; linarith)] at this
    rw [div_lt_iff₀ (by linarith)] at a2
    linarith
  have sum : ∑ i, normSq (a i) / W = ∑ i, P.chance a i := by rw [P.whole a h, ← Finset.sum_div, div_self h]
  exact (((Finset.sum_eq_sum_iff_of_le fun i _ => ge i).1 sum) i (Finset.mem_univ i)).symm

/-- And there is such a rule: the squares themselves. -/
noncomputable def squares : ChanceRule where
  chance a i := normSq (a i) / ∑ j, normSq (a j)
  nonneg a i := div_nonneg (normSq_nonneg _) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  whole a h := by rw [← Finset.sum_div, div_self h]

theorem the_squares_do : Division squares ∧ Equal squares := by
  refine ⟨fun κ _ a b h i => ?_, fun a i j h => ?_⟩
  · change _ / _ = ∑ k, _ / _
    rw [← Finset.sum_div, h i, Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => h i]
  · change _ / _ = _ / _
    rw [h]

/-- Two answers whose amplitudes are 2 and 1 leave 4 and 1, and come four times in five and one time in five. -/
theorem four_to_one (d : Division P) (e : Equal P) : P.chance ![(2 : ℂ), 1] 0 = 4 / 5 ∧ P.chance ![(2 : ℂ), 1] 1 = 1 / 5 := by
  have h : ∑ i, normSq (![(2 : ℂ), 1] i) = 5 := by rw [Fin.sum_univ_two]; simp [normSq_apply]; norm_num
  have n : ∑ i, normSq (![(2 : ℂ), 1] i) ≠ 0 := by rw [h]; norm_num
  constructor
  · rw [the_squares d e _ n, h]; simp; norm_num
  · rw [the_squares d e _ n, h]; simp

end PaperFive

#print axioms PaperFive.the_squares
