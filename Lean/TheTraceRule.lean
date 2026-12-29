/-
Paper 5, the general theorem, second part. Give every answer of a finite system a chance, so that chances are never negative, the sure answer has
chance one, and the chance of two answers taken as one is the sum. Then there is one density matrix, itself among what can be asked, and every
chance is the trace of it with the answer. Nothing is supposed to be continuous, and nothing is supposed linear.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

variable {n : ℕ}

/-- An answer: something that can be asked, between nothing and the sure answer. -/
def Answer (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) : Prop := E ∈ B ∧ E.PosSemidef ∧ (1 - E).PosSemidef

/-- Chances: never negative, one for the sure answer, and additive. -/
structure Chances (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (p : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop where
  nonneg : ∀ E, Answer B E → 0 ≤ p E
  sure : p 1 = 1
  add : ∀ E F, Answer B E → Answer B F → Answer B (E + F) → p (E + F) = p E + p F

variable {B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)} {p : Matrix (Fin n) (Fin n) ℂ → ℝ}

theorem scaled {E : Matrix (Fin n) (Fin n) ℂ} (h : E.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (t • E).PosSemidef := h.smul ht

theorem answer_one : Answer B 1 := ⟨B.one_mem, .one, by rw [sub_self]; exact .zero⟩
theorem answer_zero : Answer B 0 := ⟨B.zero_mem, .zero, by rw [sub_zero]; exact .one⟩

theorem answer_smul {E : Matrix (Fin n) (Fin n) ℂ} (h : Answer B E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Answer B (t • E) := by
  refine ⟨B.smul_mem h.1 t, scaled h.2.1 h0, ?_⟩
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - t • E = (1 - t) • (1 : Matrix (Fin n) (Fin n) ℂ) + t • (1 - E) by module]
  exact (scaled .one (by linarith)).add (scaled h.2.2 h0)

/-- **A part of an answer has that part of the chance.** Halves and thirds are counted, and the rest lies between. -/
theorem part (c : Chances B p) {E : Matrix (Fin n) (Fin n) ℂ} (h : Answer B E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : p (t • E) = t * p E := by
  have up : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → p (t • E) = p (s • E) + p ((t - s) • E) := fun s t hs hst ht => by
    have e : t • E = s • E + (t - s) • E := by module
    rw [e]; exact c.add _ _ (answer_smul h hs (by linarith)) (answer_smul h (by linarith) (by linarith)) (e ▸ answer_smul h (by linarith) ht)
  have mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → p (s • E) ≤ p (t • E) := fun s t hs hst ht => by
    rw [up s t hs hst ht]; linarith [c.nonneg _ (answer_smul h (t := t - s) (by linarith) (by linarith))]
  have zero : p ((0 : ℝ) • E) = 0 := by have := up 0 0 le_rfl le_rfl zero_le_one; rw [sub_self] at this; linarith
  have count : ∀ m : ℕ, 0 < m → ∀ k : ℕ, k ≤ m → p (((k : ℝ) / m) • E) = k * p (((1 : ℝ) / m) • E) := fun m hm k => by
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    induction k with
    | zero => intro _; simpa using zero
    | succ k ih =>
      intro hk
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
      rw [up (k / m) ((k + 1 : ℕ) / m) (by positivity) (by gcongr; simp) (by rwa [div_le_one mp]), ih (by omega)]
      rw [show ((k + 1 : ℕ) : ℝ) / m - k / m = 1 / m by push_cast; ring]; push_cast; ring
  have ratio : ∀ m : ℕ, 0 < m → ∀ k : ℕ, k ≤ m → p (((k : ℝ) / m) • E) = k / m * p E := fun m hm k hk => by
    have mp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have := count m hm m le_rfl
    rw [div_self mp, one_smul] at this
    rw [count m hm k hk, this]; field_simp
  have rat : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → p ((r : ℝ) • E) = r * p E := fun r r0 r1 => by
    have e : (r : ℝ) = (r.num.toNat : ℝ) / r.den := by
      have : ((r.num.toNat : ℤ) : ℝ) = r.num := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 r0)]
      rw [← Int.cast_natCast, this]; exact_mod_cast (Rat.num_div_den r).symm
    have le : r.num.toNat ≤ r.den := by
      have : r.num ≤ r.den := by have := Rat.num_le_denom_iff.2 r1; exact this
      omega
    rw [e]; exact ratio r.den r.den_pos _ le
  have c0 := c.nonneg E h
  rcases c0.eq_or_lt with c0 | c0
  · have a := mono t 1 h0 h1 le_rfl
    rw [one_smul, ← c0] at a
    rw [← c0, mul_zero]; exact le_antisymm a (c.nonneg _ (answer_smul h h0 h1))
  · refine le_antisymm (le_of_not_gt fun lt => ?_) (le_of_not_gt fun lt => ?_)
    · obtain ⟨r, r1, r2⟩ := exists_rat_btwn ((lt_div_iff₀ c0).2 lt)
      by_cases hr : r ≤ 1
      · have := mono t r h0 r1.le (by exact_mod_cast hr)
        rw [rat r (by have : (0 : ℝ) < r := lt_of_le_of_lt h0 r1
                      exact_mod_cast this.le) hr] at this
        exact absurd ((lt_div_iff₀ c0).1 r2) (not_lt.2 this)
      · have a := mono t 1 h0 h1 le_rfl
        rw [one_smul] at a
        have b := (lt_div_iff₀ c0).1 r2
        have : (1 : ℝ) < r := by exact_mod_cast not_le.1 hr
        nlinarith
    · have t0 : 0 ≤ p (t • E) / p E := div_nonneg (c.nonneg _ (answer_smul h h0 h1)) c0.le
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn ((div_lt_iff₀ c0).2 lt)
      have r0 : (0 : ℝ) ≤ r := t0.trans r1.le
      have := mono r t r0 r2.le h1
      rw [rat r (by exact_mod_cast r0) (by exact_mod_cast (r2.le.trans h1))] at this
      exact absurd ((div_lt_iff₀ c0).1 r1) (not_lt.2 this)

/-! ## From answers to everything that can be asked -/

/-- `t` is at least as large as `H`, whichever sign `H` is given. -/
def Big (t : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : Prop := 0 < t ∧ (t • (1 : Matrix (Fin n) (Fin n) ℂ) + H).PosSemidef ∧ (t • (1 : Matrix (Fin n) (Fin n) ℂ) - H).PosSemidef

theorem big_up {t t' : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (h : Big t H) (le : t ≤ t') : Big t' H := by
  refine ⟨h.1.trans_le le, ?_, ?_⟩
  · rw [show t' • (1 : Matrix (Fin n) (Fin n) ℂ) + H = (t' - t) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t • 1 + H) by module]
    exact (scaled .one (by linarith)).add h.2.1
  · rw [show t' • (1 : Matrix (Fin n) (Fin n) ℂ) - H = (t' - t) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t • 1 - H) by module]
    exact (scaled .one (by linarith)).add h.2.2

theorem some_big (H : Matrix (Fin n) (Fin n) ℂ) (h : Hᴴ = H) : ∃ t, Big t H := by
  have hH : H.IsHermitian := h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i, |hH.eigenvalues i| ≤ t := ⟨∑ i, |hH.eigenvalues i|, fun i => Finset.single_le_sum (f := fun i => |hH.eigenvalues i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩
  let W := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hW : W * star W = 1 := Unitary.coe_mul_star_self _
  have sp : H = W * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star W := hH.spectral_theorem
  have one : ∀ r : ℝ, r • (1 : Matrix (Fin n) (Fin n) ℂ) = W * diagonal (fun _ => (r : ℂ)) * star W := fun r => by
    have : diagonal (fun _ : Fin n => (r : ℂ)) = r • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [this, mul_smul_comm, smul_mul_assoc, mul_one, hW]
  refine ⟨|t| + 1, by positivity, ?_, ?_⟩
  · rw [one, sp, ← add_mul, ← mul_add, diagonal_add]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    have := abs_le.1 ((ht i).trans (le_abs_self t))
    change (0 : ℂ) ≤ _
    rw [← ofReal_add]; exact_mod_cast (by linarith : (0 : ℝ) ≤ |t| + 1 + hH.eigenvalues i)
  · rw [one, sp, ← sub_mul, ← mul_sub, diagonal_sub]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    have := abs_le.1 ((ht i).trans (le_abs_self t))
    change (0 : ℂ) ≤ _
    rw [← ofReal_sub]; exact_mod_cast (by linarith : (0 : ℝ) ≤ |t| + 1 - hH.eigenvalues i)

/-- The answer that stands halfway between the sure answer and nothing, moved by `H` on the scale `t`. -/
noncomputable def moved (t : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℂ) + t⁻¹ • H)

theorem moved_answer {t : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (h : Big t H) (hB : H ∈ B) : Answer B (moved t H) := by
  have t0 := h.1.ne'
  refine ⟨B.smul_mem (B.add_mem B.one_mem (B.smul_mem hB _)) _, ?_, ?_⟩
  · rw [show moved t H = (1 / 2 * t⁻¹ : ℝ) • (t • (1 : Matrix (Fin n) (Fin n) ℂ) + H) by
      rw [moved, smul_add, smul_add, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ t0, mul_one]]
    exact scaled h.2.1 (by have := h.1; positivity)
  · rw [show 1 - moved t H = (1 / 2 * t⁻¹ : ℝ) • (t • (1 : Matrix (Fin n) (Fin n) ℂ) - H) by
      rw [moved, smul_sub, smul_add, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ t0, mul_one]; module]
    exact scaled h.2.2 (by have := h.1; positivity)

/-- The number that the chances give to `H`, read on the scale `t`. -/
noncomputable def number (p : Matrix (Fin n) (Fin n) ℂ → ℝ) (t : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : ℝ := t * (2 * p (moved t H) - 1)

theorem half (c : Chances B p) : p ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 / 2 := by
  rw [part c answer_one (by norm_num) (by norm_num), c.sure, mul_one]

/-- Two answers, half of each. -/
theorem mixed (c : Chances B p) {E F : Matrix (Fin n) (Fin n) ℂ} (hE : Answer B E) (hF : Answer B F) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    p (s • E + (1 - s) • F) = s * p E + (1 - s) * p F := by
  rw [c.add _ _ (answer_smul hE h0 h1) (answer_smul hF (by linarith) (by linarith)), part c hE h0 h1, part c hF (by linarith) (by linarith)]
  have a := answer_smul hE h0 h1; have b := answer_smul hF (t := 1 - s) (by linarith) (by linarith)
  refine ⟨B.add_mem a.1 b.1, a.2.1.add b.2.1, ?_⟩
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - (s • E + (1 - s) • F) = s • (1 - E) + (1 - s) • (1 - F) by module]
  exact (scaled hE.2.2 h0).add (scaled hF.2.2 (by linarith))

/-- The scale does not matter. -/
theorem any_scale (c : Chances B p) {t t' : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (hB : H ∈ B) (h : Big t H) (h' : Big t' H) : number p t H = number p t' H := by
  have up : ∀ t t', Big t H → t ≤ t' → number p t' H = number p t H := fun t t' h le => by
    have t0 := h.1; have t0' := t0.trans_le le
    have e : moved t' H = (t / t') • moved t H + (1 - t / t') • ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      have : t'⁻¹ = t / t' * t⁻¹ := by field_simp
      rw [moved, moved, this]; module
    rw [number, number, e, mixed c (moved_answer h hB) (answer_smul answer_one (by norm_num) (by norm_num)) (by positivity) (by rwa [div_le_one t0']), half c]
    field_simp; ring
  rcases le_total t t' with l | l
  · exact (up t t' h l).symm
  · exact up t' t h' l

theorem number_add (c : Chances B p) {t : ℝ} {H K : Matrix (Fin n) (Fin n) ℂ} (hH : H ∈ B) (hK : K ∈ B) (h : Big t H) (k : Big t K) (hk : Big t (H + K)) :
    number p t (H + K) = number p t H + number p t K := by
  have e : (1 / 2 : ℝ) • moved t (H + K) + (1 - 1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (1 / 2 : ℝ) • moved t H + (1 - 1 / 2 : ℝ) • moved t K := by
    rw [moved, moved, moved]; module
  have := congrArg p e
  rw [mixed c (moved_answer hk (B.add_mem hH hK)) (answer_smul answer_one (by norm_num) (by norm_num)) (by norm_num) (by norm_num),
    mixed c (moved_answer h hH) (moved_answer k hK) (by norm_num) (by norm_num), half c] at this
  rw [number, number, number]; linear_combination 4 * t * this

theorem number_smul (c : Chances B p) {t r : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H ∈ B) (h : Big t H) (r0 : 0 ≤ r) :
    number p ((r + 1) * t) (r • H) = r * number p t H := by
  have t0 := h.1; have r1 : (r + 1) ≠ 0 := by positivity
  have e : moved ((r + 1) * t) (r • H) = (r / (r + 1)) • moved t H + (1 - r / (r + 1)) • ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    have : ((r + 1) * t)⁻¹ * r = r / (r + 1) * t⁻¹ := by field_simp
    rw [moved, moved, smul_smul ((r + 1) * t)⁻¹ r, this]; module
  rw [number, number, e, mixed c (moved_answer h hH) (answer_smul answer_one (by norm_num) (by norm_num)) (by positivity) (by rw [div_le_one (by positivity)]; linarith), half c]
  field_simp; ring

theorem big_smul {t r : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (h : Big t H) (r0 : 0 ≤ r) : Big ((r + 1) * t) (r • H) := by
  have t0 := h.1
  refine ⟨by positivity, ?_, ?_⟩
  · rw [show ((r + 1) * t) • (1 : Matrix (Fin n) (Fin n) ℂ) + r • H = r • (t • (1 : Matrix (Fin n) (Fin n) ℂ) + H) + t • (1 : Matrix (Fin n) (Fin n) ℂ) by module]
    exact (scaled h.2.1 r0).add (scaled .one t0.le)
  · rw [show ((r + 1) * t) • (1 : Matrix (Fin n) (Fin n) ℂ) - r • H = r • (t • (1 : Matrix (Fin n) (Fin n) ℂ) - H) + t • (1 : Matrix (Fin n) (Fin n) ℂ) by module]
    exact (scaled h.2.2 r0).add (scaled .one t0.le)

theorem big_neg {t : ℝ} {H : Matrix (Fin n) (Fin n) ℂ} (h : Big t H) : Big t (-H) := ⟨h.1, by simpa [sub_eq_add_neg] using h.2.2, by simpa using h.2.1⟩

/-- Everything that can be asked and is its own reverse. -/
def Own (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {H | H ∈ B ∧ Hᴴ = H}
  add_mem' a b := ⟨B.add_mem a.1 b.1, by rw [conjTranspose_add, a.2, b.2]⟩
  zero_mem' := ⟨B.zero_mem, conjTranspose_zero⟩
  smul_mem' r _ h := ⟨B.smul_mem h.1 r, by rw [conjTranspose_smul, h.2, star_trivial]⟩

/-- **The chances are linear.** One linear rule on everything that can be asked and is its own reverse agrees with them on every answer. -/
theorem linear_rule (c : Chances B p) : ∃ L : Own B →ₗ[ℝ] ℝ, ∀ (E : Matrix (Fin n) (Fin n) ℂ) (h : Answer B E), L ⟨E, h.1, h.2.1.1⟩ = p E := by
  classical
  choose t ht using fun H : Own B => some_big H.1 H.2.2
  have is : ∀ (H : Own B) (s : ℝ), Big s H.1 → number p (t H) H.1 = number p s H.1 := fun H s hs => any_scale c H.2.1 (ht H) hs
  have add : ∀ H K : Own B, number p (t (H + K)) (H + K).1 = number p (t H) H.1 + number p (t K) K.1 := fun H K => by
    have a := (ht H).1; have b := (ht K).1; have d := (ht (H + K)).1
    let s := t H + t K + t (H + K)
    have h1 : Big s H.1 := big_up (ht H) (by simp only [s]; linarith)
    have h2 : Big s K.1 := big_up (ht K) (by simp only [s]; linarith)
    have h3 : Big s (H + K).1 := big_up (ht (H + K)) (by simp only [s]; linarith)
    rw [is H s h1, is K s h2, is (H + K) s h3]; exact number_add c H.2.1 K.2.1 h1 h2 h3
  have pos : ∀ (r : ℝ) (H : Own B), 0 ≤ r → number p (t (r • H)) (r • H).1 = r * number p (t H) H.1 := fun r H r0 => by
    rw [is (r • H) ((r + 1) * t H) (big_smul (ht H) r0)]; exact number_smul c H.2.1 (ht H) r0
  have neg : ∀ H : Own B, number p (t (-H)) (-H).1 = -number p (t H) H.1 := fun H => by
    have z := pos 0 H le_rfl
    have a := add H (-H)
    rw [zero_smul, zero_mul] at z
    rw [add_neg_cancel, z] at a; linarith
  refine ⟨{ toFun := fun H => number p (t H) H.1, map_add' := add, map_smul' := fun r H => ?_ }, fun E h => ?_⟩
  · rcases le_total 0 r with r0 | r0
    · exact pos r H r0
    · have := neg ((-r) • H)
      rw [pos (-r) H (by linarith), show -((-r) • H) = r • H from Subtype.ext (by simp)] at this
      rw [RingHom.id_apply, smul_eq_mul, this]; ring
  · have hb : Big 1 E := ⟨one_pos, by rw [one_smul]; exact .add .one h.2.1, by rw [one_smul]; exact h.2.2⟩
    change number p _ E = p E
    rw [is ⟨E, h.1, h.2.1.1⟩ 1 hb, number, show moved 1 E = (1 / 2 : ℝ) • E + (1 - 1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) by rw [moved, inv_one]; module,
      mixed c h answer_one (by norm_num) (by norm_num), c.sure]
    ring

/-! ## The density -/

theorem trace_real {R H : Matrix (Fin n) (Fin n) ℂ} (hR : Rᴴ = R) (hH : Hᴴ = H) : (((R * H).trace.re : ℝ) : ℂ) = (R * H).trace := by
  have : star (R * H).trace = (R * H).trace := by rw [← trace_conjTranspose, conjTranspose_mul, hR, hH, trace_mul_comm]
  exact conj_eq_iff_re.1 this

/-- A matrix that is its own reverse and gives no square a negative number is positive. The squares are those of its own polynomials, so they are
among what can be asked. -/
theorem positive_by_squares {R : Matrix (Fin n) (Fin n) ℂ} (hB : R ∈ B) (hR : Rᴴ = R) (sq : ∀ K ∈ B, Kᴴ = K → 0 ≤ (R * (K * K)).trace.re) : R.PosSemidef := by
  classical
  have hH : R.IsHermitian := hR
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro j
  by_contra neg
  have neg : hH.eigenvalues j < 0 := not_le.1 neg
  let f : Polynomial ℝ := ∏ i ∈ Finset.univ.filter (fun i => 0 ≤ hH.eigenvalues i), (Polynomial.X - Polynomial.C (hH.eigenvalues i))
  let W := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) hH.eigenvectorUnitary
  have sp : R = φ (diagonal fun i => (hH.eigenvalues i : ℂ)) := hH.spectral_theorem
  have poly : ∀ g : Polynomial ℝ, Polynomial.aeval R g = φ (diagonal fun i => ((g.eval (hH.eigenvalues i) : ℝ) : ℂ)) := fun g => by
    conv_lhs => rw [sp, Polynomial.aeval_algHom_apply]
    congr 1
    have := Polynomial.aeval_algHom_apply (diagonalAlgHom (n := Fin n) (α := ℂ) ℝ) (fun i => (hH.eigenvalues i : ℂ)) g
    rw [show (diagonal fun i => (hH.eigenvalues i : ℂ)) = diagonalAlgHom (n := Fin n) (α := ℂ) ℝ (fun i => (hH.eigenvalues i : ℂ)) from rfl, this]
    change diagonal _ = diagonal _
    congr 1; funext i
    have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : Fin n => ℂ) i) (fun i => (hH.eigenvalues i : ℂ)) g
    rw [show (Polynomial.aeval (fun i => (hH.eigenvalues i : ℂ)) g) i = Pi.evalAlgHom ℝ (fun _ : Fin n => ℂ) i (Polynomial.aeval (fun i => (hH.eigenvalues i : ℂ)) g) from rfl, ← this]
    change Polynomial.aeval ((algebraMap ℝ ℂ) (hH.eigenvalues i)) g = _
    rw [Polynomial.aeval_algebraMap_apply]; simp
  have fB : Polynomial.aeval R f ∈ B := by
    have := (Polynomial.aeval (⟨R, hB⟩ : B) f).2
    rwa [← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply] at this
  have fH : (Polynomial.aeval R f)ᴴ = Polynomial.aeval R f := by
    rw [poly, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 2; funext i; simp
  have val : (R * (Polynomial.aeval R f * Polynomial.aeval R f)).trace.re = ∑ i, hH.eigenvalues i * (f.eval (hH.eigenvalues i) * f.eval (hH.eigenvalues i)) := by
    have : R * (Polynomial.aeval R f * Polynomial.aeval R f) = φ (diagonal fun i => ((hH.eigenvalues i * (f.eval (hH.eigenvalues i) * f.eval (hH.eigenvalues i)) : ℝ) : ℂ)) := by
      conv_lhs => rw [poly]
      nth_rewrite 1 [sp]
      rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2; funext i; push_cast; ring
    rw [this]
    change (W * diagonal _ * star W).trace.re = _
    rw [mul_assoc, trace_mul_comm, mul_assoc, show star W * W = 1 from Unitary.coe_star_mul_self _, mul_one, trace_diagonal, ← ofReal_sum, ofReal_re]
  have bad : ∑ i, hH.eigenvalues i * (f.eval (hH.eigenvalues i) * f.eval (hH.eigenvalues i)) < 0 := by
    refine Finset.sum_neg' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rcases le_or_gt 0 (hH.eigenvalues i) with h | h
      · have : f.eval (hH.eigenvalues i) = 0 := by
          rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) (by simp)
        rw [this]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _)
    · have : f.eval (hH.eigenvalues j) ≠ 0 := by
        rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
        have := (Finset.mem_filter.1 hi).2
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; linarith
      exact mul_neg_of_neg_of_pos neg (mul_self_pos.2 this)
  linarith [sq _ fB fH]

/-- **Theorem 5. The trace rule.** Chances that are never negative, sum to one and are additive are given by one density matrix. It is among what can
be asked, and it is the only one there. -/
theorem trace_rule (c : Chances B p) : ∃ R ∈ B, R.PosSemidef ∧ R.trace = 1 ∧ (∀ E, Answer B E → p E = (R * E).trace.re) ∧
    ∀ R' ∈ B, R'ᴴ = R' → (∀ E, Answer B E → p E = (R' * E).trace.re) → R' = R := by
  obtain ⟨L, hL⟩ := linear_rule c
  let Φ : Own B →ₗ[ℝ] Module.Dual ℝ (Own B) := LinearMap.mk₂ ℝ (fun R H : Own B => (R.1 * H.1).trace.re)
    (fun a b h => by simp [add_mul]) (fun r a h => by simp) (fun a h k => by simp [mul_add]) (fun r a h => by simp)
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro R hR
    have h0 : (R.1 * R.1).trace.re = 0 := congrArg (fun f : Module.Dual ℝ (Own B) => f R) hR
    have h1 : (R.1ᴴ * R.1).trace = 0 := by rw [R.2.2, ← trace_real R.2.2 R.2.2, h0, ofReal_zero]
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h1)
  obtain ⟨R, hR⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 inj L
  have rule : ∀ H : Own B, L H = (R.1 * H.1).trace.re := fun H => by rw [← hR]; rfl
  have onE : ∀ E, Answer B E → p E = (R.1 * E).trace.re := fun E h => by rw [← hL E h, rule]
  refine ⟨R.1, R.2.1, positive_by_squares R.2.1 R.2.2 fun K hK hH => ?_, ?_, onE, fun R' hB hH h => ?_⟩
  · have mB : K * K ∈ B := B.mul_mem hK hK
    have ps : (K * K).PosSemidef := by have := posSemidef_conjTranspose_mul_self K; rwa [hH] at this
    obtain ⟨t, ht⟩ := some_big (K * K) ps.1
    have a : Answer B (t⁻¹ • (K * K)) := by
      refine ⟨B.smul_mem mB _, scaled ps (inv_nonneg.2 ht.1.le), ?_⟩
      rw [show 1 - t⁻¹ • (K * K) = t⁻¹ • (t • (1 : Matrix (Fin n) (Fin n) ℂ) - K * K) by rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]]
      exact scaled ht.2.2 (inv_nonneg.2 ht.1.le)
    have := c.nonneg _ a
    rw [onE _ a, mul_smul_comm, trace_smul, smul_re, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this (inv_pos.2 ht.1)
  · have := onE 1 answer_one
    rw [c.sure, mul_one] at this
    have r := trace_real R.2.2 (conjTranspose_one (n := Fin n) (α := ℂ))
    rw [mul_one, ← this, ofReal_one] at r; exact r.symm
  · have all : ∀ H : Own B, (R'  * H.1).trace.re = (R.1 * H.1).trace.re := fun H => by
      obtain ⟨t, ht⟩ := some_big H.1 H.2.2
      have a := h _ (moved_answer (B := B) ht H.2.1); have b := onE _ (moved_answer (B := B) ht H.2.1)
      have a1 := h 1 answer_one; have b1 := onE 1 answer_one
      rw [moved, mul_smul_comm, mul_add, mul_smul_comm, trace_smul, trace_add, trace_smul, smul_re, add_re, smul_re, smul_eq_mul, smul_eq_mul] at a b
      have t0 := inv_pos.2 ht.1
      have : t⁻¹ * (R' * H.1).trace.re = t⁻¹ * (R.1 * H.1).trace.re := by linarith
      exact mul_left_cancel₀ t0.ne' this
    have d : (⟨R', hB, hH⟩ : Own B) = R := inj (LinearMap.ext all)
    exact congrArg Subtype.val d

end PaperFive

#print axioms PaperFive.trace_rule
