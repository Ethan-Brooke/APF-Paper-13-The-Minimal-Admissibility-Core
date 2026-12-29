/-
Paper 5, Theorem 4 and Example 6. Every effect is an available answer, at its full strength.

With the negation of each answer alone, answers can be had up to scale only (`WithItsNo`). Whether an answer can be had at its full strength does not follow: a detector whose contrast is limited to one half has with
each answer its negation, and never gives a sure answer. It does follow if two available answers whose sum does not exceed the sure one can be answers to one question.
-/
import TheTraceRule
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace PaperFive

variable {n : ℕ} {B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- **Available answers,** at their own strength. The sure answer is among them. With each its negation. Each may be accepted with a chance `r`. Two of them whose sum is no more than the sure answer can be answers
to one question, so that "one or the other" is an answer. And they are enough to span everything that is its own adjoint -/
structure Available (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (O : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  own : ∀ E ∈ O, Answer B E
  sure : 1 ∈ O
  no : ∀ E ∈ O, 1 - E ∈ O
  part : ∀ E ∈ O, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r • E ∈ O
  both : ∀ E ∈ O, ∀ F ∈ O, (1 - (E + F)).PosSemidef → E + F ∈ O
  enough : ∀ H ∈ B, Hᴴ = H → H ∈ Submodule.span ℝ O

variable {O : Set (Matrix (Fin n) (Fin n) ℂ)}

/-- what the available answers span are the multiples of differences of two of them -/
theorem two_of_them (h : Available B O) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H ∈ Submodule.span ℝ O) : ∃ t : ℝ, 0 < t ∧ ∃ u ∈ O, ∃ v ∈ O, H = t • (u - v) := by
  have zero : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ O := by simpa using h.no 1 h.sure
  -- a mixture of two available answers is available
  have mix : ∀ u ∈ O, ∀ v ∈ O, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s = 1 → r • u + s • v ∈ O := fun u hu v hv r s hr hs e => by
    refine h.both _ (h.part u hu r hr (by linarith)) _ (h.part v hv s hs (by linarith)) ?_
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - (r • u + s • v) = r • (1 - u) + s • (1 - v) by
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = (r + s) • 1 by rw [e, one_smul]]; simp only [e, one_smul]; rw [smul_sub, smul_sub]
      nth_rewrite 1 [show (1 : Matrix (Fin n) (Fin n) ℂ) = (r + s) • 1 by rw [e, one_smul]]; module]
    exact (scaled (h.own u hu).2.2 hr).add (scaled (h.own v hv).2.2 hs)
  induction hH using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, x, hx, 0, zero, by simp⟩
  | zero => exact ⟨1, one_pos, 0, zero, 0, zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, t0, u, hu, v, hv, rfl⟩ := hx
    obtain ⟨s, s0, u', hu', v', hv', rfl⟩ := hy
    have ts : 0 < t + s := by linarith
    have e : t / (t + s) + s / (t + s) = 1 := by rw [← add_div, div_self ts.ne']
    refine ⟨t + s, ts, _, mix u hu u' hu' (t / (t + s)) (s / (t + s)) (by positivity) (by positivity) e, _, mix v hv v' hv' (t / (t + s)) (s / (t + s)) (by positivity) (by positivity) e, ?_⟩
    have a : (t + s) * (t / (t + s)) = t := by field_simp
    have b : (t + s) * (s / (t + s)) = s := by field_simp
    simp only [smul_sub, smul_add, smul_smul, a, b]; abel
  | smul r x _ hx =>
    obtain ⟨t, t0, u, hu, v, hv, rfl⟩ := hx
    rcases lt_trichotomy r 0 with q | q | q
    · refine ⟨-r * t, mul_pos (by linarith) t0, v, hv, u, hu, ?_⟩
      rw [smul_smul, show -r * t = -(r * t) by ring, neg_smul, ← smul_neg, neg_sub]
    · subst q; exact ⟨1, one_pos, 0, zero, 0, zero, by simp⟩
    · exact ⟨r * t, mul_pos q t0, u, hu, v, hv, by rw [smul_smul]⟩

/-- **Every effect is an available answer, at its full strength** -/
theorem at_full_strength (h : Available B O) : O = {E | Answer B E} := by
  refine Set.Subset.antisymm h.own fun A hA => ?_
  obtain ⟨t, t0, u, hu, v, hv, e⟩ := two_of_them h (h.enough A hA.1 hA.2.1.1)
  -- a whole number of parts, each small enough
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have N0 : (0 : ℝ) < N := t0.trans_le hN
  let r : ℝ := t / N
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := (div_le_one N0).2 hN
  have s0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have s1 : (N : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun q => by rw [q] at N0; simp at N0)
    exact inv_le_one_of_one_le₀ this
  have small : (N : ℝ)⁻¹ • A = r • u - r • v := by rw [e, smul_smul, ← smul_sub, show (N : ℝ)⁻¹ * t = r by simp only [r]; ring]
  have one : (N : ℝ)⁻¹ • A ∈ O := by
    have a := h.no _ (h.part u hu r r0 r1)
    have b := h.both _ a _ (h.part v hv r r0 r1) (by
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - r • u + r • v) = (N : ℝ)⁻¹ • A by rw [small]; abel]; exact scaled hA.2.1 s0)
    have c := h.no _ b
    rwa [show (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - r • u + r • v) = (N : ℝ)⁻¹ • A by rw [small]; abel] at c
  have many : ∀ k : ℕ, k ≤ N → ((k : ℝ) * (N : ℝ)⁻¹) • A ∈ O := by
    intro k; induction k with
    | zero => intro _; simpa using h.no 1 h.sure
    | succ k ih =>
      intro hk
      have := h.both _ (ih (by omega)) _ one (by
        rw [← add_smul]
        have l : (k : ℝ) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ ≤ 1 := by
          rw [show (k : ℝ) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ = (k + 1) * (N : ℝ)⁻¹ by ring, ← div_eq_mul_inv, div_le_one N0]; exact_mod_cast hk
        exact (answer_smul hA (by positivity) l).2.2)
      rw [← add_smul] at this
      push_cast; rwa [show ((k : ℝ) + 1) * (N : ℝ)⁻¹ = k * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ by ring]
  have := many N le_rfl
  rwa [mul_inv_cancel₀ N0.ne', one_smul] at this

/-! ## A detector of limited contrast

Two places, and an answer is a pair of numbers from 0 to 1, how often it is given at each place. The detector gives only answers whose two numbers differ by at most one half. -/

/-- the answers of a detector whose contrast is at most one half -/
def dull : Set (ℝ × ℝ) := {e | 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1 ∧ |e.1 - e.2| ≤ 1 / 2}

/-- **up to scale it has every answer, and not at full strength.** It has the sure answer, with each answer the negation and every part, and every positive pair is a multiple of one of its answers. But "the first place
for sure" is not among them. The condition that fails is the one on sums: twice one half of it -/
theorem limited_contrast : ((1, 1) : ℝ × ℝ) ∈ dull ∧ (∀ e ∈ dull, (1 - e.1, 1 - e.2) ∈ dull) ∧ (∀ e ∈ dull, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r * e.1, r * e.2) ∈ dull) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ t : ℝ, 0 < t ∧ ∃ e ∈ dull, (a, b) = (t * e.1, t * e.2)) ∧
    ((1, 0) : ℝ × ℝ) ∉ dull ∧ ((1 / 2, 0) : ℝ × ℝ) ∈ dull := by
  refine ⟨by norm_num [dull], ?_, ?_, ?_, by norm_num [dull], by norm_num [dull]⟩
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    refine ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith, ?_⟩
    simp only; rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]; exact h5
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4, h5⟩ r r0 r1
    simp only at h1 h2 h3 h4 h5
    refine ⟨mul_nonneg r0 h1, mul_le_one₀ r1 h1 h2, mul_nonneg r0 h3, mul_le_one₀ r1 h3 h4, ?_⟩
    simp only; rw [← mul_sub, abs_mul, abs_of_nonneg r0]
    nlinarith [abs_nonneg (a - b)]
  · intro a b ha hb
    have s : 0 < 2 * (a + b) + 1 := by linarith
    refine ⟨2 * (a + b) + 1, s, (a / (2 * (a + b) + 1), b / (2 * (a + b) + 1)), ⟨by positivity, ?_, by positivity, ?_, ?_⟩, ?_⟩
    · simp only; rw [div_le_one s]; linarith
    · simp only; rw [div_le_one s]; linarith
    · simp only; rw [← sub_div, abs_div, abs_of_pos s, div_le_iff₀ s, abs_le]; constructor <;> linarith
    · simp only [Prod.mk.injEq]; constructor <;> field_simp

end PaperFive

#print axioms PaperFive.at_full_strength
#print axioms PaperFive.limited_contrast
