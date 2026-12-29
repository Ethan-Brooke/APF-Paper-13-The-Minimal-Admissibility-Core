/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# The simple model, proved from itself

This file imports Mathlib alone, and there is no drawing in it.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Simple

variable {n m : ℕ}

/-! ## 1. The model, in bits -/

/-- **`n` pairs of bits** -/
abbrev Bits (n : ℕ) : Type := Fin n → Bool × Bool

/-- **the turn.** Four of them come round -/
def turn (p : Bool × Bool) : Bool × Bool := (!p.2, p.1)

/-- the steps there are: turn one pair, or work one mover -/
abbrev Step (n m : ℕ) : Type := Fin n ⊕ Fin m

-- **the movers.** Mover `j` brings to place `a` the pair that stands at `σ j a`
variable (σ : Fin m → Equiv.Perm (Fin n))

/-- what a step does -/
def step : Step n m → Bits n → Bits n
  | .inl r, x => fun a => if a = r then turn (x a) else x a
  | .inr j, x => fun a => x (σ j a)

/-- **a run:** steps one after another -/
def steps (u : List (Step n m)) (x : Bits n) : Bits n := u.foldl (fun x s => step σ s x) x

/-- **the score:** how many of the `2n` bits are alike, less `n` -/
def score (e x : Bits n) : ℤ := (∑ a, (((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat) : ℕ) - n

/-- a heap scored against itself: every one with every one -/
def self (H : List (Bits n)) : ℤ := (H.map fun e => (H.map fun x => score e x).sum).sum

/-- several runs merged, done to a heap: every run to every one -/
def done (S : List (List (Step n m))) (H : List (Bits n)) : List (Bits n) := S.flatMap fun u => H.map (steps σ u)

/-- **the share** of an event `E` on a state `F`. A state is a list of heaps, and an event a list of runs merged. What comes of each is scored against itself, and the whole is taken out of `N` times what the state scores -/
noncomputable def share (N : ℕ) (E : List (List (List (Step n m)))) (F : List (List (Bits n))) : ℝ :=
  ((E.map fun S => (F.map fun H => self (done σ S H)).sum).sum : ℤ) / (N * ((F.map self).sum : ℤ))

/-- the movers join the places: from any place one can go to any place -/
def Joined : Prop := ∀ a b : Fin n, Relation.ReflTransGen (fun a c => ∃ j, σ j a = c) a b

/-! ## 2. The numbers -/

/-- a pair as one number, `±1 ± i` -/
def z (x : Bits n) (a : Fin n) : ℂ := (if (x a).1 then 1 else -1) + (if (x a).2 then 1 else -1) * I

/-- a heap's number, and a step's and a run's matrix -/
def zs (H : List (Bits n)) : Fin n → ℂ := (H.map z).sum
def M1 : Step n m → Matrix (Fin n) (Fin n) ℂ
  | .inl r => diagonal fun a => if a = r then I else 1
  | .inr j => of fun a b => if b = σ j a then 1 else 0
def M (u : List (Step n m)) : Matrix (Fin n) (Fin n) ℂ := (u.map (M1 σ)).reverse.prod
def Ms (S : List (List (Step n m))) : Matrix (Fin n) (Fin n) ℂ := (S.map (M σ)).sum

/-- a state as a matrix, and what an event asks -/
noncomputable def ρ (F : List (List (Bits n))) : Matrix (Fin n) (Fin n) ℂ :=
  let R := (F.map fun H => vecMulVec (zs H) (star (zs H))).sum; R.trace⁻¹ • R
noncomputable def A (N : ℕ) (E : List (List (List (Step n m)))) : Matrix (Fin n) (Fin n) ℂ := (N : ℂ)⁻¹ • (E.map fun S => (Ms σ S)ᴴ * Ms σ S).sum
/-- a state that is not nothing: some heap in it does not cancel -/
def Live (F : List (List (Bits n))) : Prop := ∃ H ∈ F, zs H ≠ 0

/-! ## 3. What follows -/

/-! ## 3. What follows -/

/-- a pair as a number -/
def val (p : Bool × Bool) : ℂ := (if p.1 then 1 else -1) + (if p.2 then 1 else -1) * I

theorem val_turn (p : Bool × Bool) : val (turn p) = I * val p := by
  obtain ⟨a, b⟩ := p; cases a <;> cases b <;> simp [val, turn, mul_add] <;> ring

theorem turn_is (p : Bool × Bool) : z (fun _ : Fin 1 => turn p) 0 = I * z (fun _ : Fin 1 => p) 0 := val_turn p

/-- **the score is half the real part of the inner product** -/
theorem score_is (e x : Bits n) : (score e x : ℝ) = (star (z e) ⬝ᵥ z x).re / 2 := by
  have one : ∀ p q : Bool × Bool, (((p.1 == q.1).toNat + (p.2 == q.2).toNat : ℕ) : ℝ) - 1 = (star (val p) * val q).re / 2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val] <;> norm_num
  have all : (star (z e) ⬝ᵥ z x).re / 2 = ∑ a, ((((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat : ℕ) - 1 : ℝ) := by
    rw [dotProduct, re_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => (one (e a) (x a)).symm
  rw [all, Finset.sum_sub_distrib, score]; push_cast; simp

theorem step_is (s : Step n m) (x : Bits n) : z (step σ s x) = M1 σ s *ᵥ z x := by
  rcases s with r | j
  · funext a; rw [M1, mulVec_diagonal]
    by_cases e : a = r
    · simp only [step, z, if_pos e]; exact val_turn (x a)
    · simp only [step, z, if_neg e, one_mul]
  · funext a
    rw [M1, mulVec, dotProduct, Finset.sum_eq_single (σ j a) (fun b _ hb => by simp [hb]) (by simp), of_apply, if_pos rfl, one_mul]; rfl

/-- **a run is a matrix** -/
theorem run_is (u : List (Step n m)) (x : Bits n) : z (steps σ u x) = M σ u *ᵥ z x := by
  induction u generalizing x with
  | nil => simp [steps, M]
  | cons s u ih => show z (steps σ u (step σ s x)) = _; rw [ih, step_is, mulVec_mulVec]; simp [M]

/-- and a unitary one -/
theorem run_unitary (u : List (Step n m)) : (M σ u)ᴴ * M σ u = 1 := by
  have one : ∀ s, (M1 σ s)ᴴ * M1 σ s = 1 := fun s => by
    rcases s with r | j
    · rw [M1, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
      by_cases e : a = r <;> simp [e]
    · ext a b
      rw [mul_apply, Finset.sum_eq_single ((σ j).symm a)]
      · simp [M1, one_apply, eq_comm]
      · intro c _ h; simp [M1]; intro _ e; exact h (by rw [e]; simp)
      · simp
  induction u with
  | nil => simp [M]
  | cons s u ih =>
    have : M σ (s :: u) = M σ u * M1 σ s := by simp [M]
    rw [this, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M σ u)ᴴ, ih, Matrix.one_mul, one]

theorem zs_cons (x : Bits n) (H : List (Bits n)) : zs (x :: H) = z x + zs H := by simp [zs]

/-- **heaps add up, so runs merged interfere** -/
theorem done_is (S : List (List (Step n m))) (H : List (Bits n)) : zs (done σ S H) = Ms σ S *ᵥ zs H := by
  have one : ∀ u, zs (H.map (steps σ u)) = M σ u *ᵥ zs H := fun u => by
    induction H with
    | nil => simp [zs]
    | cons x H ih => rw [List.map_cons, zs_cons, zs_cons, mulVec_add, ih, run_is]
  induction S with
  | nil => simp [done, Ms, zs]
  | cons u S ih =>
    have : zs (done σ (u :: S) H) = zs (H.map (steps σ u)) + zs (done σ S H) := by simp [done, zs]
    rw [this, ih, one, ← add_mulVec]; simp [Ms]

/-- **a heap against itself is the square of its number,** halved -/
theorem self_is (H : List (Bits n)) : (self H : ℝ) = (star (zs H) ⬝ᵥ zs H).re / 2 := by
  have key : ∀ G : List (Bits n), ((G.map fun e => (H.map fun x => score e x).sum).sum : ℝ) = (star (zs G) ⬝ᵥ zs H).re / 2 := fun G => by
    have one : ∀ e, ((H.map fun x => score e x).sum : ℝ) = (star (z e) ⬝ᵥ zs H).re / 2 := fun e => by
      induction H with
      | nil => simp [zs]
      | cons x H ih => rw [List.map_cons, List.sum_cons, zs_cons, dotProduct_add, add_re, Int.cast_add, ih, score_is]; ring
    induction G with
    | nil => simp [zs]
    | cons e G ih => rw [List.map_cons, List.sum_cons, zs_cons, star_add, add_dotProduct, add_re, Int.cast_add, ih, one]; ring
  exact key H

/-! ### Some facts on whole numbers and matrices -/

theorem sum_of_units (z : GaussianInt) : ∃ a b c d : ℕ, (z : ℂ) = a • I ^ 0 + b • I ^ 2 + (c • I ^ 1 + d • I ^ 3) := by
  refine ⟨z.re.toNat, (-z.re).toNat, z.im.toNat, (-z.im).toNat, ?_⟩
  have h : ∀ k : ℤ, ((k.toNat : ℕ) : ℂ) - (((-k).toNat : ℕ) : ℂ) = k := fun k => by
    rw [← Int.cast_natCast, ← Int.cast_natCast (-k).toNat, ← Int.cast_sub]; congr 1; omega
  rw [GaussianInt.toComplex_def, ← h z.re, ← h z.im]; simp [pow_succ]; ring

theorem size_nonneg (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = ∑ r, normSq (v r) := by
  simp only [dotProduct, re_sum, Pi.star_apply]; exact Finset.sum_congr rfl fun r _ => by simp [normSq_apply]

theorem size_zero (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = 0 ↔ v = 0 := by
  rw [size_nonneg, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _]
  exact ⟨fun h => funext fun r => normSq_eq_zero.mp (h r (Finset.mem_univ r)), fun h => by simp [h]⟩

/-! ### whole numbers come near -/

/-- `D` times `z`, cut to whole numbers -/
noncomputable def cut (D : ℕ) (z : ℂ) : GaussianInt := ⟨⌊D * z.re⌋, ⌊D * z.im⌋⟩

theorem cut_near (z : ℂ) : Tendsto (fun D : ℕ => (cut D z : ℂ) / D) atTop (𝓝 z) := by
  have r : ∀ x : ℝ, Tendsto (fun D : ℕ => ((⌊(D : ℝ) * x⌋ : ℝ)) / D) atTop (𝓝 x) := fun x => by
    have lo : Tendsto (fun D : ℕ => x - 1 / (D : ℝ)) atTop (𝓝 x) := by simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with D hD
      have hD : (0 : ℝ) < D := by exact_mod_cast hD
      rw [le_div_iff₀ hD, sub_mul, one_div, inv_mul_cancel₀ hD.ne']; linarith [Int.lt_floor_add_one ((D : ℝ) * x)]
    · filter_upwards [eventually_gt_atTop 0] with D hD
      have hD : (0 : ℝ) < D := by exact_mod_cast hD
      rw [div_le_iff₀ hD]; linarith [Int.floor_le ((D : ℝ) * x)]
  have h := ((continuous_ofReal.tendsto _).comp (r z.re)).add (((continuous_ofReal.tendsto _).comp (r z.im)).mul_const I)
  rw [re_add_im] at h
  refine h.congr fun D => ?_
  simp only [Function.comp, cut, GaussianInt.toComplex_def]; push_cast; ring

/-- how far a whole Gaussian number is from nought, counted along its two sides -/
def far (z : GaussianInt) : ℕ := z.re.natAbs + z.im.natAbs

theorem far_star (z : GaussianInt) : far (star z) = far z := by simp [far]

/-- **what is left over is itself made of whole matrices,** where its diagonal is at least as large as the rest of its row -/
theorem left_over (R : Matrix (Fin n) (Fin n) GaussianInt) (hR : ∀ a b, star (R a b) = R b a) (hd : ∀ a, ((∑ b, if a = b then 0 else far (R a b) : ℕ) : ℤ) ≤ (R a a).re) :
    ∃ Ls : List (Matrix (Fin n) (Fin n) GaussianInt), (Ls.map fun L => Lᴴ * L).sum = 2 • R := by
  let C : AddSubmonoid (Matrix (Fin n) (Fin n) GaussianInt) :=
    { carrier := {M | ∃ Ls : List (Matrix (Fin n) (Fin n) GaussianInt), (Ls.map fun L => Lᴴ * L).sum = M}
      zero_mem' := ⟨[], rfl⟩
      add_mem' := by rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l ++ l', by simp⟩ }
  have diag : ∀ a, single a a (1 : GaussianInt) ∈ C := fun a => ⟨[single a a 1], by simp⟩
  have pairs : ∀ a b, a ≠ b → ∀ u : GaussianInt, star u * u = 1 → single a b u + single b a (star u) + (single a a 1 + single b b 1) ∈ C := fun a b h u hu => by
    refine ⟨[single a a 1 + single a b u], ?_⟩
    simp [Matrix.add_mul, Matrix.mul_add, hu]; abel
  have entry : ∀ a b, a ≠ b → ∀ z : GaussianInt, single a b z + single b a (star z) + far z • (single a a 1 + single b b 1) ∈ C := fun a b h z => by
    obtain ⟨u, hu, hz⟩ : ∃ u : GaussianInt, star u * u = 1 ∧ z.re.natAbs • u = ⟨z.re, 0⟩ := by
      rcases le_total 0 z.re with h | h
      · exact ⟨1, by simp, by apply Zsqrtd.ext <;> simp [abs_of_nonneg h]⟩
      · exact ⟨-1, by simp, by apply Zsqrtd.ext <;> simp [abs_of_nonpos h]⟩
    obtain ⟨v, hv, hz'⟩ : ∃ u : GaussianInt, star u * u = 1 ∧ z.im.natAbs • u = ⟨0, z.im⟩ := by
      rcases le_total 0 z.im with h | h
      · exact ⟨⟨0, 1⟩, by apply Zsqrtd.ext <;> simp, by apply Zsqrtd.ext <;> simp [abs_of_nonneg h]⟩
      · exact ⟨⟨0, -1⟩, by apply Zsqrtd.ext <;> simp, by apply Zsqrtd.ext <;> simp [abs_of_nonpos h]⟩
    have e : z = z.re.natAbs • u + z.im.natAbs • v := by rw [hz, hz']; apply Zsqrtd.ext <;> simp
    have := C.add_mem (C.nsmul_mem (pairs a b h u hu) z.re.natAbs) (C.nsmul_mem (pairs a b h v hv) z.im.natAbs)
    have s1 : single a b z = z.re.natAbs • single a b u + z.im.natAbs • single a b v := by
      conv_lhs => rw [e]
      rw [single_add, smul_single, smul_single]
    have s2 : single b a (star z) = z.re.natAbs • single b a (star u) + z.im.natAbs • single b a (star v) := by
      conv_lhs => rw [e]
      rw [star_add, star_nsmul, star_nsmul, single_add, smul_single, smul_single]
    convert this using 1
    rw [s1, s2, far, add_smul]; simp only [smul_add]; abel
  let w : Fin n → Fin n → ℕ := fun a b => if a = b then 0 else far (R a b)
  have w_symm : ∀ a b, w a b = w b a := fun a b => by
    by_cases h : a = b
    · simp [w, h]
    · simp only [w, if_neg h, if_neg (Ne.symm h)]; rw [← hR a b, far_star]
  let O : Matrix (Fin n) (Fin n) GaussianInt := ∑ a, ∑ b, if a = b then 0 else single a b (R a b)
  have hO : ∑ a, ∑ b, (if a = b then 0 else single b a (star (R a b))) = O := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a = b
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h), hR]
  let W : Matrix (Fin n) (Fin n) GaussianInt := ∑ a, ∑ b, w a b • single a a 1
  have hW : ∑ a, ∑ b, w a b • single b b (1 : GaussianInt) = W := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [w_symm]
  have part : (O + O + (W + W)) ∈ C := by
    have : ∑ a, ∑ b, (if a = b then 0 else single a b (R a b) + single b a (star (R a b)) + far (R a b) • (single a a 1 + single b b 1)) ∈ C :=
      C.sum_mem fun a _ => C.sum_mem fun b _ => by
        split
        · exact C.zero_mem
        · rename_i h; exact entry a b h _
    convert this using 1
    conv_lhs => rw [← hO, ← hW]
    rw [hO, hW]
    have : O + O + (W + W) = O + (∑ a, ∑ b, if a = b then 0 else single b a (star (R a b))) + (W + ∑ a, ∑ b, w a b • single b b (1 : GaussianInt)) := by rw [hO, hW]
    rw [this]
    simp only [O, W, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a = b
    · simp [w, h]
    · simp only [w, if_neg h, smul_add]
  have rest : ∑ a, (2 * ((R a a).re - ∑ b, (w a b : ℤ)).toNat) • single a a (1 : GaussianInt) ∈ C := C.sum_mem fun a _ => C.nsmul_mem (diag a) _
  have total : O + O + (W + W) + ∑ a, (2 * ((R a a).re - ∑ b, (w a b : ℤ)).toNat) • single a a (1 : GaussianInt) = 2 • R := by
    have real : ∀ a, R a a = (((R a a).re : ℤ) : GaussianInt) := fun a => by
      have := congrArg Zsqrtd.im (hR a a)
      apply Zsqrtd.ext
      · simp
      · simp at this ⊢; omega
    have hR' : R = O + ∑ a, single a a (R a a) := by
      conv_lhs => rw [matrix_eq_sum_single R]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ (fun b => if a = b then (0 : Matrix (Fin n) (Fin n) GaussianInt) else single a b (R a b)) (Finset.mem_univ a), if_pos rfl, zero_add, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun b hb => by rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
    have hD : W + W + ∑ a, (2 * ((R a a).re - ∑ b, (w a b : ℤ)).toNat) • single a a (1 : GaussianInt) = 2 • ∑ a, single a a (R a a) := by
      simp only [W, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← add_smul, ← add_smul]
      have h0 : ((∑ b, w a b : ℕ) : ℤ) ≤ (R a a).re := hd a
      have h1 : ((∑ b, w a b + ∑ b, w a b + 2 * ((R a a).re - ∑ b, (w a b : ℤ)).toNat : ℕ) : ℤ) = 2 * (R a a).re := by
        push_cast [Int.toNat_of_nonneg (show 0 ≤ (R a a).re - ∑ b, (w a b : ℤ) by push_cast at h0; linarith)]; ring
      rw [smul_single, smul_single]; congr 1
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_one]
      conv_rhs => rw [real a]
      have := congrArg (Int.cast (R := GaussianInt)) h1
      push_cast at this ⊢; exact this
    rw [add_assoc, hD, ← two_nsmul, ← smul_add, ← hR']
  have := C.add_mem part rest
  rw [total] at this; exact this

/-- no entry of a positive matrix is more than its trace -/
theorem entry_le (X : Matrix (Fin n) (Fin n) ℂ) (h : X.PosSemidef) (a b : Fin n) : ‖X a b‖ ≤ X.trace.re := by
  have d : ∀ c, 0 ≤ (X c c).re := fun c => (Complex.le_def.mp h.diag_nonneg).1
  have t : ∀ c, (X c c).re ≤ X.trace.re := fun c => by
    rw [trace, re_sum]; exact Finset.single_le_sum (f := fun c => (X.diag c).re) (fun i _ => d i) (Finset.mem_univ c)
  obtain ⟨u, hu, hx⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ X a b * u = -‖X a b‖ := by
    refine ⟨-exp (-((X a b).arg * I)), by rw [norm_neg, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I], ?_⟩
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (X a b)]
    rw [mul_neg, mul_assoc, ← exp_add]; simp
  have hu2 : star u * u = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, hu]; simp
  have p := (Complex.le_def.mp (h.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b u))).1
  have sym : X b a = star (X a b) := (h.1.apply b a).symm
  have e : star (Pi.single a 1 + Pi.single b u : Fin n → ℂ) ⬝ᵥ X *ᵥ (Pi.single a 1 + Pi.single b u) = X a a + X a b * u + star (X a b * u) + star u * u * X b b := by
    rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, ← Pi.single_star, ← Pi.single_star]
    simp only [mulVec_single, single_dotProduct, star_one, one_mul, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply, mul_one, sym, star_mul']; ring
  rw [e, hu2, hx] at p
  simp at p
  linarith [t a, t b]

/-- the coefficients of what branches do -/
def co {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) : ℂ := ∑ i, K i a c * star (K i b d)
/-- how far two lists of branches are from each other -/
noncomputable def off {r : ℕ} (K' K : Fin r → Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, ‖co K' a b c d - co K a b c d‖

theorem off_one {r : ℕ} (K' K : Fin r → Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : ∑ c, ∑ d, ‖co K' a b c d - co K a b c d‖ ≤ off K' K :=
  (Finset.single_le_sum (f := fun b => ∑ c, ∑ d, ‖co K' a b c d - co K a b c d‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, ∑ d, ‖co K' a b c d - co K a b c d‖) (fun _ _ => by positivity) (Finset.mem_univ a))

theorem off_act {r : ℕ} (K' K : Fin r → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : ∀ c d, ‖X c d‖ ≤ 1) (a b : Fin n) :
    ‖(∑ i, K' i * X * (K' i)ᴴ) a b - (∑ i, K i * X * (K i)ᴴ) a b‖ ≤ off K' K := by
  have co_is : ∀ K : Fin r → Matrix (Fin n) (Fin n) ℂ, (∑ i, K i * X * (K i)ᴴ) a b = ∑ c, ∑ d, co K a b c d * X c d := fun K => by
    rw [Matrix.sum_apply]
    simp only [mul_apply, conjTranspose_apply, co, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_))
    ring
  rw [co_is, co_is, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (off_one K' K a b)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [← sub_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hX c d)

theorem off_asks {r : ℕ} (K' K : Fin r → Matrix (Fin n) (Fin n) ℂ) (c d : Fin n) : ‖(∑ i, (K' i)ᴴ * K' i) c d - (∑ i, (K i)ᴴ * K i) c d‖ ≤ off K' K := by
  have sq_is : ∀ K : Fin r → Matrix (Fin n) (Fin n) ℂ, (∑ i, (K i)ᴴ * K i) c d = ∑ a, star (co K a a c d) := fun K => by
    rw [Matrix.sum_apply]
    simp only [mul_apply, conjTranspose_apply, co, star_sum, star_mul', star_star]
    exact Finset.sum_comm
  rw [sq_is, sq_is, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← star_sub, norm_star]
  exact ((Finset.single_le_sum (f := fun d => ‖co K' a a c d - co K a a c d‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ d)).trans
    (Finset.single_le_sum (f := fun c => ∑ d, ‖co K' a a c d - co K a a c d‖) (fun _ _ => by positivity) (Finset.mem_univ c))).trans
      (Finset.single_le_sum (f := fun b => ∑ c, ∑ d, ‖co K' a b c d - co K a b c d‖) (fun _ _ => by positivity) (Finset.mem_univ a))

/-- a positive matrix has a root -/
theorem root (A : Matrix (Fin n) (Fin n) ℂ) (h : A.PosSemidef) : ∃ B : Matrix (Fin n) (Fin n) ℂ, Bᴴ * B = A := by
  have hu : (star (h.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) * (h.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 := Unitary.coe_star_mul_self _
  refine ⟨diagonal (fun i => ((Real.sqrt (h.1.eigenvalues i) : ℝ) : ℂ)) * star (h.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), ?_⟩
  conv_rhs => rw [h.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  congr 3; funext i
  simp only [Pi.star_apply, star_def, conj_ofReal, Function.comp, ← ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]; rfl

theorem nat_inv_pos (N : ℕ) : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by rw [show ((N : ℂ)⁻¹) = ((N : ℝ)⁻¹ : ℝ) by push_cast; rfl]; exact Complex.zero_le_real.mpr (by positivity)

/-! ### Shares -/

/-- the heaps of a state, each number with itself, added up -/
def raw (F : List (List (Bits n))) : Matrix (Fin n) (Fin n) ℂ := (F.map fun H => vecMulVec (zs H) (star (zs H))).sum

theorem raw_cons (H : List (Bits n)) (F : List (List (Bits n))) : raw (H :: F) = vecMulVec (zs H) (star (zs H)) + raw F := rfl

theorem self_c (H : List (Bits n)) : ((self H : ℤ) : ℂ) = (star (zs H) ⬝ᵥ zs H) / 2 := by
  have h := self_is H
  have r : star (zs H) ⬝ᵥ zs H = (((star (zs H) ⬝ᵥ zs H).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [dotProduct, mul_comm])
  rw [r, ← ofReal_intCast, h]; push_cast; rfl

theorem scored_is (F : List (List (Bits n))) : (((F.map self).sum : ℤ) : ℂ) = (raw F).trace / 2 := by
  induction F with
  | nil => simp [raw]
  | cons H F ih => rw [List.map_cons, List.sum_cons, Int.cast_add, ih, self_c, raw_cons, trace_add, trace_vecMulVec, dotProduct_comm (zs H)]; ring

theorem paid_is (E : List (List (List (Step n m)))) (F : List (List (Bits n))) :
    (((E.map fun S => (F.map fun H => self (done σ S H)).sum).sum : ℤ) : ℂ) = (raw F * (E.map fun S => (Ms σ S)ᴴ * Ms σ S).sum).trace / 2 := by
  have one : ∀ S, (((F.map fun H => self (done σ S H)).sum : ℤ) : ℂ) = (raw F * ((Ms σ S)ᴴ * Ms σ S)).trace / 2 := fun S => by
    induction F with
    | nil => simp [raw]
    | cons H F ih =>
      rw [List.map_cons, List.sum_cons, Int.cast_add, ih, self_c, raw_cons, Matrix.add_mul, trace_add, done_is, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        vecMulVec_mul, trace_vecMulVec, dotProduct_comm (zs H), ← dotProduct_mulVec]; ring
  induction E with
  | nil => simp
  | cons S E ih => rw [List.map_cons, List.sum_cons, Int.cast_add, ih, one, List.map_cons, List.sum_cons, Matrix.mul_add, trace_add]; ring

/-- **every share is `tr (ρ A)`.** The movers need not join anything for this -/
theorem share_is (N : ℕ) (E : List (List (List (Step n m)))) (F : List (List (Bits n))) : ((share σ N E F : ℝ) : ℂ) = (ρ F * A σ N E).trace := by
  rw [share, ofReal_div, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_intCast, paid_is, scored_is, show ρ F = (raw F).trace⁻¹ • raw F from rfl, A, smul_mul_smul_comm, trace_smul, smul_eq_mul]; ring

theorem raw_pos (F : List (List (Bits n))) : (raw F).PosSemidef := by
  induction F with
  | nil => exact PosSemidef.zero
  | cons H F ih => exact (posSemidef_vecMulVec_self_star (zs H)).add ih

theorem live_iff (F : List (List (Bits n))) : Live F ↔ (raw F).trace ≠ 0 := by
  constructor
  · rintro ⟨H, hH, h0⟩ h
    have r0 := (raw_pos F).trace_eq_zero_iff.mp h
    clear h
    induction F with
    | nil => simp at hH
    | cons G F ih =>
      have t := congrArg trace r0
      rw [raw_cons, trace_add, trace_zero] at t
      have p1 := (posSemidef_vecMulVec_self_star (zs G)).trace_nonneg
      have p2 := (raw_pos F).trace_nonneg
      obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg p1 p2).mp t
      rcases List.mem_cons.mp hH with rfl | hH
      · apply h0; rw [← size_zero, dotProduct_comm, ← trace_vecMulVec, e1, zero_re]
      · exact ih hH ((raw_pos F).trace_eq_zero_iff.mp e2)
  · intro h; by_contra hn
    refine h ?_
    have : ∀ F : List (List (Bits n)), (∀ H ∈ F, zs H = 0) → raw F = 0 := fun F => by
      induction F with
      | nil => intro _; rfl
      | cons H F ih => intro h; rw [raw_cons, h H (by simp), ih fun G hG => h G (by simp [hG])]; simp
    rw [this F fun H hH => by by_contra h0; exact hn ⟨H, hH, h0⟩, trace_zero]

/-- **every state is a density matrix** -/
theorem ρ_is {F : List (List (Bits n))} (h : Live F) : (ρ F).PosSemidef ∧ (ρ F).trace = 1 := by
  have e : ρ F = (raw F).trace⁻¹ • raw F := rfl
  refine ⟨?_, ?_⟩
  · rw [e]; exact (raw_pos F).smul (inv_nonneg.mpr (raw_pos F).trace_nonneg)
  · rw [e, trace_smul, smul_eq_mul, inv_mul_cancel₀ ((live_iff F).mp h)]

theorem sum_pos (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) : (E.map fun S => Ms σ S * X * (Ms σ S)ᴴ).sum.PosSemidef := by
  induction E with
  | nil => exact PosSemidef.zero
  | cons S E ih => exact (hX.mul_mul_conjTranspose_same (Ms σ S)).add ih

/-- what an event asks is never less than nought -/
theorem A_pos (N : ℕ) (E : List (List (List (Step n m)))) : (A σ N E).PosSemidef := by
  refine PosSemidef.smul ?_ (nat_inv_pos N)
  induction E with
  | nil => exact PosSemidef.zero
  | cons S E ih => exact (posSemidef_conjTranspose_mul_self (Ms σ S)).add ih

/-! ### What comes after -/

/-- what an event does to a matrix -/
noncomputable def act (N : ℕ) (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (N : ℂ)⁻¹ • (E.map fun S => Ms σ S * X * (Ms σ S)ᴴ).sum

/-- **what is left after an event:** the heaps that its runs make of the heaps there were -/
def after (E : List (List (List (Step n m)))) (F : List (List (Bits n))) : List (List (Bits n)) := E.flatMap fun S => F.map (done σ S)

theorem raw_after (E : List (List (List (Step n m)))) (F : List (List (Bits n))) : raw (after σ E F) = (E.map fun S => Ms σ S * raw F * (Ms σ S)ᴴ).sum := by
  have one : ∀ S, raw (F.map (done σ S)) = Ms σ S * raw F * (Ms σ S)ᴴ := fun S => by
    induction F with
    | nil => simp [raw]
    | cons H F ih => rw [List.map_cons, raw_cons, raw_cons, ih, done_is, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  induction E with
  | nil => simp [after, raw]
  | cons S E ih =>
    have : raw (after σ (S :: E) F) = raw (F.map (done σ S)) + raw (after σ E F) := by simp [after, raw]
    rw [this, ih, one]; rfl

/-- **what is left is the state changed as quantum theory has it,** as often as its share -/
theorem after_is (N : ℕ) (E : List (List (List (Step n m)))) (F : List (List (Bits n))) : act σ N E (ρ F) = ((share σ N E F : ℝ) : ℂ) • ρ (after σ E F) := by
  have pos : (raw (after σ E F)).PosSemidef := by rw [raw_after]; exact sum_pos σ E _ (raw_pos F)
  have a : act σ N E (ρ F) = ((N : ℂ)⁻¹ * (raw F).trace⁻¹) • raw (after σ E F) := by
    rw [act, raw_after, show ρ F = (raw F).trace⁻¹ • raw F from rfl, ← smul_smul]; congr 1
    induction E with
    | nil => simp
    | cons S E ih =>
      have p := sum_pos σ E _ (raw_pos F)
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, smul_add, ← ih (by rw [raw_after]; exact p), Matrix.mul_smul, Matrix.smul_mul]
  have t : ((share σ N E F : ℝ) : ℂ) = (N : ℂ)⁻¹ * (raw F).trace⁻¹ * (raw (after σ E F)).trace := by
    rw [share_is, A, Matrix.mul_smul, trace_smul, show ρ F = (raw F).trace⁻¹ • raw F from rfl, Matrix.smul_mul, trace_smul, raw_after, smul_eq_mul, smul_eq_mul, ← mul_assoc]; congr 1
    clear a pos
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Matrix.mul_add, trace_add, trace_add, ih]; congr 1; rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  rw [a, t, show ρ (after σ E F) = (raw (after σ E F)).trace⁻¹ • raw (after σ E F) from rfl, smul_smul]
  by_cases h : (raw (after σ E F)).trace = 0
  · rw [(pos.trace_eq_zero_iff).mp h]; simp
  · rw [mul_assoc ((N : ℂ)⁻¹ * _), mul_inv_cancel₀ h, mul_one]

/-! ## 4. What the movers must do: join the places -/

theorem M_append (u v : List (Step n m)) : M σ (u ++ v) = M σ v * M σ u := by simp [M]
theorem Ms_append (S S' : List (List (Step n m))) : Ms σ (S ++ S') = Ms σ S + Ms σ S' := by simp [Ms]

variable {σ} in
/-- movers that join the places bring any place's pair to any other -/
theorem reach (h : Joined σ) (a b : Fin n) : ∃ (u : List (Step n m)) (τ : Equiv.Perm (Fin n)), τ a = b ∧ M σ u = of fun c d => if d = τ c then 1 else 0 := by
  refine Relation.ReflTransGen.head_induction_on (h a b) ⟨[], 1, rfl, ?_⟩ ?_
  · ext c d; simp [M, one_apply, eq_comm]
  · rintro a c ⟨j, hj⟩ - ⟨u, τ, hτ, hu⟩
    refine ⟨u ++ [.inr j], (σ j).trans τ, by simp [hj, hτ], ?_⟩
    rw [M_append, hu]; ext c d
    rw [mul_apply, Finset.sum_eq_single (σ j c) (fun b _ hb => by simp [M, M1, hb]) (by simp)]
    simp only [M, M1, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, of_apply, if_true, one_mul]; rfl

/-- turns alone give any quarter turns at each place -/
theorem turned (κ : Fin n → ℕ) : ∃ v : List (Step n m), M σ v = diagonal fun r => I ^ κ r := by
  have rep : ∀ (r : Fin n) (k : ℕ), M σ (List.replicate k (.inl r)) = diagonal fun a => if a = r then I ^ k else 1 := fun r k => by
    induction k with
    | zero => simp [M]
    | succ k ih =>
      rw [List.replicate_succ, show M σ (Sum.inl r :: List.replicate k (.inl r)) = M σ (List.replicate k (.inl r)) * M1 σ (.inl r) by simp [M], ih, M1, diagonal_mul_diagonal]
      congr 1; funext a; by_cases e : a = r <;> simp [e, pow_succ]
  have go : ∀ s : Finset (Fin n), ∃ v : List (Step n m), M σ v = diagonal fun r => if r ∈ s then I ^ κ r else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [M]⟩
    | insert a s ha ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v ++ List.replicate (κ a) (.inl a), ?_⟩
      rw [M_append, hv, rep, diagonal_mul_diagonal]; congr 1; funext r
      by_cases e : r = a
      · subst e; simp [ha]
      · simp [e]
  obtain ⟨v, hv⟩ := go Finset.univ
  exact ⟨v, by simpa using hv⟩

variable {σ} in
/-- **twice any matrix of whole Gaussian numbers is what some runs merged do,** where the movers join the places -/
theorem twice (h : Joined σ) (G : Matrix (Fin n) (Fin n) GaussianInt) : ∃ S : List (List (Step n m)), Ms σ S = (2 : ℂ) • G.map GaussianInt.toComplex := by
  let A : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {B | ∃ S : List (List (Step n m)), Ms σ S = (2 : ℂ) • B}
      zero_mem' := ⟨[], by simp [Ms]⟩
      add_mem' := by rintro _ _ ⟨S, h⟩ ⟨S', h'⟩; exact ⟨S ++ S', by rw [Ms_append, h, h', smul_add]⟩ }
  have units : ∀ (a b : Fin n) (k : ℕ), single a b (I ^ k : ℂ) ∈ A := fun a b k => by
    obtain ⟨u, τ, hτ, hu⟩ := reach h a b
    obtain ⟨v, hv⟩ := turned σ fun r => if r = a then k else 0
    obtain ⟨w, hw⟩ := turned σ fun r => if r = a then k else 2
    refine ⟨[u ++ v, u ++ w], ?_⟩
    rw [Ms, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, M_append, M_append, ← Matrix.add_mul, hu, hv, hw, diagonal_add]
    ext r c
    rw [diagonal_mul, Matrix.smul_apply, single_apply]
    by_cases hr : r = a
    · subst hr
      by_cases hc : b = c
      · subst hc; simp [hτ]; ring
      · simp [hτ, hc, Ne.symm hc]
    · simp [hr, Ne.symm hr]
  have all : G.map GaussianInt.toComplex ∈ A := by
    rw [matrix_eq_sum_single (G.map GaussianInt.toComplex)]
    refine A.sum_mem fun r _ => A.sum_mem fun s _ => ?_
    obtain ⟨a, b, c, d, h⟩ := sum_of_units (G r s)
    rw [map_apply, h, single_add, single_add, single_add]
    simp only [← smul_single]
    exact A.add_mem (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _)) (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _))
  exact all

theorem zs_append (P Q : List (Bits n)) : zs (P ++ Q) = zs P + zs Q := by simp [zs]

/-- **twice any whole Gaussian numbers are the number of some heap** -/
theorem every_number (w : Fin n → GaussianInt) : ∃ P : List (Bits n), zs P = fun r => 2 * (w r : ℂ) := by
  let A : AddSubmonoid (Fin n → ℂ) :=
    { carrier := {v | ∃ P : List (Bits n), zs P = (2 : ℂ) • v}
      zero_mem' := ⟨[], by simp [zs]⟩
      add_mem' := by rintro _ _ ⟨S, h⟩ ⟨S', h'⟩; exact ⟨S ++ S', by rw [zs_append, h, h', smul_add]⟩ }
  have ons : ∀ (p : Bool × Bool) (k : ℕ), val (turn^[k] p) = I ^ k * val p := fun p k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', val_turn, ih, pow_succ]; ring
  have units : ∀ (r : Fin n) (k : ℕ), Pi.single r (I ^ k : ℂ) ∈ A := fun r k => by
    refine ⟨[fun a => if a = r then turn^[k] (true, true) else (true, true), fun a => if a = r then turn^[k] (true, false) else (false, false)], ?_⟩
    funext a
    have e : ∀ x y : Bits n, zs [x, y] a = val (x a) + val (y a) := fun x y => by simp [zs, z, val]
    rw [e]
    by_cases h : a = r
    · subst h; simp only [if_true, ons]; simp [val]; ring
    · simp [val, h]; ring
  have all : (fun r => (w r : ℂ)) ∈ A := by
    rw [← Finset.univ_sum_single (fun r => (w r : ℂ))]
    refine A.sum_mem fun r _ => ?_
    obtain ⟨a, b, c, d, h⟩ := sum_of_units (w r)
    rw [h, Pi.single_add, Pi.single_add, Pi.single_add]
    simp only [Pi.single_smul]
    exact A.add_mem (A.add_mem (A.nsmul_mem (units _ _) _) (A.nsmul_mem (units _ _) _)) (A.add_mem (A.nsmul_mem (units _ _) _) (A.nsmul_mem (units _ _) _))
  obtain ⟨P, h⟩ := all
  exact ⟨P, by rw [h]; rfl⟩

/-! ## 5. Everything in quantum theory is approached -/

/-- what an event does to matrices, and what it asks of them, before the unit -/
def sweep (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => Ms σ S * X * (Ms σ S)ᴴ).sum
def weigh (E : List (List (List (Step n m)))) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => (Ms σ S)ᴴ * Ms σ S).sum
theorem act_eq (N : ℕ) (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) : act σ N E X = (N : ℂ)⁻¹ • sweep σ E X := rfl
theorem A_eq (N : ℕ) (E : List (List (List (Step n m)))) : A σ N E = (N : ℂ)⁻¹ • weigh σ E := rfl

theorem trace_sweep (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) : (sweep σ E X).trace = (X * weigh σ E).trace := by
  induction E with
  | nil => simp [sweep, weigh]
  | cons S E ih =>
    simp only [sweep, weigh, List.map_cons, List.sum_cons, trace_add, Matrix.mul_add] at ih ⊢
    rw [ih, trace_mul_comm (Ms σ S * X), ← Matrix.mul_assoc, trace_mul_comm _ X]

theorem act_pos (N : ℕ) (E : List (List (List (Step n m)))) (X : Matrix (Fin n) (Fin n) ℂ) (h : X.PosSemidef) : (act σ N E X).PosSemidef := (sum_pos σ E X h).smul (nat_inv_pos N)

variable {σ} in
/-- **every way of asking and changing is approached.** The branches of outcome `x` are `K x i`; what is asked of all of them together is the whole -/
theorem approached (hσ : Joined σ) (k r : ℕ) (K : Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ x, ∑ i, (K x i)ᴴ * K x i = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (E : Fin (k + 1) → List (List (List (Step n m)))), 1 ≤ N ∧ (∀ F, Live F → ∑ x, share σ N (E x) F = 1) ∧
      (∀ x a b, ‖A σ N (E x) a b - (∑ i, (K x i)ᴴ * K x i) a b‖ < δ) ∧
      ∀ F, Live F → ∀ x a b, ‖act σ N (E x) (ρ F) a b - (∑ i, K x i * ρ F * (K x i)ᴴ) a b‖ < δ := by
  let rem : (Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ := fun K => 1 - ∑ x, ∑ i, (K x i)ᴴ * K x i
  let err : (Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun K' => (∑ x, off (K' x) (K x)) + ∑ c, ∑ d, ‖rem K' d c‖
  have co_cont : ∀ x a b c d, Continuous fun K' : Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) ℂ => co (K' x) a b c d := fun x a b c d => by simp only [co]; fun_prop
  have rem_cont : ∀ a b, Continuous fun K' => rem K' a b := fun a b => by
    simp only [rem, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]; fun_prop
  have err_cont : Continuous err := by
    refine Continuous.add ?_ ?_
    · exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ((co_cont x a b c d).sub continuous_const).norm
    · exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => (rem_cont d c).norm
  have err0 : err K = 0 := by simp [err, rem, hK, off]
  -- draw every branch in a little, so that something is left over
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ err (fun x i => (s : ℂ) • K x i) < δ := by
    have c1 : Continuous fun s : ℝ => err (fun x i => (s : ℂ) • K x i) := err_cont.comp (by fun_prop)
    have h1 : err (fun x i => ((1 : ℝ) : ℂ) • K x i) < δ := by simpa [err0] using hδ
    have ev : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), err (fun x i => (s : ℂ) • K x i) < δ := (c1.continuousAt.eventually_lt continuousAt_const h1).filter_mono inf_le_left
    obtain ⟨s, h, h2⟩ := (ev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    exact ⟨s, h2.1, h2.2, h⟩
  have rem_s : rem (fun x i => (s : ℂ) • K x i) = ((1 - s ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [rem, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, hK, star_def, conj_ofReal]
    push_cast; rw [sub_smul, one_smul, sq]
  -- cut to whole numbers
  let G : ℕ → Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) GaussianInt := fun D x i => of fun a b => cut D (s * K x i a b)
  let G' : ℕ → Fin (k + 1) → Fin r → Matrix (Fin n) (Fin n) ℂ := fun D x i => of fun a b => (cut D (s * K x i a b) : ℂ) / D
  have lim : Tendsto G' atTop (𝓝 fun x i => (s : ℂ) • K x i) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact cut_near _
  let R : ℕ → Matrix (Fin n) (Fin n) GaussianInt := fun D => ((D ^ 2 : ℕ) : GaussianInt) • 1 - ∑ x, ∑ i, (G D x i)ᴴ * G D x i
  have R_is : ∀ D : ℕ, D ≠ 0 → (R D).map GaussianInt.toComplex = ((D : ℂ) ^ 2) • rem (G' D) := fun D hD => by
    have hD : (D : ℂ) ≠ 0 := by exact_mod_cast hD
    ext a b
    simp only [R, rem, map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, map_sub, map_sum, map_mul, smul_eq_mul, mul_sub, Finset.mul_sum, G, G', of_apply]
    congr 1
    · by_cases h : a = b <;> simp [one_apply, h]
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      rw [star_div₀, GaussianInt.toComplex_star]; simp; field_simp
  have R_star : ∀ D a b, star (R D a b) = R D b a := fun D a b => by
    have : (R D)ᴴ = R D := by
      simp only [R, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]; simp
    exact congrFun (congrFun this b) a
  have big : ∀ᶠ D in atTop, ∀ a, ((∑ b, if a = b then 0 else far (R D a b) : ℕ) : ℤ) ≤ (R D a a).re := by
    refine eventually_all.mpr fun a => ?_
    have l : ∀ c d, Tendsto (fun D => rem (G' D) c d) atTop (𝓝 (rem (fun x i => (s : ℂ) • K x i) c d)) := fun c d => ((rem_cont c d).tendsto _).comp lim
    have side : Tendsto (fun D => ∑ b, if a = b then (0 : ℝ) else |(rem (G' D) a b).re| + |(rem (G' D) a b).im|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ b : Fin n, 0 by simp]
      refine tendsto_finsetSum _ fun b _ => ?_
      by_cases h : a = b
      · simp [h]
      · simp only [if_neg h]
        have := l a b
        rw [rem_s, Matrix.smul_apply, one_apply_ne h, smul_zero] at this
        have r1 := ((continuous_re.tendsto _).comp this).abs; have r2 := ((continuous_im.tendsto _).comp this).abs
        simpa using r1.add r2
    have mid : Tendsto (fun D => (rem (G' D) a a).re) atTop (𝓝 (1 - s ^ 2)) := by
      have := (continuous_re.tendsto _).comp (l a a)
      rw [rem_s, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this; simpa only [Function.comp_def, ofReal_re] using this
    have pos : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
    filter_upwards [side.eventually_lt mid pos, eventually_ne_atTop 0] with D h hD
    have e : ∀ b, (R D a b : ℂ) = (D : ℂ) ^ 2 * rem (G' D) a b := fun b => congrFun (congrFun (R_is D hD) a) b
    have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    have re' : ∀ b, ((R D a b).re : ℝ) = (D : ℝ) ^ 2 * (rem (G' D) a b).re := fun b => by
      have := congrArg Complex.re (e b); rw [show (D : ℂ) ^ 2 = ((D ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul] at this; simpa using this
    have im' : ∀ b, ((R D a b).im : ℝ) = (D : ℝ) ^ 2 * (rem (G' D) a b).im := fun b => by
      have := congrArg Complex.im (e b); rw [show (D : ℂ) ^ 2 = ((D ^ 2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul] at this; simpa using this
    have : ((∑ b, if a = b then 0 else far (R D a b) : ℕ) : ℝ) ≤ ((R D a a).re : ℝ) := by
      rw [re']
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.le hD2.le)
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      split
      · simp
      · simp only [far]; push_cast
        rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, re', im', abs_mul, abs_mul, abs_of_pos hD2]; ring
    exact_mod_cast this
  obtain ⟨D, hb, he, hD⟩ := (big.and ((((err_cont.tendsto _).comp lim).eventually_lt tendsto_const_nhds hs).and (eventually_ne_atTop 0))).exists
  obtain ⟨Ls, hLs⟩ := left_over (R D) (R_star D) hb
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  -- the runs that do it
  choose run' hrun using fun G : Matrix (Fin n) (Fin n) GaussianInt => twice hσ G
  let E : Fin (k + 1) → List (List (List (Step n m))) := fun x => (List.ofFn fun i => run' (G D x i)) ++ (List.ofFn fun i => run' (G D x i)) ++ if x = 0 then Ls.map run' else []
  have G_is : ∀ x i, (G D x i).map GaussianInt.toComplex = (D : ℂ) • G' D x i := fun x i => by ext a b; simp [G, G', mul_div_cancel₀ _ hD']
  have run_is : ∀ x i, Ms σ (run' (G D x i)) = (2 * D : ℂ) • G' D x i := fun x i => by rw [hrun, G_is, smul_smul]
  have add_w : ∀ A B : List (List (List (Step n m))), weigh σ (A ++ B) = weigh σ A + weigh σ B := fun A B => by simp [weigh]
  have add_s : ∀ (A B : List (List (List (Step n m)))) X, sweep σ (A ++ B) X = sweep σ A X + sweep σ B X := fun A B X => by simp [sweep]
  have two : ((2 * D : ℂ)) * star (2 * D : ℂ) = 4 * D ^ 2 := by simp; ring
  have w1 : ∀ x, weigh σ (List.ofFn fun i => run' (G D x i)) = (4 * D ^ 2 : ℂ) • ∑ i, (G' D x i)ᴴ * G' D x i := fun x => by
    rw [weigh, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp, run_is, conjTranspose_smul, smul_mul_smul_comm, mul_comm (star _), two]
  have s1 : ∀ x X, sweep σ (List.ofFn fun i => run' (G D x i)) X = (4 * D ^ 2 : ℂ) • ∑ i, G' D x i * X * (G' D x i)ᴴ := fun x X => by
    rw [sweep, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp, run_is, conjTranspose_smul, Matrix.smul_mul, smul_mul_smul_comm, two]
  have w2 : weigh σ (Ls.map run') = (8 * D ^ 2 : ℂ) • rem (G' D) := by
    have h : ∀ l : List (Matrix (Fin n) (Fin n) GaussianInt), weigh σ (l.map run') = (4 : ℂ) • ((l.map fun L => Lᴴ * L).sum).map GaussianInt.toComplex := fun l => by
      induction l with
      | nil => ext a b; simp [weigh]
      | cons L l ih =>
        rw [List.map_cons, show weigh σ (run' L :: l.map run') = (Ms σ (run' L))ᴴ * Ms σ (run' L) + weigh σ (l.map run') from rfl, ih, hrun, List.map_cons, List.sum_cons, Matrix.map_add _ (by simp), smul_add,
          Matrix.map_mul, conjTranspose_smul, smul_mul_smul_comm]
        congr 1
        rw [show star (2 : ℂ) * 2 = 4 by simp; norm_num]; congr 2
        ext a b; simp [conjTranspose_apply, GaussianInt.toComplex_star]
    rw [h, hLs, show (2 • R D).map GaussianInt.toComplex = (2 : ℂ) • (R D).map GaussianInt.toComplex by rw [two_nsmul, two_smul, Matrix.map_add _ (by simp)], R_is D hD, smul_smul, smul_smul]; congr 1; ring
  have N_is : (((8 * D ^ 2 : ℕ) : ℂ))⁻¹ * (8 * D ^ 2) = 1 := by push_cast; exact inv_mul_cancel₀ (by simp [hD'])
  have asks_is : ∀ x, A σ (8 * D ^ 2) (E x) = (∑ i, (G' D x i)ᴴ * G' D x i) + if x = 0 then rem (G' D) else 0 := fun x => by
    rw [A_eq, add_w, add_w, w1, ← add_smul, smul_add, smul_smul, show ((4 : ℂ) * D ^ 2 + 4 * D ^ 2) = 8 * D ^ 2 by ring, N_is, one_smul]
    congr 1
    split
    · rw [w2, smul_smul, N_is, one_smul]
    · simp [weigh]
  have one_of : ∀ x, off (G' D x) (K x) ≤ ∑ x, off (G' D x) (K x) := fun x =>
    Finset.single_le_sum (f := fun x => off (G' D x) (K x)) (fun x _ => by unfold off; positivity) (Finset.mem_univ x)
  refine ⟨8 * D ^ 2, E, by have := Nat.pos_of_ne_zero (pow_ne_zero 2 hD); omega, fun F hF => ?_, fun x c d => ?_, fun F hF x a b => ?_⟩
  · have : ((∑ x, share σ (8 * D ^ 2) (E x) F : ℝ) : ℂ) = 1 := by
      push_cast
      rw [Finset.sum_congr rfl fun x _ => share_is σ (8 * D ^ 2) (E x) F, ← trace_sum, ← Finset.mul_sum, Finset.sum_congr rfl fun x _ => asks_is x, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 1)), if_pos (Finset.mem_univ _), show ∑ x, ∑ i, (G' D x i)ᴴ * G' D x i + rem (G' D) = 1 by simp only [rem]; abel, Matrix.mul_one, (ρ_is hF).2]
    exact_mod_cast this
  · have left : ‖(if x = 0 then rem (G' D) else 0 : Matrix (Fin n) (Fin n) ℂ) c d‖ ≤ ∑ c, ∑ d, ‖rem (G' D) d c‖ := by
      split
      · exact (Finset.single_le_sum (f := fun e => ‖rem (G' D) e d‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun d => ∑ e, ‖rem (G' D) e d‖) (fun _ _ => by positivity) (Finset.mem_univ d))
      · rw [Matrix.zero_apply, norm_zero]; positivity
    rw [asks_is, Matrix.add_apply, add_sub_right_comm]
    exact ((norm_add_le _ _).trans (add_le_add ((off_asks _ _ c d).trans (one_of x)) left)).trans_lt he
  · obtain ⟨X, hX⟩ : ∃ X, X = ρ F := ⟨_, rfl⟩
    have Xp : X.PosSemidef ∧ X.trace = 1 := hX ▸ ρ_is hF
    rw [← hX]
    have ent : ∀ c d, ‖X c d‖ ≤ 1 := fun c d => by simpa [Xp.2] using entry_le X Xp.1 c d
    let W : Matrix (Fin n) (Fin n) ℂ := if x = 0 then act σ (8 * D ^ 2) (Ls.map run') X else 0
    have act_is : act σ (8 * D ^ 2) (E x) X = (∑ i, G' D x i * X * (G' D x i)ᴴ) + W := by
      rw [act_eq, add_s, add_s, s1, ← add_smul, smul_add, smul_smul, show ((4 : ℂ) * D ^ 2 + 4 * D ^ 2) = 8 * D ^ 2 by ring, N_is, one_smul]
      congr 1
      simp only [W]; split
      · rfl
      · simp [sweep]
    have W_le : ‖W a b‖ ≤ ∑ c, ∑ d, ‖rem (G' D) d c‖ := by
      by_cases hx : x = 0
      · simp only [W, if_pos hx]
        refine (entry_le _ (act_pos σ _ _ X Xp.1) a b).trans ?_
        rw [act_eq, trace_smul, trace_sweep, w2, Matrix.mul_smul, trace_smul, smul_smul, smul_eq_mul, N_is, one_mul]
        refine (re_le_norm _).trans ?_
        rw [trace]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [diag_apply, mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ent c d)
      · simp only [W, if_neg hx, Matrix.zero_apply, norm_zero]; positivity
    rw [act_is, Matrix.add_apply, add_sub_right_comm]
    exact ((norm_add_le _ _).trans (add_le_add ((off_act _ _ X ent a b).trans (one_of x)) W_le)).trans_lt he

/-- every density matrix is approached by states -/
theorem every_state (D' : Matrix (Fin n) (Fin n) ℂ) (hρ : D'.PosSemidef) (ht : D'.trace = 1) (δ : ℝ) (hδ : 0 < δ) : ∃ F : List (List (Bits n)), Live F ∧ ∀ a b, ‖ρ F a b - D' a b‖ < δ := by
  obtain ⟨B, hB⟩ := root D' hρ
  choose P hP using fun (D : ℕ) (i : Fin n) => every_number fun r => cut D (star (B i r))
  let F : ℕ → List (List (Bits n)) := fun D => List.ofFn (P D)
  let Q : ℕ → Matrix (Fin n) (Fin n) ℂ := fun D => of fun a b => ∑ i, ((cut D (star (B i a)) : ℂ) / D) * star ((cut D (star (B i b)) : ℂ) / D)
  have limQ : Tendsto Q atTop (𝓝 D') := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    rw [← hB, mul_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    have := (cut_near (star (B i a))).mul (((continuous_star.tendsto _).comp (cut_near (star (B i b)))))
    rw [star_star] at this; rw [conjTranspose_apply]; exact this
  have raw_is : ∀ D : ℕ, D ≠ 0 → raw (F D) = (4 * D ^ 2 : ℂ) • Q D := fun D hD => by
    have hD : (D : ℂ) ≠ 0 := by exact_mod_cast hD
    ext a b
    rw [raw, List.map_ofFn, List.sum_ofFn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Q, of_apply, Finset.mul_sum, Function.comp, vecMulVec_apply, Pi.star_apply, hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_div₀, star_mul']; simp; field_simp; ring
  have tr : Tendsto (fun D => (Q D).trace) atTop (𝓝 1) := by rw [← ht]; exact ((continuous_id.matrix_trace).tendsto D').comp limQ
  have dens : ∀ D : ℕ, D ≠ 0 → ρ (F D) = (Q D).trace⁻¹ • Q D := fun D hD => by
    have hD' : (4 * D ^ 2 : ℂ) ≠ 0 := by simp [hD]
    rw [show ρ (F D) = (raw (F D)).trace⁻¹ • raw (F D) from rfl, raw_is D hD, trace_smul, smul_smul, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hD', one_mul]
  have limD : Tendsto (fun D => (Q D).trace⁻¹ • Q D) atTop (𝓝 D') := by simpa using (tr.inv₀ one_ne_zero).smul limQ
  have near : ∀ᶠ D in atTop, ∀ a b, ‖((Q D).trace⁻¹ • Q D) a b - D' a b‖ < δ := eventually_all.mpr fun a => eventually_all.mpr fun b => by
    have := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp limD a) b)
    have := (this.sub_const (D' a b)).norm
    rw [sub_self, norm_zero] at this; exact this.eventually_lt tendsto_const_nhds hδ
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := ((near.and (tr.eventually_ne one_ne_zero)).and (eventually_ne_atTop 0)).exists
  refine ⟨F D, ?_, fun a b => by rw [dens D h3]; exact h1 a b⟩
  rw [live_iff, raw_is D h3, trace_smul]; exact smul_ne_zero (by simp [h3]) h2

/-- **The simple model.** `n` pairs of bits, a turn, and movers that join the places -/
structure Quantum : Prop where
  /-- the turn is `i` -/
  turned : ∀ p : Bool × Bool, z (fun _ : Fin 1 => turn p) 0 = I * z (fun _ : Fin 1 => p) 0
  /-- a score is half the real part of an inner product -/
  scores : ∀ e x : Bits n, (score e x : ℝ) = (star (z e) ⬝ᵥ z x).re / 2
  /-- a run is a unitary matrix, and runs merged add up, so they can cancel -/
  runs : ∀ (u : List (Step n m)) (x : Bits n), z (steps σ u x) = M σ u *ᵥ z x ∧ (M σ u)ᴴ * M σ u = 1
  merged : ∀ (S : List (List (Step n m))) (H : List (Bits n)), zs (done σ S H) = Ms σ S *ᵥ zs H
  /-- every state is a density matrix, and every density matrix is approached by states -/
  states : (∀ F, Live F → (ρ F : Matrix (Fin n) (Fin n) ℂ).PosSemidef ∧ (ρ F : Matrix (Fin n) (Fin n) ℂ).trace = 1) ∧
    ∀ D : Matrix (Fin n) (Fin n) ℂ, D.PosSemidef → D.trace = 1 → ∀ δ : ℝ, 0 < δ → ∃ F, Live F ∧ ∀ a b, ‖ρ F a b - D a b‖ < δ
  /-- **every share is `tr (ρ A)`,** where `A` is what the event asks, and is never less than nought -/
  shares : ∀ N E F, ((share σ N E F : ℝ) : ℂ) = (ρ F * A σ N E).trace ∧ (A σ N E).PosSemidef
  /-- what is left after an event is the state changed as quantum theory has it, as often as its share -/
  left : ∀ N E F, act σ N E (ρ F) = ((share σ N E F : ℝ) : ℂ) • ρ (after σ E F)
  /-- every measurement is approached, on all states at once, by one whose shares add up to one -/
  measurements : ∀ (k : ℕ) (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ), (∀ x, (B x).PosSemidef) → ∑ x, B x = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (E : Fin (k + 1) → List (List (List (Step n m)))), 1 ≤ N ∧ (∀ F, Live F → ∑ x, share σ N (E x) F = 1) ∧ ∀ F, Live F → ∀ x, |share σ N (E x) F - (ρ F * B x).trace.re| < δ
  /-- and every channel, by an event whose share is the whole -/
  channels : ∀ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (E : List (List (List (Step n m)))), 1 ≤ N ∧ (∀ F, Live F → share σ N E F = 1) ∧ ∀ F, Live F → ∀ a b, ‖ρ (after σ E F) a b - (∑ i, K i * ρ F * (K i)ᴴ) a b‖ < δ

/-- **Movers that join the places give the form of quantum theory.** Proved from the pairs of bits, the turn and the movers. No modulator, and no drawing -/
theorem the_simple_model (h : Joined σ) : Quantum σ := by
  refine ⟨turn_is, score_is, fun u x => ⟨run_is σ u x, run_unitary σ u⟩, done_is σ, ⟨fun F h => ρ_is h, every_state⟩, fun N E F => ⟨share_is σ N E F, A_pos σ N E⟩, after_is σ, fun k B hB h1 δ hδ => ?_, fun r K hK δ hδ => ?_⟩
  · choose C hC using fun x => root (B x) (hB x)
    obtain ⟨N, E, h2, h3, -, h4⟩ := approached h k 1 (fun x _ => C x) (by simpa [hC] using h1) (δ / (n + 1)) (by positivity)
    refine ⟨N, E, h2, h3, fun F hF x => ?_⟩
    have e : share σ N (E x) F - (ρ F * B x).trace.re = (∑ a, (act σ N (E x) (ρ F) a a - (∑ i : Fin 1, C x * ρ F * (C x)ᴴ) a a)).re := by
      rw [Finset.sum_sub_distrib, sub_re]
      congr 1
      · have t : ((share σ N (E x) F : ℝ) : ℂ) = (act σ N (E x) (ρ F)).trace := by rw [share_is, act_eq, trace_smul, trace_sweep, A_eq, Matrix.mul_smul, trace_smul]
        have := congrArg Complex.re t; simpa [trace] using this
      · rw [← hC, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]; simp [trace]
    rw [e]
    refine (abs_re_le_norm _).trans_lt ((norm_sum_le _ _).trans_lt ?_)
    have hn : (0 : ℝ) < n + 1 := by positivity
    calc ∑ a, ‖act σ N (E x) (ρ F) a a - (∑ i : Fin 1, C x * ρ F * (C x)ᴴ) a a‖ ≤ ∑ _a : Fin n, δ / (n + 1) := Finset.sum_le_sum fun a _ => (h4 F hF x a a).le
      _ = n * (δ / (n + 1)) := by simp
      _ < δ := by rw [mul_div_assoc', div_lt_iff₀ hn]; nlinarith
  · obtain ⟨N, E, h2, h3, -, h4⟩ := approached h 0 r (fun _ => K) (by simpa using hK) δ hδ
    have s1 : ∀ F, Live F → share σ N (E 0) F = 1 := fun F hF => by simpa using h3 F hF
    refine ⟨N, E 0, h2, s1, fun F hF a b => ?_⟩
    have e := after_is σ N (E 0) F
    rw [s1 F hF, ofReal_one, one_smul] at e
    rw [← e]; exact h4 F hF 0 a b

end Simple
#print axioms Simple.the_simple_model
