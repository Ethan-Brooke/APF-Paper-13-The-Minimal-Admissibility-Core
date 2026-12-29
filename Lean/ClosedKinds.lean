/-
Paper 13, Theorem 4. How many kinds of states a set of symmetries can distinguish.

The states of a system form a real Hilbert space `H` (a complex one is a real one, with the real part
of the inner product, and multiplication by `i` is then one of the symmetries). A kind is a closed
subspace, different from zero, that every symmetry maps into itself. Kinds are exclusive if they are
independent: no state of one of them, other than zero, is a sum of states of the others. If the states
are an orthogonal sum of `n` irreducible kinds, there are never more than `n` exclusive kinds.

The word closed is needed. A single irreducible representation of infinite dimension has unlimitedly
many invariant subspaces that are not closed.

The proof uses no spectral theorem. A square root is obtained by an iteration. Kinds that are orthogonal
to one another are then counted by the lengths of projections (`closed_kinds_le_parts`). Kinds that are
only independent are replaced one after the other by orthogonal ones (`independent_kinds_le_parts`).
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace

namespace Paper13

/-! ## A square root by iteration -/

section Root
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- the iteration for numbers -/
noncomputable def height : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + height k ^ 2) / 2

/-- the same iteration in an algebra -/
noncomputable def climb (X : A) : ℕ → A
  | 0 => 0
  | k + 1 => (1 / 2 : ℝ) • (X + climb X k * climb X k)

theorem height_bounds (k : ℕ) : 0 ≤ height k ∧ height k ≤ 1 := by
  induction k with
  | zero => simp [height]
  | succ k ih => rw [height]; constructor <;> nlinarith [ih.1, ih.2]

theorem height_mono : Monotone height := monotone_nat_of_le_succ fun k => by
  rw [height]; nlinarith [sq_nonneg (height k - 1)]

theorem climb_le {X : A} (h : ‖X‖ ≤ 1) (k : ℕ) : ‖climb X k‖ ≤ height k := by
  induction k with
  | zero => simp [climb, height]
  | succ k ih =>
    rw [climb, height, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := (norm_add_le X (climb X k * climb X k)).trans (add_le_add h (norm_mul_le _ _))
    have := mul_le_mul ih ih (norm_nonneg _) (height_bounds k).1
    nlinarith

theorem climb_step {X : A} (h : ‖X‖ ≤ 1) (k : ℕ) : ‖climb X (k + 1) - climb X k‖ ≤ height (k + 1) - height k := by
  induction k with
  | zero => simpa [climb, height] using climb_le h 1
  | succ k ih =>
    have e : climb X (k + 1 + 1) - climb X (k + 1) =
        (1 / 2 : ℝ) • ((climb X (k + 1) - climb X k) * climb X (k + 1) + climb X k * (climb X (k + 1) - climb X k)) := by
      rw [climb, show climb X (k + 1) = (1 / 2 : ℝ) • (X + climb X k * climb X k) from rfl, ← smul_sub]
      congr 1; rw [← show climb X (k + 1) = (1 / 2 : ℝ) • (X + climb X k * climb X k) from rfl]; noncomm_ring
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num), show height (k + 1 + 1) = (1 + height (k + 1) ^ 2) / 2 from rfl]
    have hh : height (k + 1) = (1 + height k ^ 2) / 2 := rfl
    have a := norm_add_le ((climb X (k + 1) - climb X k) * climb X (k + 1)) (climb X k * (climb X (k + 1) - climb X k))
    have b := (norm_mul_le (climb X (k + 1) - climb X k) (climb X (k + 1))).trans
      (mul_le_mul ih (climb_le h _) (norm_nonneg _) (sub_nonneg.2 (height_mono (Nat.le_succ k))))
    have c := (norm_mul_le (climb X k) (climb X (k + 1) - climb X k)).trans
      (mul_le_mul (climb_le h _) ih (norm_nonneg _) (height_bounds k).1)
    nlinarith

theorem climb_converges [CompleteSpace A] {X : A} (h : ‖X‖ ≤ 1) : ∃ Y, Tendsto (climb X) atTop (𝓝 Y) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (fun k => height (k + 1) - height k)
    (fun k => by rw [dist_comm, dist_eq_norm]; exact climb_step h k) ?_)
  refine summable_of_sum_range_le (c := 1) (fun k => sub_nonneg.2 (height_mono (Nat.le_succ k))) fun n => ?_
  rw [Finset.sum_range_sub]; linarith [(height_bounds n).2, (height_bounds 0).1]

/-- If `‖X‖ ≤ 1`, there is a `Y` with `‖Y‖ ≤ 1` and `(1 - Y)² = 1 - X`, and whatever commutes with `X`
commutes with `Y`. -/
theorem a_root_of [CompleteSpace A] {X : A} (h : ‖X‖ ≤ 1) :
    ∃ Y : A, ‖Y‖ ≤ 1 ∧ (1 - Y) * (1 - Y) = 1 - X ∧ ∀ g : A, g * X = X * g → g * Y = Y * g := by
  obtain ⟨Y, hY⟩ := climb_converges h
  refine ⟨Y, le_of_tendsto hY.norm (Eventually.of_forall fun k => (climb_le h k).trans (height_bounds k).2), ?_, fun g hg => ?_⟩
  · have l : Tendsto (fun k => climb X (k + 1)) atTop (𝓝 ((1 / 2 : ℝ) • (X + Y * Y))) := ((hY.mul hY).const_add X).const_smul _
    have e : Y = (1 / 2 : ℝ) • (X + Y * Y) := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hY) l
    have e2 : Y + Y = X + Y * Y := by
      nth_rw 1 2 [e]; rw [← add_smul]; norm_num
    calc (1 - Y) * (1 - Y) = 1 - (Y + Y) + Y * Y := by noncomm_ring
      _ = 1 - X := by rw [e2]; abel
  · have c : ∀ k, g * climb X k = climb X k * g := fun k => by
      induction k with
      | zero => simp [climb]
      | succ k ih => rw [climb, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hg, ← mul_assoc, ih, mul_assoc, ih, mul_assoc]
    exact tendsto_nhds_unique (hY.const_mul g) ((hY.mul_const g).congr fun k => (c k).symm)

end Root

/-! ## Kinds -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every operation of `S` has a counterpart in `S` with which it can be moved to the other side of
the inner product. For a symmetry this is its inverse. -/
def HasInverses (S : Set (H →L[ℝ] H)) : Prop := ∀ g ∈ S, ∃ g' ∈ S, ∀ x y, ⟪g x, y⟫_ℝ = ⟪x, g' y⟫_ℝ

/-- A kind: a closed subspace, different from zero, that every symmetry maps into itself. -/
structure Kind (S : Set (H →L[ℝ] H)) (U : Submodule ℝ H) : Prop where
  closed : IsClosed (U : Set H)
  kept : ∀ g ∈ S, ∀ x ∈ U, g x ∈ U
  nonzero : U ≠ ⊥

/-- An irreducible kind has no smaller kind in it. -/
def IsIrreducible (S : Set (H →L[ℝ] H)) (V : Submodule ℝ H) : Prop := Kind S V ∧ ∀ U ≤ V, Kind S U → U = V

/-- Orthogonal subspaces. A state of one is never found in a test for the other. -/
def AllOrthogonal {κ : Type*} (W : κ → Submodule ℝ H) : Prop := ∀ j k, j ≠ k → ∀ x ∈ W j, ∀ y ∈ W k, ⟪x, y⟫_ℝ = 0

variable {S : Set (H →L[ℝ] H)}

/-- An operator that maps `U` into itself, and whose counterpart does so too, commutes with the
projection on `U`. -/
theorem proj_commutes {U : Submodule ℝ H} [U.HasOrthogonalProjection] {g g' : H →L[ℝ] H}
    (adj : ∀ x y, ⟪g x, y⟫_ℝ = ⟪x, g' y⟫_ℝ) (h : ∀ x ∈ U, g x ∈ U) (h' : ∀ x ∈ U, g' x ∈ U) (x : H) :
    g (U.starProjection x) = U.starProjection (g x) := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (h _ (Submodule.starProjection_apply_mem U x)) ?_
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [← map_sub, adj]
  exact Submodule.starProjection_inner_eq_zero x _ (h' u hu)

theorem proj_symm (U : Submodule ℝ H) [U.HasOrthogonalProjection] (x y : H) :
    ⟪U.starProjection x, y⟫_ℝ = ⟪x, U.starProjection y⟫_ℝ := Submodule.inner_starProjection_left_eq_right U x y

theorem proj_sq (U : Submodule ℝ H) [U.HasOrthogonalProjection] (x : H) :
    ⟪x, U.starProjection x⟫_ℝ = ‖U.starProjection x‖ ^ 2 := by
  have : U.starProjection (U.starProjection x) = U.starProjection x :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem U x)
  rw [← real_inner_self_eq_norm_sq, proj_symm, this]

/-- **One number for each irreducible kind.** Let `B` be equal to its own counterpart, commute with all
symmetries and map the irreducible kind `V` into itself. Then `⟪x, B x⟫` is the same multiple of
`‖x‖²` for all `x` in `V`. -/
theorem one_number [CompleteSpace H] {V : Submodule ℝ H} (irr : IsIrreducible S V) {B : H →L[ℝ] H}
    (sym : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (com : ∀ g ∈ S, g * B = B * g) (into : ∀ x ∈ V, B x ∈ V) :
    ∃ c : ℝ, ∀ x ∈ V, ⟪x, B x⟫_ℝ = c * ‖x‖ ^ 2 := by
  have : CompleteSpace V := irr.1.closed.completeSpace_coe
  obtain ⟨x₀, hx₀, n₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot irr.1.nonzero
  have : Nontrivial H := ⟨⟨x₀, 0, n₀⟩⟩
  have key : ∀ t : ℝ, (∀ x ∈ V, ⟪x, B x⟫_ℝ ≤ t * ‖x‖ ^ 2) ∨ ∀ x ∈ V, t * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ := by
    intro t
    set r : ℝ := (‖B - t • (1 : H →L[ℝ] H)‖ + 1)⁻¹ with hr
    have r0 : 0 < r := inv_pos.2 (by positivity)
    set T : H →L[ℝ] H := r • (B - t • 1) with hT
    have T1 : ‖T‖ ≤ 1 := by
      rw [hT, norm_smul, Real.norm_of_nonneg r0.le, hr, inv_mul_le_iff₀ (by positivity)]; linarith
    have Tx : ∀ x, T x = r • (B x - t • x) := fun x => by simp [hT]
    have Ts : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := fun x y => by
      rw [Tx, Tx, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sym]; simp
    have TV : ∀ x ∈ V, T x ∈ V := fun x hx => by rw [Tx]; exact V.smul_mem _ (V.sub_mem (into x hx) (V.smul_mem _ hx))
    have Tle : ∀ x, ‖T x‖ ≤ ‖x‖ := fun x => (T.le_opNorm x).trans (by nlinarith [norm_nonneg x])
    have X1 : ‖(1 : H →L[ℝ] H) - T * T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      change ‖x - T (T x)‖ ≤ ‖x‖
      have e := norm_sub_sq_real x (T (T x))
      rw [← Ts, real_inner_self_eq_norm_sq] at e
      have := Tle (T x)
      refine le_of_sq_le_sq ?_ (norm_nonneg x)
      nlinarith [norm_nonneg (T (T x)), norm_nonneg (T x)]
    obtain ⟨Y, Y1, Y2, Yc⟩ := a_root_of X1
    set R : H →L[ℝ] H := 1 - Y with hR
    have R2 : R * R = T * T := by rw [Y2]; abel
    have Rc : ∀ g : H →L[ℝ] H, g * T = T * g → g * R = R * g := fun g hg => by
      have : g * Y = Y * g := Yc g (by
        rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hg, mul_assoc, hg, mul_assoc])
      rw [hR, mul_sub, sub_mul, this, mul_one, one_mul]
    have Rpos : ∀ x, 0 ≤ ⟪x, R x⟫_ℝ := fun x => by
      change 0 ≤ ⟪x, x - Y x⟫_ℝ
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have a := (real_inner_le_norm x (Y x)); have b := Y.le_opNorm x
      nlinarith [norm_nonneg x, norm_nonneg (Y x)]
    have TR : T * R = R * T := Rc T rfl
    have PT : V.starProjection * T = T * V.starProjection := by
      ext x; exact (proj_commutes Ts TV TV x).symm
    have RV : ∀ x ∈ V, R x ∈ V := fun x hx => by
      have := congrArg (fun f : H →L[ℝ] H => f x) (Rc _ PT)
      change V.starProjection (R x) = R (V.starProjection x) at this
      rw [Submodule.starProjection_eq_self_iff.2 hx] at this
      exact Submodule.starProjection_eq_self_iff.1 this
    let K : Submodule ℝ H := V ⊓ LinearMap.ker (R + T : H →L[ℝ] H).toLinearMap
    have memK : ∀ x, x ∈ K ↔ x ∈ V ∧ R x + T x = 0 := fun x => Iff.rfl
    have Kc : IsClosed (K : Set H) := irr.1.closed.inter (ContinuousLinearMap.isClosed_ker (R + T))
    have Kk : ∀ g ∈ S, ∀ x ∈ K, g x ∈ K := fun g hg x hx => by
      have gT : g * T = T * g := by rw [hT, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, com g hg]; simp
      have a := congrArg (fun f : H →L[ℝ] H => f x) gT
      have b := congrArg (fun f : H →L[ℝ] H => f x) (Rc g gT)
      change g (T x) = T (g x) at a; change g (R x) = R (g x) at b
      exact (memK _).2 ⟨irr.1.kept g hg x hx.1, by rw [← a, ← b, ← map_add, ((memK x).1 hx).2, map_zero]⟩
    have back : ∀ x, ⟪x, T x⟫_ℝ = r * (⟪x, B x⟫_ℝ - t * ‖x‖ ^ 2) := fun x => by
      rw [Tx, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hK : K = ⊥
    · right; intro x hx
      have z : R x - T x ∈ K := (memK _).2 ⟨V.sub_mem (RV x hx) (TV x hx), by
        have a := congrArg (fun f : H →L[ℝ] H => f x) R2
        have b := congrArg (fun f : H →L[ℝ] H => f x) TR
        change R (R x) = T (T x) at a; change T (R x) = R (T x) at b
        rw [map_sub, map_sub, a, b]; abel⟩
      rw [hK, Submodule.mem_bot, sub_eq_zero] at z
      have := Rpos x; rw [z, back] at this
      have := nonneg_of_mul_nonneg_right this r0; linarith
    · left; intro x hx
      have hx' : x ∈ K := by rw [irr.2 K inf_le_left ⟨Kc, Kk, hK⟩]; exact hx
      have z : T x = -R x := eq_neg_of_add_eq_zero_right ((memK x).1 hx').2
      have := Rpos x
      have q := back x; rw [z, inner_neg_right] at q
      have : r * (⟪x, B x⟫_ℝ - t * ‖x‖ ^ 2) ≤ 0 := by linarith
      have := nonpos_of_mul_nonpos_right this r0; linarith
  have p₀ : 0 < ‖x₀‖ ^ 2 := by have := norm_pos_iff.2 n₀; positivity
  refine ⟨⟪x₀, B x₀⟫_ℝ / ‖x₀‖ ^ 2, fun x hx => ?_⟩
  by_cases n : x = 0
  · simp [n]
  have p : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 n; positivity
  set a := ⟪x₀, B x₀⟫_ℝ / ‖x₀‖ ^ 2 with ha
  set b := ⟪x, B x⟫_ℝ / ‖x‖ ^ 2 with hb
  have ea : ⟪x₀, B x₀⟫_ℝ = a * ‖x₀‖ ^ 2 := by rw [ha, div_mul_cancel₀ _ p₀.ne']
  have eb : ⟪x, B x⟫_ℝ = b * ‖x‖ ^ 2 := by rw [hb, div_mul_cancel₀ _ p.ne']
  rw [eb]; congr 1
  rcases key ((a + b) / 2) with h | h
  · have h1 := h x hx; have h2 := h x₀ hx₀
    rw [eb] at h1; rw [ea] at h2
    linarith [le_of_mul_le_mul_right h1 p, le_of_mul_le_mul_right h2 p₀]
  · have h1 := h x hx; have h2 := h x₀ hx₀
    rw [eb] at h1; rw [ea] at h2
    linarith [le_of_mul_le_mul_right h1 p, le_of_mul_le_mul_right h2 p₀]

/-- the square of the length of a sum of orthogonal states -/
theorem length_of_sum {ι : Type*} [Fintype ι] {W : ι → Submodule ℝ H} (o : AllOrthogonal W) (v : ι → H) (hv : ∀ i, v i ∈ W i) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => o i j hj.symm _ (hv i) _ (hv j)) (by simp), real_inner_self_eq_norm_sq]

/-- **Theorem 4, for orthogonal kinds.** The states are an orthogonal sum of irreducible kinds, indexed
by `ι`. Then a family of kinds that are orthogonal to one another, indexed by `κ`, has at most as many
members. -/
theorem closed_kinds_le_parts [CompleteSpace H] {ι κ : Type*} [Fintype ι] [Fintype κ] (inv : HasInverses S)
    (V : ι → Submodule ℝ H) (irr : ∀ i, IsIrreducible S (V i)) (oV : AllOrthogonal V)
    (total : ∀ x, ∃ v : ι → H, (∀ i, v i ∈ V i) ∧ x = ∑ i, v i)
    (W : κ → Submodule ℝ H) (kind : ∀ j, Kind S (W j)) (oW : AllOrthogonal W) : Fintype.card κ ≤ Fintype.card ι := by
  classical
  have : ∀ i, CompleteSpace (V i) := fun i => (irr i).1.closed.completeSpace_coe
  have : ∀ j, CompleteSpace (W j) := fun j => (kind j).closed.completeSpace_coe
  let e : ι → H →L[ℝ] H := fun i => (V i).starProjection
  let P : κ → H →L[ℝ] H := fun j => (W j).starProjection
  have eV : ∀ i x, x ∈ V i → e i x = x := fun i x hx => Submodule.starProjection_eq_self_iff.2 hx
  have whole : ∀ x, x = ∑ i, e i x := fun x => by
    obtain ⟨v, hv, h⟩ := total x
    have : ∀ i, e i x = v i := fun i => by
      rw [h, map_sum, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
      · exact eV i _ (hv i)
      · refine (Submodule.starProjection_apply_eq_zero_iff (V i)).2 ?_
        rw [Submodule.mem_orthogonal]; intro u hu; exact oV i k hk.symm u hu _ (hv k)
    rw [Finset.sum_congr rfl fun i _ => this i]; exact h
  -- the projections commute with the symmetries
  have ce : ∀ i, ∀ g ∈ S, g * e i = e i * g := fun i g hg => by
    obtain ⟨g', hg', adj⟩ := inv g hg
    ext x; exact proj_commutes adj ((irr i).1.kept g hg) ((irr i).1.kept g' hg') x
  have cP : ∀ j, ∀ g ∈ S, g * P j = P j * g := fun j g hg => by
    obtain ⟨g', hg', adj⟩ := inv g hg
    ext x; exact proj_commutes adj ((kind j).kept g hg) ((kind j).kept g' hg') x
  -- one number for every part and every kind
  have num : ∀ i j, ∃ c : ℝ, ∀ x ∈ V i, ‖P j x‖ ^ 2 = c * ‖x‖ ^ 2 := fun i j => by
    obtain ⟨c, hc⟩ := one_number (irr i) (B := e i * P j * e i)
      (fun x y => by
        change ⟪e i (P j (e i x)), y⟫_ℝ = ⟪x, e i (P j (e i y))⟫_ℝ
        rw [proj_symm (V i), proj_symm (W j), proj_symm (V i)])
      (fun g hg => by rw [← mul_assoc, ← mul_assoc, ce i g hg, mul_assoc (e i) g, cP j g hg, mul_assoc, mul_assoc, ce i g hg]; simp only [mul_assoc])
      (fun x _ => Submodule.starProjection_apply_mem _ _)
    refine ⟨c, fun x hx => ?_⟩
    rw [← hc x hx, ← proj_sq (W j) x]
    change _ = ⟪x, e i (P j (e i x))⟫_ℝ
    rw [← proj_symm (V i)]
    change _ = ⟪e i x, P j (e i x)⟫_ℝ
    rw [eV i x hx]
  choose c hc using num
  have c0 : ∀ i j, 0 ≤ c i j := fun i j => by
    obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (irr i).1.nonzero
    have := hc i j x hx
    have p : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 n; positivity
    by_contra q; nlinarith [sq_nonneg ‖P j x‖, mul_neg_of_neg_of_pos (not_le.1 q) p]
  -- for every part the numbers add up to at most one
  have rows : ∀ i, ∑ j, c i j ≤ 1 := fun i => by
    obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (irr i).1.nonzero
    have p : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 n; positivity
    have s : ‖∑ j, P j x‖ ^ 2 = ∑ j, ‖P j x‖ ^ 2 := length_of_sum oW _ fun j => Submodule.starProjection_apply_mem _ _
    have t : ⟪x, ∑ j, P j x⟫_ℝ = ∑ j, ‖P j x‖ ^ 2 := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => proj_sq (W j) x
    have q := norm_sub_sq_real x (∑ j, P j x)
    rw [s, t, Finset.sum_congr rfl fun j _ => hc i j x hx, ← Finset.sum_mul] at q
    have := sq_nonneg ‖x - ∑ j, P j x‖
    by_contra m
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 m) p]
  -- for every kind they add up to at least one
  have cols : ∀ j, 1 ≤ ∑ i, c i j := fun j => by
    obtain ⟨v, hv, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (kind j).nonzero
    have pv : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 n; positivity
    have each : ∀ l, ‖e l v‖ ^ 2 ≤ c l j * ‖v‖ ^ 2 := fun l => by
      have a : ‖e l v‖ ^ 2 = ⟪P j (e l v), v⟫_ℝ := by
        have h1 : ‖e l v‖ ^ 2 = ⟪e l v, v⟫_ℝ := by rw [← proj_sq (V l) v, real_inner_comm]
        rw [h1, proj_symm (W j)]
        congr 1; exact (Submodule.starProjection_eq_self_iff.2 hv).symm
      have b := hc l j (e l v) (Submodule.starProjection_apply_mem _ _)
      have d := real_inner_le_norm (P j (e l v)) v
      rw [← a] at d
      by_cases z : ‖e l v‖ ^ 2 = 0
      · rw [z]; exact mul_nonneg (c0 l j) pv.le
      · have z' : 0 < ‖e l v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm z)
        have sq : (‖e l v‖ ^ 2) * ‖e l v‖ ^ 2 ≤ (c l j * ‖v‖ ^ 2) * ‖e l v‖ ^ 2 := by
          calc _ ≤ (‖P j (e l v)‖ * ‖v‖) * (‖P j (e l v)‖ * ‖v‖) := mul_self_le_mul_self z'.le d
            _ = ‖P j (e l v)‖ ^ 2 * ‖v‖ ^ 2 := by ring
            _ = _ := by rw [b]; ring
        exact le_of_mul_le_mul_right sq z'
    have s : ‖v‖ ^ 2 = ∑ l, ‖e l v‖ ^ 2 := by
      nth_rw 1 [whole v]; exact length_of_sum oV _ fun l => Submodule.starProjection_apply_mem _ _
    have : 1 * ‖v‖ ^ 2 ≤ (∑ l, c l j) * ‖v‖ ^ 2 := by
      rw [one_mul, Finset.sum_mul]; nth_rw 1 [s]; exact Finset.sum_le_sum fun l _ => each l
    exact le_of_mul_le_mul_right this pv
  have : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by
    calc (Fintype.card κ : ℝ) = ∑ _j : κ, (1 : ℝ) := by simp
      _ ≤ ∑ j, ∑ i, c i j := Finset.sum_le_sum fun j _ => cols j
      _ = ∑ i, ∑ j, c i j := Finset.sum_comm
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => rows i
      _ = Fintype.card ι := by simp
  exact_mod_cast this

/-! ## Kinds that are independent and not orthogonal -/

/-- Let `g` commute with all symmetries, and let it stretch every vector of the irreducible kind `V` by
the same factor, which is not zero. Then the image of `V` is an irreducible kind. -/
theorem image_is_irreducible [CompleteSpace H] {V : Submodule ℝ H} (irr : IsIrreducible S V) {g : H →L[ℝ] H}
    (com : ∀ h ∈ S, h * g = g * h) {c : ℝ} (c0 : 0 < c) (len : ∀ x ∈ V, ‖g x‖ ^ 2 = c * ‖x‖ ^ 2) :
    IsIrreducible S (V.map g.toLinearMap) := by
  have : CompleteSpace V := irr.1.closed.completeSpace_coe
  have low : ∀ x ∈ V, ‖x‖ ≤ (Real.sqrt c)⁻¹ * ‖g x‖ := fun x hx => by
    have e : ‖g x‖ = Real.sqrt c * ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (g x)), len x hx, Real.sqrt_mul c0.le, Real.sqrt_sq (norm_nonneg x)]
    rw [e, inv_mul_cancel_left₀ (Real.sqrt_pos.2 c0).ne']
  have cl : IsClosed ((V.map g.toLinearMap : Submodule ℝ H) : Set H) := by
    have a : AntilipschitzWith (Real.toNNReal (Real.sqrt c)⁻¹) (g.comp V.subtypeL) :=
      AddMonoidHomClass.antilipschitz_of_bound (g.comp V.subtypeL) fun x => by
        rw [Real.coe_toNNReal _ (inv_nonneg.2 (Real.sqrt_nonneg c))]; exact low x x.2
    have r := a.isClosed_range (g.comp V.subtypeL).uniformContinuous
    convert r using 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  have move : ∀ h ∈ S, ∀ x, h (g x) = g (h x) := fun h hh x => congrArg (fun f : H →L[ℝ] H => f x) (com h hh)
  refine ⟨⟨cl, ?_, ?_⟩, fun U hU kU => le_antisymm hU ?_⟩
  · rintro h hh _ ⟨x, hx, rfl⟩; exact ⟨h x, irr.1.kept h hh x hx, (move h hh x).symm⟩
  · obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot irr.1.nonzero
    intro b
    have z : g x = 0 := (Submodule.mem_bot ℝ).1 (b ▸ ⟨x, hx, rfl⟩ : g x ∈ (⊥ : Submodule ℝ H))
    have := low x hx; rw [z, norm_zero, mul_zero] at this
    exact n (norm_le_zero_iff.1 this)
  · have k : Kind S (V ⊓ U.comap g.toLinearMap) := by
      refine ⟨irr.1.closed.inter (kU.closed.preimage g.continuous), fun h hh x hx => ⟨irr.1.kept h hh x hx.1, ?_⟩, ?_⟩
      · change g (h x) ∈ U; rw [← move h hh]; exact kU.kept h hh _ hx.2
      · obtain ⟨u, hu, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kU.nonzero
        obtain ⟨x, hx, rfl⟩ := hU hu
        intro b
        have : x ∈ (⊥ : Submodule ℝ H) := b ▸ ⟨hx, hu⟩
        rw [(Submodule.mem_bot ℝ).1 this] at n; exact n (map_zero _)
    rintro _ ⟨x, hx, rfl⟩
    have : x ∈ V ⊓ U.comap g.toLinearMap := by rw [irr.2 _ inf_le_left k]; exact hx
    exact this.2

theorem proj_commutes_all (inv : HasInverses S) {U : Submodule ℝ H} [U.HasOrthogonalProjection]
    (h : ∀ g ∈ S, ∀ x ∈ U, g x ∈ U) : ∀ g ∈ S, g * U.starProjection = U.starProjection * g := fun g hg => by
  obtain ⟨g', hg', adj⟩ := inv g hg
  ext x; exact proj_commutes adj (h g hg) (h g' hg') x

/-- For an irreducible kind `V` and a subspace `W` that the symmetries map into itself, the
projection on `W` shortens all vectors of `V` by the same factor. -/
theorem one_factor [CompleteSpace H] (inv : HasInverses S) {V W : Submodule ℝ H} (irr : IsIrreducible S V)
    [W.HasOrthogonalProjection] (kW : ∀ g ∈ S, ∀ x ∈ W, g x ∈ W) :
    ∃ c : ℝ, ∀ x ∈ V, ‖W.starProjection x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  have : CompleteSpace V := irr.1.closed.completeSpace_coe
  have a := proj_commutes_all inv irr.1.kept
  have b := proj_commutes_all inv kW
  obtain ⟨c, hc⟩ := one_number irr (B := V.starProjection * W.starProjection * V.starProjection)
    (fun x y => by
      change ⟪V.starProjection (W.starProjection (V.starProjection x)), y⟫_ℝ = ⟪x, V.starProjection (W.starProjection (V.starProjection y))⟫_ℝ
      rw [proj_symm V, proj_symm W, proj_symm V])
    (fun g hg => by rw [← mul_assoc, ← mul_assoc, a g hg, mul_assoc V.starProjection g, b g hg, mul_assoc, mul_assoc, a g hg]; simp only [mul_assoc])
    (fun x _ => Submodule.starProjection_apply_mem _ _)
  refine ⟨c, fun x hx => ?_⟩
  have e : V.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
  rw [← hc x hx, ← proj_sq W x]
  change _ = ⟪x, V.starProjection (W.starProjection (V.starProjection x))⟫_ℝ
  rw [← proj_symm V, e]

/-- Every kind contains an irreducible kind. -/
theorem contains_an_irreducible [CompleteSpace H] {ι : Type*} [Fintype ι] (inv : HasInverses S)
    (V : ι → Submodule ℝ H) (irr : ∀ i, IsIrreducible S (V i))
    (total : ∀ x, ∃ v : ι → H, (∀ i, v i ∈ V i) ∧ x = ∑ i, v i)
    {W : Submodule ℝ H} (kind : Kind S W) : ∃ U ≤ W, IsIrreducible S U := by
  have : CompleteSpace W := kind.closed.completeSpace_coe
  obtain ⟨w, hw, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kind.nonzero
  obtain ⟨v, hv, e⟩ := total w
  obtain ⟨i, hi⟩ : ∃ i, W.starProjection (v i) ≠ 0 := by
    by_contra q; push Not at q
    apply n
    rw [← Submodule.starProjection_eq_self_iff.2 hw, e, map_sum]; exact Finset.sum_eq_zero fun i _ => q i
  obtain ⟨c, hc⟩ := one_factor inv (irr i) kind.kept
  have c0 : 0 < c := by
    have p := hc (v i) (hv i)
    have q : 0 < ‖W.starProjection (v i)‖ ^ 2 := by have := norm_pos_iff.2 hi; positivity
    by_contra m; nlinarith [sq_nonneg ‖v i‖, mul_nonneg (neg_nonneg.2 (not_lt.1 m)) (sq_nonneg ‖v i‖)]
  refine ⟨(V i).map W.starProjection.toLinearMap, ?_, image_is_irreducible (irr i) (proj_commutes_all inv kind.kept) c0 hc⟩
  rintro _ ⟨x, _, rfl⟩; exact Submodule.starProjection_apply_mem W x

/-- Let `A` be closed and mapped into itself, and let the irreducible kind `U` have only zero in common
with it. Then there is a kind orthogonal to `A` that spans with `A` the same as `U` does, and the sum is
closed. -/
theorem straighten [CompleteSpace H] (inv : HasInverses S) {A U : Submodule ℝ H} (cA : IsClosed (A : Set H))
    (kA : ∀ g ∈ S, ∀ x ∈ A, g x ∈ A) (irr : IsIrreducible S U) (dis : Disjoint A U) :
    ∃ Q : Submodule ℝ H, Kind S Q ∧ (∀ x ∈ A, ∀ y ∈ Q, ⟪x, y⟫_ℝ = 0) ∧ Q ≤ A ⊔ U ∧ IsClosed ((A ⊔ U : Submodule ℝ H) : Set H) := by
  have : CompleteSpace A := cA.completeSpace_coe
  obtain ⟨c, hc⟩ := one_factor inv irr kA
  let q : H →L[ℝ] H := 1 - A.starProjection
  have qx : ∀ x, q x = x - A.starProjection x := fun x => rfl
  have py : ∀ x, ‖q x‖ ^ 2 = ‖x‖ ^ 2 - ‖A.starProjection x‖ ^ 2 := fun x => by
    rw [qx, norm_sub_sq_real, proj_sq]; ring
  have len : ∀ x ∈ U, ‖q x‖ ^ 2 = (1 - c) * ‖x‖ ^ 2 := fun x hx => by rw [py, hc x hx]; ring
  have c1 : 0 < 1 - c := by
    obtain ⟨u, hu, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot irr.1.nonzero
    have p : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.2 n; positivity
    by_contra m
    have z : ‖q u‖ ^ 2 ≤ 0 := by rw [len u hu]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 m) p.le
    have z' : q u = 0 := by simpa using le_antisymm z (sq_nonneg _)
    rw [qx, sub_eq_zero] at z'
    have : u ∈ A := by rw [z']; exact Submodule.starProjection_apply_mem A u
    exact n ((Submodule.disjoint_def.1 dis) u this hu)
  have com : ∀ g ∈ S, g * q = q * g := fun g hg => by
    change g * (1 - A.starProjection) = (1 - A.starProjection) * g
    rw [mul_sub, sub_mul, proj_commutes_all inv kA g hg, mul_one, one_mul]
  have K := (image_is_irreducible irr com c1 len).1
  have orth : ∀ x ∈ A, ∀ y, ⟪x, q y⟫_ℝ = 0 := fun x hx y => by
    rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero y x hx
  have qA : ∀ x ∈ A, q x = 0 := fun x hx => by rw [qx, Submodule.starProjection_eq_self_iff.2 hx, sub_self]
  refine ⟨U.map q.toLinearMap, K, ?_, ?_, ?_⟩
  · rintro x hx _ ⟨y, _, rfl⟩; exact orth x hx y
  · rintro _ ⟨y, hy, rfl⟩
    change y - A.starProjection y ∈ A ⊔ U
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A y))
  · have e : ((A ⊔ U : Submodule ℝ H) : Set H) = q ⁻¹' ((U.map q.toLinearMap : Submodule ℝ H) : Set H) := by
      ext x; constructor
      · intro hx
        obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
        exact ⟨u, hu, by change q u = q (a + u); rw [map_add, qA a ha, zero_add]⟩
      · rintro ⟨u, hu, h⟩
        change q u = q x at h
        have : x = A.starProjection (x - u) + u := by
          rw [qx, qx] at h
          calc x = (x - A.starProjection x) + A.starProjection x := by abel
            _ = A.starProjection (x - u) + u := by rw [← h, map_sub]; abel
        rw [this]; exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A _)) (Submodule.mem_sup_right hu)
    rw [e]; exact K.closed.preimage q.continuous

/-- **Theorem 4. No more kinds than irreducible parts.** The kinds need not be orthogonal. It is enough that no state of
one of them, other than zero, is a sum of states of the others. There are never more of them than
irreducible parts. -/
theorem independent_kinds_le_parts [CompleteSpace H] {ι κ : Type*} [Fintype ι] [Fintype κ] (inv : HasInverses S)
    (V : ι → Submodule ℝ H) (irr : ∀ i, IsIrreducible S (V i)) (oV : AllOrthogonal V)
    (total : ∀ x, ∃ v : ι → H, (∀ i, v i ∈ V i) ∧ x = ∑ i, v i)
    (W : κ → Submodule ℝ H) (kind : ∀ j, Kind S (W j)) (ind : iSupIndep W) : Fintype.card κ ≤ Fintype.card ι := by
  classical
  choose U hU iU using fun j => contains_an_irreducible inv V irr total (kind j)
  have indU : iSupIndep U := ind.mono hU
  have step : ∀ s : Finset κ, ∃ Q : κ → Submodule ℝ H, (∀ j ∈ s, Kind S (Q j)) ∧
      (∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x ∈ Q j, ∀ y ∈ Q k, ⟪x, y⟫_ℝ = 0) ∧ (∀ j ∈ s, Q j ≤ s.sup U) ∧
      IsClosed ((s.sup U : Submodule ℝ H) : Set H) ∧ ∀ g ∈ S, ∀ x ∈ s.sup U, g x ∈ s.sup U := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨U, by simp, by simp, by simp, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Q, k, o, le, cl, kp⟩ := ih
      have dis : Disjoint (s.sup U) (U a) := by
        have := indU.disjoint_biSup (x := a) (y := (s : Set κ)) (by simpa using ha)
        rw [Finset.sup_eq_iSup]; simpa using this.symm
      obtain ⟨R, kR, oR, leR, clR⟩ := straighten inv cl kp (iU a) dis
      have ne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
      have e : (insert a s).sup U = s.sup U ⊔ U a := by rw [Finset.sup_insert, sup_comm]
      refine ⟨Function.update Q a R, ?_, ?_, ?_, by rw [e]; exact clR, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simpa using kR
        · rw [Function.update_of_ne (ne j hj)]; exact k j hj
      · intro j hj l hl n x hx y hy
        rcases Finset.mem_insert.1 hj with rfl | hj' <;> rcases Finset.mem_insert.1 hl with rfl | hl'
        · exact absurd rfl n
        · rw [Function.update_self] at hx; rw [Function.update_of_ne (ne l hl')] at hy
          rw [real_inner_comm]; exact oR y (le l hl' hy) x hx
        · rw [Function.update_self] at hy; rw [Function.update_of_ne (ne j hj')] at hx
          exact oR x (le j hj' hx) y hy
        · rw [Function.update_of_ne (ne j hj')] at hx; rw [Function.update_of_ne (ne l hl')] at hy
          exact o j hj' l hl' n x hx y hy
      · intro j hj; rw [e]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [Function.update_self]; exact leR
        · rw [Function.update_of_ne (ne j hj)]; exact (le j hj).trans le_sup_left
      · intro g hg x hx; rw [e] at hx ⊢
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (kp g hg y hy)) (Submodule.mem_sup_right ((iU a).1.kept g hg z hz))
  obtain ⟨Q, k, o, -, -, -⟩ := step Finset.univ
  exact closed_kinds_le_parts inv V irr oV total Q (fun j => k j (Finset.mem_univ j))
    fun j l n x hx y hy => o j (Finset.mem_univ j) l (Finset.mem_univ l) n x hx y hy

/-- The parts themselves are exclusive kinds, so the bound is reached. -/
theorem parts_are_closed_kinds {ι : Type*} (V : ι → Submodule ℝ H) (irr : ∀ i, IsIrreducible S (V i)) (oV : AllOrthogonal V) :
    (∀ i, Kind S (V i)) ∧ iSupIndep V := by
  refine ⟨fun i => (irr i).1, fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_⟩
  have h : ⨆ (j) (_ : j ≠ i), V j ≤ (V i)ᗮ := iSup₂_le fun j hj y hy =>
    (Submodule.mem_orthogonal _ _).2 fun u hu => oV i j hj.symm u hu y hy
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (h hx') x hx)

end Paper13
