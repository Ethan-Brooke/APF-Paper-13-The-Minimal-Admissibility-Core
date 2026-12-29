/-
Paper 13, Theorem 3. What each group is equivalent to.

The proofs rest on the theorems of Paper 5, whose files are used here unchanged. The definitions are
those of `TheAssumptions.lean`.
-/
import TheAssumptions
import WhatNoComparisonShows
import AQuarterTurnIsEnough
import AnswersAtFullStrength
import ASureAnswer
import ThreeAnswersAreEnough
import ACopyBesideIt
import WhatCannotBeUndone
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open Matrix Complex
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace Paper13

/-! ## Group 1. Records -/

section Records
variable {S R : Type*} [DecidableEq R]

/-- **Records.** With all four assumptions at most `C / ε` steps of any history cannot be undone. -/
theorem records_group {op : S → S → Prop} {held : S → Finset R} {price : Finset R → ℝ} {C ε : ℝ}
    (empty : price ∅ = 0) (b : Budget price held C) (l : LeastCost price C ε) (p : Persistence op held)
    (r : Return op held) (c : ℕ → S) (h : ∀ i, Reached op (c i) (c (i + 1))) :
    {i | ¬ Reached op (c (i + 1)) (c i)}.Finite ∧ ({i | ¬ Reached op (c (i + 1)) (c i)}.ncard : ℝ) ≤ C / ε := by
  have := Paper1.the_steps_that_cannot_be_undone (step := op) (rec := held) p r l.1 l.2 empty c h fun i => b _
  exact this

end Records

/-! ## Group 2. Comparison -/

section Comparison
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The system is one of complex matrices. The members of `V` are read as lists of `n` complex numbers
and the operators as matrices. The comparison is the real part of the usual inner product. The
matrices contain `i` and with each its conjugate transpose. -/
def ByComplexMatrices (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : Subalgebra ℝ (V →ₗ[ℝ] V)) : Prop :=
  ∃ (n : ℕ) (e : V →ₗ[ℝ] (Fin n → ℂ)) (M : A →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ), Function.Surjective e ∧
    (∀ x y, s x y = (star (e x) ⬝ᵥ e y).re) ∧ (∀ (a : A) x, e (a.1 x) = M a *ᵥ e x) ∧
    (∀ a, ∃ b, M b = (M a)ᴴ) ∧ ∃ J, M J = I • 1

/-- One direction: a system of complex matrices satisfies the four conditions. -/
theorem from_complex_matrices (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : Subalgebra ℝ (V →ₗ[ℝ] V)) (h : ByComplexMatrices s A) :
    Comparison s ∧ Finiteness s ∧ Adjoints s A ∧ HasQuarterTurn s A := by
  classical
  obtain ⟨n, e, M, onto, hs, he, back, ⟨J, hJ⟩⟩ := h
  refine ⟨⟨fun x y => ?_, fun w => ?_⟩, ?_, fun a ha => ?_, ⟨J.1, J.2, fun x y => ?_, fun a ha x y => ?_⟩⟩
  · rw [hs, hs, ← Complex.conj_re (star (e y) ⬝ᵥ e x)]
    congr 1
    exact Matrix.star_dotProduct _ _
  · rw [hs, dotProduct, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; exact normSq_nonneg _
  · choose g hg using onto
    let u : Fin n × Bool → V := fun k => g (Pi.single k.1 (if k.2 then 1 else I))
    refine ⟨Finset.univ.image u, fun w => ?_⟩
    refine ⟨∑ k : Fin n × Bool, (if k.2 then (e w k.1).re else (e w k.1).im) • u k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), fun y => ?_⟩
    have : e (∑ k : Fin n × Bool, (if k.2 then (e w k.1).re else (e w k.1).im) • u k) = e w := by
      rw [map_sum, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, map_smul, u, hg, if_true, Bool.false_eq_true, if_false]
      funext i
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single i]
      · simp [Complex.re_add_im]
      · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    rw [hs, hs, this]
  · obtain ⟨b, hb⟩ := back ⟨a, ha⟩
    refine ⟨b.1, b.2, fun x y => ?_⟩
    rw [hs, hs, he b, hb, he ⟨a, ha⟩, star_mulVec, dotProduct_mulVec]
  · have : e (J.1 (J.1 x)) = -e x := by rw [he, he, hJ]; simp [smul_smul, smul_mulVec]
    rw [hs, hs, this]; simp
  · have : e (J.1 (a x)) = e (a (J.1 x)) := by
      rw [he, he ⟨a, ha⟩, he ⟨a, ha⟩, he, hJ]; simp [smul_mulVec, mulVec_smul]
    rw [hs, hs, this]

/-- What compares as nothing with everything. -/
def null (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Submodule ℝ V := LinearMap.ker s

theorem mem_null {s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {x : V} : x ∈ null s ↔ ∀ y, s x y = 0 :=
  ⟨fun h y => by rw [LinearMap.mem_ker.1 h]; rfl, fun h => LinearMap.mem_ker.2 (LinearMap.ext h)⟩

/-- The comparison of what is left when nothing is counted as nothing. -/
noncomputable def left (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sym : ∀ x y, s x y = s y x) :
    (V ⧸ null s) →ₗ[ℝ] (V ⧸ null s) →ₗ[ℝ] ℝ :=
  (null s).liftQ
    { toFun := fun x => (null s).liftQ (s x) fun y hy => by
        rw [LinearMap.mem_ker, sym]; exact mem_null.1 hy x
      map_add' := fun x y => by apply Submodule.linearMap_qext; ext z; simp
      map_smul' := fun r x => by apply Submodule.linearMap_qext; ext z; simp }
    fun x hx => by
      rw [LinearMap.mem_ker]; apply Submodule.linearMap_qext; ext z; simpa using mem_null.1 hx z

theorem left_mk (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sym : ∀ x y, s x y = s y x) (x y : V) :
    left s sym (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = s x y := rfl

/-- What is left is a space with an inner product. -/
@[reducible] noncomputable def core (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : Comparison s) : InnerProductSpace.Core ℝ (V ⧸ null s) where
  inner x y := left s c.1 x y
  conj_inner_symm x y := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    simpa [left_mk] using c.1 y x
  re_inner_nonneg x := by
    induction x using Submodule.Quotient.induction_on with | _ x => simpa [left_mk] using c.2 x
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x h := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    rw [left_mk] at h
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_null.2 ((PaperFive.nothing_with_itself c.1 c.2 x).1 h)

/-- **Comparison.** The four conditions hold exactly for the systems of complex matrices. -/
theorem comparison_group (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : Subalgebra ℝ (V →ₗ[ℝ] V)) :
    (Comparison s ∧ Finiteness s ∧ Adjoints s A ∧ HasQuarterTurn s A) ↔ ByComplexMatrices s A := by
  refine ⟨fun ⟨c, fin, adj, turn⟩ => ?_, from_complex_matrices s A⟩
  classical
  let _ : NormedAddCommGroup (V ⧸ null s) := (core s c).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (V ⧸ null s) := InnerProductSpace.ofCore (core s c).toCore
  have inn : ∀ x y : V, ⟪(Submodule.Quotient.mk x : V ⧸ null s), Submodule.Quotient.mk y⟫_ℝ = s x y := fun x y => rfl
  have : FiniteDimensional ℝ (V ⧸ null s) := by
    obtain ⟨t, ht⟩ := fin
    refine ⟨⟨t.image (Submodule.Quotient.mk), ?_⟩⟩
    rw [eq_top_iff]; intro q _
    induction q using Submodule.Quotient.induction_on with | _ w =>
    obtain ⟨v, hv, h⟩ := ht w
    have : (Submodule.Quotient.mk w : V ⧸ null s) = Submodule.Quotient.mk v := by
      rw [Submodule.Quotient.eq, mem_null]; intro y; rw [map_sub, LinearMap.sub_apply, h, sub_self]
    rw [this, Finset.coe_image]
    have : (Submodule.Quotient.mk v : V ⧸ null s) ∈ (Submodule.span ℝ (t : Set V)).map (null s).mkQ := ⟨v, hv, rfl⟩
    rwa [Submodule.map_span] at this
  have goes : ∀ a : A, null s ≤ (null s).comap a.1 := fun a x hx => by
    obtain ⟨b, -, hb⟩ := adj a.1 a.2
    rw [Submodule.mem_comap, mem_null]; intro y; rw [hb]; exact mem_null.1 hx _
  let φ : A →ₐ[ℝ] ((V ⧸ null s) →ₗ[ℝ] (V ⧸ null s)) :=
    { toFun := fun a => (null s).mapQ (null s) a.1 (goes a)
      map_one' := by apply Submodule.linearMap_qext; ext x; rfl
      map_mul' := fun a b => by apply Submodule.linearMap_qext; ext x; rfl
      map_zero' := by apply Submodule.linearMap_qext; ext x; rfl
      map_add' := fun a b => by apply Submodule.linearMap_qext; ext x; rfl
      commutes' := fun r => by apply Submodule.linearMap_qext; ext x; rfl }
  have hφ : ∀ (a : A) (x : V), φ a (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a.1 x) := fun a x => rfl
  obtain ⟨J, hJA, hJ2, hJc⟩ := turn
  have same : ∀ x y : V, (∀ z, s x z = s y z) → (Submodule.Quotient.mk x : V ⧸ null s) = Submodule.Quotient.mk y :=
    fun x y h => by rw [Submodule.Quotient.eq, mem_null]; intro z; rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have q : PaperFive.QuarterTurn φ.range (φ ⟨J, hJA⟩) :=
    { back := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb, h⟩ := adj a.1 a.2
        refine ⟨⟨b, hb⟩, ?_⟩
        rw [LinearMap.eq_adjoint_iff]
        intro x y
        induction x using Submodule.Quotient.induction_on with | _ x =>
        induction y using Submodule.Quotient.induction_on with | _ y =>
        change ⟪(Submodule.Quotient.mk (b x) : V ⧸ null s), Submodule.Quotient.mk y⟫_ℝ = ⟪(Submodule.Quotient.mk x : V ⧸ null s), Submodule.Quotient.mk (a.1 y)⟫_ℝ
        rw [inn, inn, c.1, ← h, c.1]
      asked := ⟨_, rfl⟩
      twice := by
        apply Submodule.linearMap_qext; ext x
        exact same _ _ fun z => by rw [hJ2, map_neg, LinearMap.neg_apply]
      goes := by
        rintro _ ⟨a, rfl⟩
        apply Submodule.linearMap_qext; ext x
        exact same _ _ fun z => hJc a.1 a.2 x z }
  obtain ⟨n, e, M, h1, h2, h3, h4, h5, -⟩ := PaperFive.complex_matrices q
  refine ⟨n, (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).toLinearMap ∘ₗ e.toLinearMap ∘ₗ (null s).mkQ, M.comp φ.rangeRestrict, ?_, fun x y => ?_, fun a x => ?_, fun a => ?_, ⟨⟨J, hJA⟩, h4⟩⟩
  · exact (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).surjective.comp (e.surjective.comp (null s).mkQ_surjective)
  · rw [← inn, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  · have := h3 (φ.rangeRestrict a) (Submodule.Quotient.mk x)
    exact congrArg WithLp.ofLp this
  · obtain ⟨b, hb⟩ : LinearMap.adjoint (φ a) ∈ φ.range := q.back _ ⟨a, rfl⟩
    refine ⟨b, ?_⟩
    have := h5 (φ.rangeRestrict a)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← this]
    congr 1
    exact Subtype.ext hb

end Comparison

/-! ## Group 3. Answers -/

section Answers
variable {n : ℕ}

/-- **Answers.** The four conditions hold exactly if every effect is available. -/
theorem answers_group (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (O : Set (Matrix (Fin n) (Fin n) ℂ)) :
    ((∀ E ∈ O, IsEffect B E) ∧ Negations O ∧ Parts O ∧ Sums O ∧ Enough B O) ↔ O = {E | IsEffect B E} := by
  constructor
  · rintro ⟨own, neg, part, both, enough⟩
    exact PaperFive.at_full_strength ⟨own, neg.1, neg.2, part, both, enough⟩
  · rintro rfl
    have one : PaperFive.Answer B 1 := PaperFive.answer_one
    refine ⟨fun E h => h, ⟨one, fun E h => ⟨B.sub_mem B.one_mem h.1, h.2.2, by rw [sub_sub_cancel]; exact h.2.1⟩⟩,
      fun E h r r0 r1 => PaperFive.answer_smul h r0 r1, fun E h F k s => ⟨B.add_mem h.1 k.1, h.2.1.add k.2.1, s⟩, fun H hB hH => ?_⟩
    obtain ⟨t, ht⟩ := PaperFive.some_big H hH
    have key : H = (2 * t) • PaperFive.moved t H - t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have t0 : t ≠ 0 := ht.1.ne'
      rw [PaperFive.moved, smul_smul, smul_add, smul_smul, show 2 * t * (1 / 2) = t by ring, mul_inv_cancel₀ t0, one_smul, add_sub_cancel_left]
    rw [key]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (PaperFive.moved_answer ht hB)))
      (Submodule.smul_mem _ _ (Submodule.subset_span one))

end Answers

/-! ## Group 4. Chances -/

section Chances
variable {n : ℕ}

/-- **Additive chances.** They are exactly those given by a density matrix. -/
theorem additive_group (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (p : Matrix (Fin n) (Fin n) ℂ → ℝ) :
    Additive B p ↔ ∃ ρ ∈ B, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ E, IsEffect B E → p E = (ρ * E).trace.re := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨R, hB, hR, ht, h, -⟩ := PaperFive.trace_rule (B := B) (p := p) ⟨h1, h2, h3⟩
    exact ⟨R, hB, hR, ht, h⟩
  · rintro ⟨R, hB, hR, ht, h⟩
    refine ⟨fun E hE => ?_, ?_, fun E F hE hF hEF => ?_⟩
    · rw [h E hE]
      obtain ⟨K, hK⟩ := PaperFive.a_root hE.2.1
      rw [hK, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      exact (Complex.le_def.1 (hR.mul_mul_conjTranspose_same K).trace_nonneg).1
    · rw [h 1 PaperFive.answer_one, Matrix.mul_one, ht]; rfl
    · rw [h _ hEF, h _ hE, h _ hF, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

/-- With (P2) a rule gives chances to the members of any finite set, in whatever order they are listed. -/
theorem any_order {P : Rule} (names : Names P) {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (a : ι → ℂ) (i : ι) :
    P.chance (fun x => a ((Fintype.equivFin ι).symm x)) (Fintype.equivFin ι i) = P.chance (fun x => a (e.symm x)) (e i) := by
  obtain rfl : Fintype.card ι = n := by simpa using Fintype.card_congr e
  have := names ((Fintype.equivFin ι).symm.trans e) (fun x => a (e.symm x)) (Fintype.equivFin ι i)
  simpa using this

/-- A rule for lists as a rule for finite sets of answers, which is what Paper 5 speaks of. -/
noncomputable def Rule.forSets (P : Rule) : PaperFive.ChanceRule where
  chance {ι} _ a i := P.chance (fun x => a ((Fintype.equivFin ι).symm x)) (Fintype.equivFin ι i)
  nonneg _ _ := P.nonneg _ _
  whole {ι} _ a h := by
    rw [(Fintype.equivFin ι).sum_comp (P.chance fun x => a ((Fintype.equivFin ι).symm x))]
    exact P.whole _ (by rwa [(Fintype.equivFin ι).symm.sum_comp fun i => normSq (a i)])

theorem forSets_names {P : Rule} (names : Names P) : PaperFive.Names P.forSets := by
  intro ι κ _ _ e a k
  have := any_order names (e.symm.trans (Fintype.equivFin κ)) a (e k)
  simpa [Rule.forSets] using this.symm

theorem forSets_division {P : Rule} (names : Names P) {M : ℕ} (d : Division M P) : PaperFive.DivisionUpTo M P.forSets := by
  intro ι _ κ _ a b few h i
  let e := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun j => Fintype.card (κ (e.symm j))
  let E : (Σ i, κ i) ≃ Fin (∑ j, m j) :=
    (Equiv.sigmaCongrLeft (β := κ) e.symm).symm.trans ((Equiv.sigmaCongrRight fun j => Fintype.equivFin (κ (e.symm j))).trans finSigmaFinEquiv)
  have back : ∀ j k, E.symm (finSigmaFinEquiv ⟨j, k⟩) = ⟨e.symm j, (Fintype.equivFin (κ (e.symm j))).symm k⟩ := fun j k => by
    change Equiv.sigmaCongrLeft (β := κ) e.symm ((Equiv.sigmaCongrRight fun j => Fintype.equivFin (κ (e.symm j))).symm (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, k⟩))) = _
    rw [Equiv.symm_apply_apply]; rfl
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  have key := d m (fun x => a (e.symm x)) (fun x => b (E.symm x)) (by
    have := Fintype.card_congr E; rw [Fintype.card_fin] at this; rwa [← this]) (fun j => by
      simp only [back]
      rw [(Fintype.equivFin (κ (e.symm j))).symm.sum_comp fun k => normSq (b ⟨e.symm j, k⟩)]; exact h _) j
  change P.chance _ (e (e.symm j)) = _
  rw [Equiv.apply_symm_apply, key, ← (Fintype.equivFin (κ (e.symm j))).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := any_order names E b (E.symm (finSigmaFinEquiv ⟨j, k⟩))
  rw [Equiv.apply_symm_apply, back] at this
  exact this.symm

/-- **Names and division.** For questions with at most `M` answers, `M` at least three, the chances
are the squares. -/
theorem names_and_division {P : Rule} {M : ℕ} (names : Names P) (d : Division M P) (three : 3 ≤ M) {n : ℕ}
    (a : Fin n → ℂ) (h : ∑ i, normSq (a i) ≠ 0) (few : n ≤ M) (i : Fin n) :
    P.chance a i = normSq (a i) / ∑ j, normSq (a j) := by
  have := PaperFive.three_answers_are_enough (forSets_names names) (forSets_division names d) three a h (by simpa using few) i
  rw [← this]
  exact (any_order names (Equiv.refl _) a i).symm

/-- The rule of the squares. -/
noncomputable def squares : Rule where
  chance a i := normSq (a i) / ∑ j, normSq (a j)
  nonneg a i := div_nonneg (normSq_nonneg _) (Finset.sum_nonneg fun j _ => normSq_nonneg _)
  whole a h := by rw [← Finset.sum_div, div_self h]

/-- And the squares satisfy both, for every `M`. -/
theorem squares_satisfy_both : Names squares ∧ ∀ M, Division M squares := by
  refine ⟨fun e a k => ?_, fun M n m a b _ h i => ?_⟩
  · simp only [squares]; rw [Equiv.sum_comp e fun x => normSq (a x)]
  · simp only [squares]
    rw [← Finset.sum_div, h i, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_congr rfl fun j _ => h j]

end Chances

/-! ## Group 6. Copies -/

/-- **Copies.** The condition holds exactly for the maps of the form of Kraus. -/
theorem copies_group {n m : ℕ} (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Copies Φ ↔ ∃ K : Fin n × Fin m → Matrix (Fin m) (Fin n) ℂ, ∀ X, Φ X = ∑ z, K z * X * (K z)ᴴ :=
  PaperFive.with_a_copy Φ

end Paper13
