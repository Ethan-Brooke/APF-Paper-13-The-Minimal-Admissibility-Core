import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.NormNum

/-!
Paper 13, Proposition B. The numbers 61, 19, 16, 3 and 42.

The fields of the Standard Model are entered as lists of multiplets, and the sums are computed. That
each of them gives irreducible representations is a standard fact and is not proved here.

The first part contains Theorem 4 for modules over a ring, without a topology. There a kind is any
submodule different from zero, and irreducible means simple. For the states of a particle this version
cannot be used, since a representation that is irreducible for closed subspaces is not a simple module.
The version for closed subspaces is in `ClosedKinds.lean`.
-/

namespace Paper13

open Module

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- The length of a finite sum of irreducible parts is the number of parts. -/
theorem length_of_irreducible_parts {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] [∀ i, IsSimpleModule A (S i)] :
    Module.length A (∀ i, S i) = Fintype.card ι := by
  rw [Module.length_pi_of_fintype]
  simp

/-- **No more kinds than irreducible parts.** The states are a sum of irreducible parts, indexed by
`ι`. Then a family of independent nonzero kinds, indexed by `κ`, has at most as many members. -/
theorem kinds_le_parts {ι κ : Type*} [Fintype ι] [Fintype κ] (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] [∀ i, IsSimpleModule A (S i)]
    (e : V ≃ₗ[A] ∀ i, S i) (W : κ → Submodule A V) (hW : ∀ j, W j ≠ ⊥) (hind : iSupIndep W) :
    Fintype.card κ ≤ Fintype.card ι := by
  classical
  have h1 : Module.length A (∀ j, W j) ≤ Module.length A V := by
    let f : (∀ j, W j) →ₗ[A] V := ∑ j, (W j).subtype ∘ₗ LinearMap.proj j
    refine Module.length_le_of_injective f ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∑ j, (x j : V) = 0 := by simpa [f] using hx
    funext j
    have key := (iSupIndep_def.1 hind j)
    have hj : (x j : V) = -∑ k ∈ Finset.univ.erase j, (x k : V) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hx'
      exact eq_neg_of_add_eq_zero_left hx'
    have hmem : (x j : V) ∈ ⨆ (k) (_ : k ≠ j), W k := by
      rw [hj]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
      exact Submodule.mem_iSup_of_mem k
        (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hk) (x k).2)
    have : (x j : V) ∈ (⊥ : Submodule A V) := by
      rw [← disjoint_iff.1 key]; exact ⟨(x j).2, hmem⟩
    exact Subtype.ext ((Submodule.mem_bot A).1 this)
  have h2 : (Fintype.card κ : ℕ∞) ≤ Module.length A (∀ j, W j) := by
    rw [Module.length_pi_of_fintype]
    have : ∀ j, (1 : ℕ∞) ≤ Module.length A (W j) := fun j => by
      have : Nontrivial (W j) := (Submodule.nontrivial_iff_ne_bot).2 (hW j)
      exact Order.one_le_iff_pos.2 Module.length_pos
    calc (Fintype.card κ : ℕ∞) = ∑ _j : κ, (1 : ℕ∞) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => this j
  have h3 : Module.length A V = Fintype.card ι := by
    rw [e.length_eq, length_of_irreducible_parts]
  have := h2.trans (h1.trans h3.le)
  exact_mod_cast this

/-- **As many kinds as irreducible parts.** The parts themselves are nonzero, respect the symmetries
and are independent. So the bound of `kinds_le_parts` is reached. -/
theorem parts_are_kinds {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] [∀ i, IsSimpleModule A (S i)]
    (e : V ≃ₗ[A] ∀ i, S i) :
    ∃ W : ι → Submodule A V, (∀ i, W i ≠ ⊥) ∧ iSupIndep W := by
  classical
  let W : ι → Submodule A V := fun i =>
    LinearMap.ker (LinearMap.pi fun k : {k // k ≠ i} => LinearMap.proj (k : ι) ∘ₗ e.toLinearMap)
  have mem : ∀ i v, v ∈ W i ↔ ∀ k, k ≠ i → e v k = 0 := by
    intro i v
    simp only [W, LinearMap.mem_ker]
    constructor
    · intro h k hk; exact congrFun h ⟨k, hk⟩
    · intro h; funext k; exact h k.1 k.2
  refine ⟨W, fun i h => ?_, ?_⟩
  · have : Nontrivial (S i) := IsSimpleModule.nontrivial A (S i)
    obtain ⟨x, hx⟩ := exists_ne (0 : S i)
    have hm : e.symm (Pi.single i x) ∈ W i := by
      rw [mem]; intro k hk; simp [Pi.single_eq_of_ne hk]
    rw [h, Submodule.mem_bot] at hm
    have : (Pi.single i x : ∀ i, S i) = 0 := by simpa using hm
    exact hx (by simpa using congrFun this i)
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro v hv hv'
    have hle : (⨆ (k) (_ : k ≠ i), W k) ≤ LinearMap.ker (LinearMap.proj i ∘ₗ e.toLinearMap) := by
      refine iSup₂_le fun k hk w hw => ?_
      exact (mem k w).1 hw i (Ne.symm hk)
    have h0 : e v i = 0 := hle hv'
    have : e v = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk; exact h0
      · exact (mem i v).1 hv k hk
    simpa using this

/-- A list of multiplets. Each has a number of components and a number of copies. -/
abbrev Content := List (ℕ × ℕ)

/-- The number of components of all multiplets: the kinds distinguished when the gauge symmetry is
not respected. -/
def components (c : Content) : ℕ := (c.map fun x => x.1 * x.2).sum

/-- The number of multiplets: the kinds distinguished by tests that respect the gauge symmetry. -/
def multiplets (c : Content) : ℕ := (c.map fun x => x.2).sum

/-- The left-handed Weyl fermions of `n` generations without a right-handed neutrino. -/
def fermions (n : ℕ) : Content := [(6, n), (3, n), (3, n), (2, n), (1, n)]

/-- The gauge fields of color, weak isospin and hypercharge. -/
def gauge : Content := [(8, 1), (3, 1), (1, 1)]

/-- One Higgs doublet in real components. -/
def higgs : Content := [(4, 1)]

/-- The field content with `n` generations. -/
def content (n : ℕ) : Content := fermions n ++ gauge ++ higgs

theorem components_content (n : ℕ) : components (content n) = 15 * n + 16 := by
  simp [components, content, fermions, gauge, higgs]; ring

theorem multiplets_content (n : ℕ) : multiplets (content n) = 5 * n + 4 := by
  simp [multiplets, content, fermions, gauge, higgs]; ring

/-- The four numbers for three generations. There are 61 parts under the symmetries of space-time and
CPT, and 19 if the gauge symmetry is included. Of the 19, 16 are multiplets of matter and 3 are gauge
fields. The two counts differ by 42. -/
theorem the_four_numbers :
    components (content 3) = 61 ∧ multiplets (content 3) = 19 ∧
    multiplets (fermions 3 ++ higgs) = 16 ∧ multiplets gauge = 3 ∧
    components (content 3) - multiplets (content 3) = 42 := by decide

/-- A right-handed neutrino in each generation gives 64 components and 22 multiplets. -/
theorem with_right_handed_neutrinos :
    components ((1, 3) :: content 3) = 64 ∧ multiplets ((1, 3) :: content 3) = 22 := by decide

/-- After the Higgs mechanism: six quark flavors, three charged leptons, three neutrinos, gluons,
photon, `W`, `Z` and the Higgs boson. There are 58 components and 17 multiplets. -/
def afterHiggs : Content := [(6, 6), (2, 3), (1, 3), (8, 1), (1, 1), (2, 1), (1, 1), (1, 1)]

theorem after_the_higgs_mechanism :
    components afterHiggs = 58 ∧ multiplets afterHiggs = 17 := by decide

end Paper13
