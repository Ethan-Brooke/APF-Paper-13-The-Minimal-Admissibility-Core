/-
Paper 13. The nineteen assumptions, and nothing else.

This file holds definitions only. The other files of Paper 13 are about exactly these: that they can
all hold together (AllTogether), that none follows from the others of its group (EachIsNeeded), and
what each group is equivalent to (WhatFollows). Whoever wants to know what is assumed has to read
this file and no other.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Paper13

/-! ## Group 1. Records

`S` is a set of conditions, and `op x y` says that some available operation leads from `x` to `y`.
In the condition `x` the finite set `held x` of records is held. A set of records has a price. -/

section Records
variable {S R : Type*} [DecidableEq R]

/-- `y` is reached from `x` by finitely many operations, or by none. -/
def Reached (op : S → S → Prop) : S → S → Prop := Relation.ReflTransGen op

/-- (R1) Budget. The price of what is held is never more than `C`. -/
def Budget (price : Finset R → ℝ) (held : S → Finset R) (C : ℝ) : Prop := ∀ x, price (held x) ≤ C

/-- (R2) Least cost. A record that is added raises the price by at least `ε`, a number above zero,
as long as the price stays in the budget. -/
def LeastCost (price : Finset R → ℝ) (C ε : ℝ) : Prop :=
  0 < ε ∧ ∀ (A : Finset R) (r : R), r ∉ A → price (insert r A) ≤ C → price A + ε ≤ price (insert r A)

/-- (R3) Persistence. No operation removes a record. -/
def Persistence (op : S → S → Prop) (held : S → Finset R) : Prop := ∀ x y, op x y → held x ⊆ held y

/-- (R4) Return. An operation that makes no record has a way back. -/
def Return (op : S → S → Prop) (held : S → Finset R) : Prop :=
  ∀ x y, op x y → held y = held x → Reached op y x

end Records

/-! ## Group 2. Comparison

`V` is the real vector space of formal sums of preparations, `s` compares two of them, and `A` is the
real algebra that the operations generate. -/

section Comparison
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- (C1) Comparison. It is the same from either side, and nothing compares negatively with itself.
That it is linear in each argument is part of the type of `s`. -/
def Comparison (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop := (∀ x y, s x y = s y x) ∧ ∀ w, 0 ≤ s w w

/-- (C2) Finiteness. There are finitely many members of `V` such that everything compares like some
combination of them. -/
def Finiteness (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∃ t : Finset V, ∀ w, ∃ v ∈ Submodule.span ℝ (t : Set V), ∀ y, s w y = s v y

/-- (C3) Adjoints. Every operator of the algebra has an adjoint in the algebra. -/
def Adjoints (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : Subalgebra ℝ (V →ₗ[ℝ] V)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ A, ∀ x y, s (a x) y = s x (b y)

/-- (C4) Quarter turn. One operator of the algebra commutes with all others and has the square `-1`,
as far as comparisons show. -/
def HasQuarterTurn (s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : Subalgebra ℝ (V →ₗ[ℝ] V)) : Prop :=
  ∃ J ∈ A, (∀ x y, s (J (J x)) y = -s x y) ∧ ∀ a ∈ A, ∀ x y, s (J (a x)) y = s (a (J x)) y

end Comparison

/-! ## Group 3. Answers

The system is now given by an algebra `B` of complex matrices. `O` is the set of available answers,
all of which are effects of `B`. -/

section Answers
variable {n : ℕ}

/-- An effect: a member of `B` between nothing and the sure answer. -/
def IsEffect (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  E ∈ B ∧ E.PosSemidef ∧ (1 - E).PosSemidef

/-- (E1) Negations. The sure answer is available, and with each answer its negation. -/
def Negations (O : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop := 1 ∈ O ∧ ∀ E ∈ O, 1 - E ∈ O

/-- (E2) Parts. With each answer every part of it is available. -/
def Parts (O : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ E ∈ O, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r • E ∈ O

/-- (E3) Sums. If the sum of two answers does not exceed the sure answer, it is available. -/
def Sums (O : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ E ∈ O, ∀ F ∈ O, (1 - (E + F)).PosSemidef → E + F ∈ O

/-- (E4) Enough answers. Every self-adjoint member of `B` is a combination of available answers. -/
def Enough (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (O : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ H ∈ B, Hᴴ = H → H ∈ Submodule.span ℝ O

end Answers

/-! ## Group 4. Chances

There are two ways, and one of them is enough: (P1) alone, or (P2) with (P3). -/

section Chances
variable {n : ℕ}

/-- (P1) Additive chances. They are not negative, the sure answer has the chance one, and the chance
of a sum of answers is the sum of their chances. -/
def Additive (B : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)) (p : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  (∀ E, IsEffect B E → 0 ≤ p E) ∧ p 1 = 1 ∧
    ∀ E F, IsEffect B E → IsEffect B F → IsEffect B (E + F) → p (E + F) = p E + p F

/-- A rule gives chances to the answers of every question. A question is a list of answers, and each
answer enters by its amplitude. -/
structure Rule where
  /-- the chance of each answer -/
  chance : ∀ {n : ℕ}, (Fin n → ℂ) → Fin n → ℝ
  /-- no chance is negative -/
  nonneg : ∀ {n : ℕ} (a : Fin n → ℂ) (i : Fin n), 0 ≤ chance a i
  /-- the chances add to one -/
  whole : ∀ {n : ℕ} (a : Fin n → ℂ), ∑ i, normSq (a i) ≠ 0 → ∑ i, chance a i = 1

/-- (P2) Names. If the answers are listed in another order, each keeps its chance. -/
def Names (P : Rule) : Prop :=
  ∀ {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (k : Fin n), P.chance (fun x => a (e x)) k = P.chance a (e k)

/-- (P3) Division, for questions with at most `M` answers after the division. Each answer `i` is
divided into `m i` pieces, which take its place in the list. If the pieces together leave as much as
the answer did, its chance is the sum of theirs. (`finSigmaFinEquiv ⟨i, k⟩` is the place of the `k`th
piece of the `i`th answer.) -/
def Division (M : ℕ) (P : Rule) : Prop :=
  ∀ {n : ℕ} (m : Fin n → ℕ) (a : Fin n → ℂ) (b : Fin (∑ i, m i) → ℂ), ∑ i, m i ≤ M →
    (∀ i, ∑ k, normSq (b (finSigmaFinEquiv ⟨i, k⟩)) = normSq (a i)) →
      ∀ i, P.chance a i = ∑ k, P.chance b (finSigmaFinEquiv ⟨i, k⟩)

end Chances

/-! ## Group 5. Pairs

`Q` is the algebra of the pair, and `A₁` and `A₂` are those of its parts. -/

section Pairs
variable {Q : Type*} [Ring Q] [Algebra ℝ Q]

/-- (D1) The operators of one part commute with those of the other. -/
def PartsCommute (A₁ A₂ : Subalgebra ℝ Q) : Prop := ∀ a ∈ A₁, ∀ b ∈ A₂, a * b = b * a

/-- (D2) One quarter turn serves both parts and the pair. -/
def OneTurn (A₁ A₂ : Subalgebra ℝ Q) : Prop :=
  ∃ J ∈ A₁, J ∈ A₂ ∧ J * J = -1 ∧ ∀ c : Q, J * c = c * J

/-- (D3) The parts generate the pair. -/
def MakeThePair (A₁ A₂ : Subalgebra ℝ Q) : Prop := A₁ ⊔ A₂ = ⊤

end Pairs

/-! ## Group 6. Copies -/

section Copies
variable {n m : ℕ}

/-- What is done to a system, with a copy beside it that is left alone. The first index is that of
the copy. -/
def withCopy (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  fun p q => Φ (fun k l => X (p.1, k) (q.1, l)) p.2 q.2

/-- (K) Copies. No negative chance arises beside an untouched copy. -/
def Copies (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ X, X.PosSemidef → (withCopy Φ X).PosSemidef

end Copies

end Paper13
