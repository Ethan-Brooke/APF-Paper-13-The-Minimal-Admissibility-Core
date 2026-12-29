/-
Theorem 2, a second example for persistence (R3). It shows that persistence is needed for the bound on the steps
that cannot be undone. One mark is made and removed again, for ever, and each time a new condition is reached.
The price never exceeds that of one record, the least cost and the return hold, and no step can be undone.
-/
import EachIsNeeded

set_option autoImplicit false
namespace Paper13
open Finset

/-- the mark is there in every second condition -/
def everySecond (k : ℕ) : Finset ℕ := if k % 2 = 1 then {0} else ∅

/-- **Persistence is needed for the bound.** The budget is 1, the least cost is 1, and an operation that
leaves the records unchanged has a way back. An operation removes a record, and none of the infinitely many steps can
be undone. -/
theorem without_persistence_no_bound : Budget count everySecond 1 ∧ LeastCost count 1 1 ∧
    (¬ Persistence next everySecond) ∧ Return next everySecond ∧ ∀ x, ¬ Reached next (x + 1) x := by
  refine ⟨fun x => ?_, count_floor 1, fun k => ?_, fun x y s h => ?_, no_way_back⟩
  · unfold everySecond; split_ifs <;> simp [count]
  · have := k 1 2 rfl; simp [everySecond] at this
  · rw [s] at h; exfalso; unfold everySecond at h
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · rw [if_pos (by omega), if_neg (by omega)] at h; simp at h
    · rw [if_neg (by omega), if_pos e] at h; exact (singleton_ne_empty 0 h.symm)

end Paper13
