import OMAStatements.S_mo_237098
import Mathlib

/-!
The identity is `ring`. With t = n + 3, clearing the positive denominators turns
1 < ratio n and ratio n < ratio (n + 1) into polynomial inequalities (nlinarith).
A strictly monotone map is injective, so its range is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hlt : ∀ n, OMA.S_mo_237098.ratio n < OMA.S_mo_237098.ratio (n + 1) := by
    intro n
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    simp only [OMA.S_mo_237098.ratio]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hm : StrictMono OMA.S_mo_237098.ratio := strictMono_nat_of_lt_succ hlt
  refine ⟨fun t => by ring, fun n => ?_, hm, Set.infinite_range_of_injective hm.injective⟩
  have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  rw [OMA.S_mo_237098.ratio, one_lt_div (by positivity)]
  nlinarith
