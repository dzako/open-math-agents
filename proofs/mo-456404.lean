import OMAStatements.S_mo_456404
import Mathlib

/-!
Pure unfolding: the reflection swaps and negates the two hyperbolic coordinates, so the pairing is
preserved (ring) and the map is an involution (`neg_neg`). For `v = (1, 1, 0)` the Euclidean sum
vanishes, `pairing v v = 2` and `pairing x v = x.1 + x.2.1`, which gives the reflection formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_⟩
  · show (-x.2.1) * (-y.1) + (-x.1) * (-y.2.1) + 2 * ∑ i, x.2.2 i * y.2.2 i =
      x.1 * y.2.1 + x.2.1 * y.1 + 2 * ∑ i, x.2.2 i * y.2.2 i
    ring
  · exact Prod.ext (neg_neg x.1) (Prod.ext (neg_neg x.2.1) rfl)
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · show 1 * 1 + 1 * 1 + 2 * ∑ _i : Fin k, (0:ℤ) * 0 = 2
      rw [Finset.sum_eq_zero (fun _ _ => mul_zero (0:ℤ))]
      ring
    · show -x.2.1 = x.1 - (x.1 * 1 + x.2.1 * 1 + 2 * ∑ i, x.2.2 i * 0)
      rw [Finset.sum_eq_zero (fun i _ => mul_zero (x.2.2 i))]
      ring
    · show -x.1 = x.2.1 - (x.1 * 1 + x.2.1 * 1 + 2 * ∑ i, x.2.2 i * 0)
      rw [Finset.sum_eq_zero (fun i _ => mul_zero (x.2.2 i))]
      ring
