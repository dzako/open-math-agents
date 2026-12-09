import OMAStatements.S_mo_396068
import Mathlib

/-!
Each term satisfies |a i j * X i| ≤ |a i j|, so the series of norms is summable by comparison,
and |∑' a X| ≤ ∑' |a X| ≤ ∑' |a| ≤ C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hb : ∀ i, ‖a i j * X i‖ ≤ |a i j| := fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have hn : Summable fun i => ‖a i j * X i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hs j)
  calc |∑' i, a i j * X i| = ‖∑' i, a i j * X i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖a i j * X i‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i, |a i j| := hn.tsum_le_tsum hb (hs j)
    _ ≤ C := hC j
