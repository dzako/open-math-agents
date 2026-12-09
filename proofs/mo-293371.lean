import OMAStatements.S_mo_293371
import Mathlib

open Filter Topology

namespace OMA.Aux293371

lemma sqrt2_bounds : Real.sqrt 2 ^ 2 = 2 ∧ 0 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

lemma f_ge (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ OMA.S_mo_293371.f y := by
  obtain ⟨hs2, hs0, hs32⟩ := sqrt2_bounds
  unfold OMA.S_mo_293371.f
  split_ifs with h
  · exact Real.sqrt_le_sqrt h
  · have h2 : 0 < 2 - y := by linarith
    rw [le_div_iff₀ h2]
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hy 2) hs0.le]

lemma x_ge : ∀ n : ℕ, Real.sqrt 2 ≤ OMA.S_mo_293371.x n := by
  intro n
  induction n with
  | zero =>
    obtain ⟨hs2, hs0, hs32⟩ := sqrt2_bounds
    show Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2
    have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    linarith
  | succ n ih =>
    have : OMA.S_mo_293371.x (n + 1) = OMA.S_mo_293371.f (OMA.S_mo_293371.x n) := by
      unfold OMA.S_mo_293371.x
      rw [Function.iterate_succ_apply']
    rw [this]
    exact f_ge _ ih

end OMA.Aux293371

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  obtain ⟨hs2, hs0, hs32⟩ := OMA.Aux293371.sqrt2_bounds
  refine ⟨fun n _ => OMA.Aux293371.x_ge n, ?_, ?_⟩
  · have := OMA.Aux293371.x_ge 11
    linarith
  · intro h
    have := ge_of_tendsto' h OMA.Aux293371.x_ge
    linarith
