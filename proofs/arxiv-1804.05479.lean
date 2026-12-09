import OMAStatements.S_arxiv_1804_05479
import Mathlib

namespace OMA.P_arxiv_1804_05479

open OMA.S_arxiv_1804_05479

theorem er_neg (r u v : ℝ) (hr : r ≠ 0) (h : u ≠ v) :
    exitRatio (-r) u v = -1 - exitRatio r u v := by
  unfold exitRatio
  have e1 : Real.exp (-2 * -r * u) = (Real.exp (-2 * r * u))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have e2 : Real.exp (-2 * -r * v) = (Real.exp (-2 * r * v))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [e1, e2]
  have hA : Real.exp (-2 * r * u) ≠ 0 := Real.exp_ne_zero _
  have hB : Real.exp (-2 * r * v) ≠ 0 := Real.exp_ne_zero _
  have hne : Real.exp (-2 * r * v) - Real.exp (-2 * r * u) ≠ 0 := by
    intro hc
    have h1 : Real.exp (-2 * r * v) = Real.exp (-2 * r * u) := by linarith
    have h2 := Real.exp_injective h1
    have h3 : r * (u - v) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hr h4
    · exact h (by linarith)
  have hne2 : (Real.exp (-2 * r * v))⁻¹ - (Real.exp (-2 * r * u))⁻¹ ≠ 0 := by
    rw [inv_sub_inv hB hA]
    exact div_ne_zero (fun hc => hne (by linarith)) (mul_ne_zero hB hA)
  generalize Real.exp (-2 * r * u) = A at hA hne hne2 ⊢
  generalize Real.exp (-2 * r * v) = B at hB hne hne2 ⊢
  have hne3 : A - B ≠ 0 := fun hc => hne (by linarith)
  rw [inv_sub_inv hB hA, div_div_eq_mul_div]
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hr : drift / variance ≠ 0 := div_ne_zero hd hv.ne'
  have hneg : -drift / variance = -(drift / variance) := neg_div _ _
  have hab : a ≠ b := by intro h; linarith
  have hxb : x ≠ b := by intro h; linarith
  have hax : a ≠ x := by intro h; linarith
  constructor
  · unfold upperMean
    rw [hneg, er_neg _ _ _ hr hab, er_neg _ _ _ hr hxb]
    field_simp
    ring
  · unfold lowerMean
    rw [hneg, er_neg _ _ _ hr hab, er_neg _ _ _ hr hax]
    field_simp
    ring

end OMA.P_arxiv_1804_05479

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main :=
  OMA.P_arxiv_1804_05479.solution_main
