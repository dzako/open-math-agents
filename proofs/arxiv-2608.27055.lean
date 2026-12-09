import OMAStatements.S_arxiv_2608_27055
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have ha : ⟪P x, P x⟫_ℝ = ⟪x, P x⟫_ℝ := by rw [hP, hPP]
  have hb : ⟪Q x, Q x⟫_ℝ = ⟪x, Q x⟫_ℝ := by rw [hQ, hQQ]
  have hc : ⟪P x, Q x⟫_ℝ = ⟪x, Q x⟫_ℝ := by rw [hP, hPQ]
  have hd : ⟪Q x, P x⟫_ℝ = ⟪x, Q x⟫_ℝ := by rw [hQ, hQP]
  have he : ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by rw [← hP, hPP]
  have hf : ⟪P x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ, hQP]
  have hg : ⟪Q x, P y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hP, hPQ]
  have hh : ⟪Q x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ, hQQ]
  have c1 : ⟪y, P x⟫_ℝ = ⟪P x, y⟫_ℝ := real_inner_comm _ _
  have c2 : ⟪y, Q x⟫_ℝ = ⟪Q x, y⟫_ℝ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]
  rw [ha, hb, hc, hd, he, hf, hg, hh, c1, c2]
  ring
