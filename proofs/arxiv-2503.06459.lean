import OMAStatements.S_arxiv_2503_06459
import Mathlib

/-! Proof of arxiv-2503.06459 (Lemma C.4). Here `|log(1 - e^{-z})| = log (1 - e^{-z})⁻¹`. For `z ≥ 1`,
`1 - e^{-z} ≥ 1 - e^{-1} > e^{-1}` gives the bound `1`; for `z < 1`, `e^{-z} ≤ 1/(1+z) ≤ 1 - z/2` gives `log(2/z)`. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have he : Real.exp (-z) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hlt : 1 - Real.exp (-z) < 1 := by linarith [Real.exp_pos (-z)]
  rw [abs_of_neg (Real.log_neg hpos hlt), ← Real.log_inv]
  rcases le_or_gt 1 z with h1 | h1
  · apply le_max_of_le_left
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]; have := Real.exp_one_gt_d9; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
    rw [inv_le_comm₀ hpos (Real.exp_pos 1)]
    have h3 : (Real.exp 1)⁻¹ = Real.exp (-1) := (Real.exp_neg 1).symm
    rw [h3]; linarith
  · apply le_max_of_le_right
    apply Real.log_le_log (by positivity)
    have h1z : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have hb : Real.exp (-z) ≤ (1 + z)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1z
    have hz2 : z / 2 ≤ 1 - Real.exp (-z) := by
      have : (1 + z)⁻¹ ≤ 1 - z / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    rw [inv_le_comm₀ hpos (by positivity)]
    rw [inv_div]; exact hz2
