import OMAStatements.S_arxiv_1809_06451

open OMA.S_arxiv_1809_06451

private lemma denom_pos (q k : ℝ) (hq : 3 ≤ q) (hk : q ≤ k) :
    0 < k ^ 2 - 2 * k + q - 1 := by
  nlinarith

private lemma target_eq (q k : ℝ) (hq : 3 ≤ q) (hk : q ≤ k) :
    target q k = ((q - 1) / q) * (k ^ 2 / (k ^ 2 - 2 * k + q - 1)) := by
  unfold target
  have hq0 : q ≠ 0 := by linarith
  have hk0 : k ≠ 0 := by linarith
  have hd : k ^ 2 - 2 * k + q - 1 ≠ 0 := ne_of_gt (denom_pos q k hq hk)
  have hd' : k - (k - q + 1) / k - 1 ≠ 0 := by
    have heq : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
      field_simp
      ring
    rw [heq]
    exact div_ne_zero hd hk0
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqden : (q : ℝ) ^ 2 - q - 1 ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    change (q : ℝ) ≤ a at ha
    change (q : ℝ) ≤ b at hb
    rw [target_eq q a hqR ha, target_eq q b hqR hb]
    have hcoeff : 0 < ((q : ℝ) - 1) / q := div_pos (by linarith) (by linarith)
    refine mul_lt_mul_of_pos_left ?_ hcoeff
    have hda : 0 < a ^ 2 - 2 * a + q - 1 := denom_pos q a hqR ha
    have hdb : 0 < b ^ 2 - 2 * b + q - 1 := denom_pos q b hqR hb
    rw [div_lt_div_iff₀ hdb hda]
    have hpos1 : 0 < b - a := by linarith
    have hpos2 : 0 < a * (b - (q - 1)) + b * (a - (q - 1)) := by
      have ha1 : 0 < a - ((q : ℝ) - 1) := by linarith
      have hb1 : 0 < b - ((q : ℝ) - 1) := by linarith
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      positivity
    have hdiff :
        a ^ 2 * (b ^ 2 - 2 * b + q - 1) - b ^ 2 * (a ^ 2 - 2 * a + q - 1) =
          (b - a) * (a * (b - (q - 1)) + b * (a - (q - 1))) := by
      ring
    nlinarith [mul_pos hpos1 hpos2]
  · rw [target_eq q q hqR le_rfl]
    have hq1 : (q : ℝ) ^ 2 - 2 * q + q - 1 = q ^ 2 - q - 1 := by ring
    rw [hq1]
    have lhs_eq : (((q : ℝ) - 1) / q) * (q ^ 2 / (q ^ 2 - q - 1)) * (q * (q ^ 2 - q - 1)) =
        ((q : ℝ) - 1) * (q : ℝ) ^ 2 := by
      calc (((q : ℝ) - 1) / q) * (q ^ 2 / (q ^ 2 - q - 1)) * (q * (q ^ 2 - q - 1))
          = ((((q : ℝ) - 1) / q) * q) * (((q : ℝ) ^ 2 / (q ^ 2 - q - 1)) * (q ^ 2 - q - 1)) := by ring
        _ = ((q : ℝ) - 1) * (q : ℝ) ^ 2 := by rw [div_mul_cancel₀ _ hq0, div_mul_cancel₀ _ hqden]
    have rhs_eq : (1 + 1 / ((q : ℝ) ^ 2 - q - 1)) * (q * (q ^ 2 - q - 1)) =
        ((q : ℝ) - 1) * (q : ℝ) ^ 2 := by
      calc (1 + 1 / ((q : ℝ) ^ 2 - q - 1)) * (q * (q ^ 2 - q - 1))
          = (q : ℝ) * (q ^ 2 - q - 1) + q * ((1 / (q ^ 2 - q - 1)) * (q ^ 2 - q - 1)) := by ring
        _ = (q : ℝ) * (q ^ 2 - q - 1) + q * 1 := by rw [div_mul_cancel₀ _ hqden]
        _ = ((q : ℝ) - 1) * (q : ℝ) ^ 2 := by ring
    exact mul_right_cancel₀ (mul_ne_zero hq0 hqden) (lhs_eq.trans rhs_eq.symm)
