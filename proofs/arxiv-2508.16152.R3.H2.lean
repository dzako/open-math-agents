import OMAReductions.R_arxiv_2508_16152_R3

open OMA.R_arxiv_2508_16152_R3

theorem OMA.solution : OMA.R_arxiv_2508_16152_R3.H2 := by
  intro x s hs small sx
  let u := Real.exp x
  have us : 1 + s ≤ u := by linarith [Real.add_one_le_exp x]
  have hu : 1 ≤ u := by linarith
  have hi : 1 ≤ u ^ 2 := by nlinarith
  have lo : s * u ≤ 2 * (u - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hu)]
  have pad : s * u ^ 2 ≤ 2 * (u ^ 2 - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ u by linarith)]
  have a := pow_le_pow_left₀ (show 0 ≤ s * u ^ 2 by positivity) pad 2
  have b : 1 ≤ u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  change s ^ 2 / 192 ≤ (u ^ 2 - 1) ^ 2 / (24 * (1 + u ^ 4))
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg s)]
