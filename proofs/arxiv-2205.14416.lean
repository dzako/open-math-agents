import OMAStatements.S_arxiv_2205_14416
import Mathlib

namespace OMA.S_arxiv_2205_14416

lemma solution_aux : ∀ (q : ℝ) (z w : ℂ), 0 < q → 0 ≤ z.re → 0 ≤ w.re → ‖z - w‖ ≤ q →
    (1 / ((q : ℂ) + z)).re ≤ 8 * (1 / ((q : ℂ) + w)).re := by
  intro q z w hq hz hw hzw
  have hsq : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ q ^ 2 := by
    have h1 : ‖z - w‖ ^ 2 ≤ q ^ 2 := by nlinarith [norm_nonneg (z - w)]
    have h2 : ‖z - w‖ ^ 2 = Complex.normSq (z - w) := Complex.sq_norm (z - w)
    rw [h2, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im] at h1
    linarith
  have hre_diff : (z.re - w.re) ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg (z.im - w.im)]
  have him_diff : (z.im - w.im) ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg (z.re - w.re)]
  have h1 : w.re - z.re ≤ q := by nlinarith
  have h2 : z.re - w.re ≤ q := by nlinarith
  set x : ℝ := q + z.re
  set y : ℝ := q + w.re
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hdz_pos : 0 < x ^ 2 + z.im ^ 2 := by positivity
  have hdw_pos : 0 < y ^ 2 + w.im ^ 2 := by positivity
  have hre_z : (1 / ((q : ℂ) + z)).re = x / (x ^ 2 + z.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, x]
    ring
  have hre_w : (1 / ((q : ℂ) + w)).re = y / (y ^ 2 + w.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, y]
    ring
  rw [hre_z, hre_w, mul_div_assoc', div_le_div_iff₀ hdz_pos hdw_pos]
  have hy_le : y ≤ 2 * x := by linarith
  have hx_le : x ≤ 2 * y := by linarith
  have hxy2 : x * y ^ 2 ≤ 2 * y * x ^ 2 := by nlinarith [mul_pos hx_pos hy_pos]
  have hwim2 : w.im ^ 2 ≤ 2 * z.im ^ 2 + 2 * x ^ 2 := by
    have hq2 : q ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (w.im - 2 * z.im)]
  have hxwim2 : x * w.im ^ 2 ≤ 2 * y * (2 * z.im ^ 2 + 2 * x ^ 2) := by
    nlinarith [sq_nonneg w.im]
  nlinarith [sq_nonneg z.im]

end OMA.S_arxiv_2205_14416

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := OMA.S_arxiv_2205_14416.solution_aux
