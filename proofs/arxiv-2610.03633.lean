import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

namespace Arxiv261003633Aux

theorem divide {μ t A x : ℝ} (hμ : 0 < μ) (ht : 0 < t) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (h : μ * x ^ 2 ≤ t * A * x) : x ≤ t * A / μ := by
  rw [le_div_iff₀ hμ]
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · have : μ * x * x ≤ t * A * x := by nlinarith
    have := le_of_mul_le_mul_right this hpos
    linarith

end Arxiv261003633Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt hy₀ hyt a a' ha ha'
  have hg : ∀ b, gy (yt b) = -(t • b) := fun b => eq_neg_of_add_eq_zero_left (hyt b)
  have key : ∀ b b' : Y, ‖yt b - yt b'‖ ≤ t * ‖b - b'‖ / μ := by
    intro b b'
    apply Arxiv261003633Aux.divide hμ ht (norm_nonneg _) (norm_nonneg _)
    have h1 := hmono (yt b) (yt b')
    have h2 : gy (yt b) - gy (yt b') = -(t • (b - b')) := by
      rw [hg, hg, smul_sub]; abel
    rw [h2, inner_neg_left, real_inner_smul_left] at h1
    have h3 := real_inner_le_norm (b - b') (yt b - yt b')
    have h4 := abs_real_inner_le_norm (b - b') (yt b - yt b')
    have h5 := neg_abs_le (⟪b - b', yt b - yt b'⟫_ℝ)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · apply Arxiv261003633Aux.divide hμ ht (by linarith [norm_nonneg a]) (norm_nonneg _)
    have h1 := hmono (yt a) y₀
    rw [hg, hy₀, sub_zero, inner_neg_left, real_inner_smul_left] at h1
    have h4 := abs_real_inner_le_norm a (yt a - y₀)
    have h5 := neg_abs_le (⟪a, yt a - y₀⟫_ℝ)
    have h6 := mul_le_mul_of_nonneg_right ha (norm_nonneg (yt a - y₀))
    nlinarith
  · have := key a a'
    calc ‖yt a - yt a'‖ ≤ t * ‖a - a'‖ / μ := this
      _ = t / μ * ‖a - a'‖ := by ring
  · simp only
    have e : fx + t⁻¹ • (gx (yt a) - gx y₀) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
        t⁻¹ • (gx (yt a) - gx (yt a')) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]; congr 1; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    have h1 := hL.norm_sub_le (yt a) (yt a')
    have h2 := key a a'
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
      _ ≤ t⁻¹ * ((L : ℝ) * (t * ‖a - a'‖ / μ)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 ht.le)
          exact mul_le_mul_of_nonneg_left h2 L.coe_nonneg
      _ = (L : ℝ) / μ * ‖a - a'‖ := by field_simp
