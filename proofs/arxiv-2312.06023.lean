import OMAStatements.S_arxiv_2312_06023
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B hc hskew hlow x k i j hk
  rcases hk with hk | hk
  · exact hlow x k i j hk
  · have hneg := hlow x (-k) j i (by omega)
    have hentry : ∀ θ, B x θ i j = -(starRingEnd ℂ) (B x θ j i) := by
      intro θ
      have h := congrFun (congrFun (hskew x θ) j) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      have h2 := congrArg (starRingEnd ℂ) h
      rw [map_neg] at h2
      have h3 : (starRingEnd ℂ) (star (B x θ i j)) = B x θ i j := by
        rw [← Complex.star_def, star_star]
      rw [h3] at h2
      exact h2
    have e : OMA.S_arxiv_2312_06023.coefficient B x k i j =
        -(starRingEnd ℂ) (OMA.S_arxiv_2312_06023.coefficient B x (-k) j i) := by
      unfold OMA.S_arxiv_2312_06023.coefficient fourierCoeff
      simp_rw [hentry]
      rw [← integral_conj, ← integral_neg]
      congr 1
      ext t
      simp only [smul_eq_mul, neg_neg, map_mul, map_neg, fourier_neg]
      ring
    rw [e, hneg, map_zero, neg_zero]
