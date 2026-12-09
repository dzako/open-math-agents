import OMAStatements.S_arxiv_1801_07206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L hL lam k w q D E α hEc hD hineq
  have part1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h := hineq t ht
    have hi := abs_real_inner_le_norm k (w t)
    have hs2 : (inner ℝ k (w t)) ^ 2 ≤ (‖k‖ * ‖w t‖) ^ 2 :=
      sq_le_sq' (abs_le.1 hi).1 (abs_le.1 hi).2
    have hq : -(q t) ^ 2 / 2 + q t * inner ℝ k (w t) ≤ (inner ℝ k (w t)) ^ 2 / 2 := by
      nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
    have hE : E t = ‖w t‖ ^ 2 := rfl
    have hα : α = lam - ‖k‖ ^ 2 / 2 := rfl
    rw [hE, hα]
    rw [hE] at h
    rw [mul_pow] at hs2
    nlinarith
  refine ⟨part1, ?_⟩
  let g : ℝ → ℝ := fun t => E t * Real.exp (2 * α * t)
  have hexp : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (2 * α * x)) (Real.exp (2 * α * t) * (2 * α)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 * α)).exp
    simpa using this
  have hg : ∀ t > 0, HasDerivAt g (D t * Real.exp (2 * α * t) + E t * (Real.exp (2 * α * t) * (2 * α))) t :=
    fun t ht => (hD t ht).mul (hexp t)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hEc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Ici]
      intro t ht
      exact (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hg t ht).deriv]
      have h1 := part1 t ht
      have h2 := Real.exp_pos (2 * α * t)
      nlinarith
  intro t ht
  have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at h1
  have h3 : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h4 := Real.exp_pos (-2 * α * t)
  have h5 := Real.exp_pos (2 * α * t)
  calc E t = E t * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) := by gcongr
