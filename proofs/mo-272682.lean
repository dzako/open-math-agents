import OMAStatements.S_mo_272682
import Mathlib

/-!
Each `B i r` (for `r ∈ [0,1]`) has a centered Gaussian law, so it is in `L²` with mean zero.
Linearity of the integral gives the mean, bilinearity of the covariance gives the covariance
formula, and independence of the pairs kills the off-diagonal covariances.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hL2 : ∀ i r, r ∈ Set.Icc (0 : ℝ) 1 → MeasureTheory.MemLp (B i r) 2 P := by
    intro i r hr
    have h : MeasureTheory.MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]
      exact ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)
    exact h.comp_of_map (hmeas i r).aemeasurable
  have hmean : ∀ i r, r ∈ Set.Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    calc ∫ ω, B i r ω ∂P = ∫ x, x ∂(P.map (B i r)) :=
          (MeasureTheory.integral_map (μ := P) (f := fun x : ℝ => x) (hmeas i r).aemeasurable
            measurable_id'.aestronglyMeasurable).symm
      _ = 0 := by rw [hmarg i r hr, ProbabilityTheory.integral_id_gaussianReal]
  have h2 : ProbabilityTheory.covariance (fun ω => ∑ i, w i s * B i s ω)
      (fun ω => ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * ProbabilityTheory.covariance (B i s) (B j t) P := by
    rw [ProbabilityTheory.covariance_fun_sum_fun_sum (fun i => (hL2 i s hs).const_mul (w i s))
      (fun j => (hL2 j t ht).const_mul (w j t))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    ring
  intro X
  refine ⟨?_, h2, ?_⟩
  · show ∫ ω, ∑ i, w i s * B i s ω ∂P = 0
    rw [MeasureTheory.integral_finsetSum _
      (fun i _ => ((hL2 i s hs).integrable one_le_two).const_mul (w i s))]
    simp only [MeasureTheory.integral_const_mul, hmean _ _ hs, mul_zero, Finset.sum_const_zero]
  · intro hind hdiag
    have hoff : ∀ i j, i ≠ j → ProbabilityTheory.covariance (B i s) (B j t) P = 0 := by
      intro i j hij
      have h1 := (hind.indepFun hij).comp measurable_fst measurable_snd
      exact h1.covariance_eq_zero (hL2 i s hs) (hL2 j t ht)
    show ProbabilityTheory.covariance (fun ω => ∑ i, w i s * B i s ω)
      (fun ω => ∑ i, w i t * B i t ω) P = (min s t - s * t) * ∑ i, w i s * w i t
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hoff i j hji.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), hdiag i]
    ring
