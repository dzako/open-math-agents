import OMAStatements.S_arxiv_1903_05527
import Mathlib

open MeasureTheory Set

open MeasureTheory Set

namespace OMA.P_arxiv_1903_05527

theorem pos_pt (u v t : ℝ) (ht : 0 < t) :
    0 < t ^ u * Real.exp (-((t + v) ^ 2) / 2) :=
  mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _)

theorem integ (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => x ^ u * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ ?_
    · exact Real.continuousAt_rpow_const _ _ (Or.inl ht'.ne')
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-((t + v) ^ 2) / 2)).continuousAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (pos_pt u v t ht')]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht' u).le
    apply Real.exp_le_exp.2
    nlinarith

theorem solution_main : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  refine ⟨integ u v hu hv, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integ u v hu hv)]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Ioi 0 := by
      intro t ht
      exact ⟨(pos_pt u v t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    exact (pos_pt u v t ht).le

end OMA.P_arxiv_1903_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main :=
  OMA.P_arxiv_1903_05527.solution_main
