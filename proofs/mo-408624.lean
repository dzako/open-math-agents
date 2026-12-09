import OMAStatements.S_mo_408624
import Mathlib
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar μ
  have hg : Measurable (fun x => ENNReal.ofReal (Real.exp (carrier x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  have htilt : Measurable (OMA.S_mo_408624.tilt theta psi) := by
    unfold OMA.S_mo_408624.tilt
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)).sub_const _))
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [μ]
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · ext S hS
    simp only [μ]
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS,
      setLIntegral_map hS htilt hstat,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hg
        (g := fun x => OMA.S_mo_408624.tilt theta psi (stat x)) (htilt.comp hstat) (hstat hS)]
    congr 1
    funext x
    simp only [Pi.mul_apply, Function.comp_apply, OMA.S_mo_408624.tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
