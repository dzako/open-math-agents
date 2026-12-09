import OMAStatements.S_mo_258975
import Mathlib

open scoped ContDiff

open OMA.S_mo_258975 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258975.main) := by
  rintro ⟨C, h1, h2⟩
  have hd : ∀ p : E, fderiv ℝ (fun p : E => (1 - 2 : ℝ) * p.1) p =
      (1 - 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := fun p =>
    (hasFDerivAt_fst.const_mul (1 - 2 : ℝ)).fderiv
  have h0 : ∀ p : E, fderiv ℝ (fun _ : E => (0 : ℝ)) p = 0 := fun p =>
    (hasFDerivAt_const (0 : ℝ) p).fderiv
  have hc : cohom 1 2 := by
    refine ⟨fun _ => 0, fun p => (1 - 2 : ℝ) * p.1, contDiff_const,
      contDiff_const.mul contDiff_fst, fun p u v => ?_⟩
    simp only [area, hd, h0, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  obtain ⟨T, hT⟩ := h2 1 2 one_ne_zero two_ne_zero hc
  let f : A := ⟨Prod.fst, contDiff_fst⟩
  let g : A := ⟨Prod.snd, contDiff_snd⟩
  have hfg : prod f g = prod g f := Subtype.ext (funext fun x => mul_comm _ _)
  have hpo : ∀ c : ℝ, poisson c f g (0, 0) = 1 / c := by
    intro c
    simp [poisson, f, g, fderiv_fst, fderiv_snd]
  have e1 := h1 1 one_ne_zero f g (0, 0)
  have e2 := h1 2 two_ne_zero f g (0, 0)
  rw [hpo] at e1 e2
  have t1 := hT f g (0, 0)
  have t2 := hT g f (0, 0)
  rw [hfg] at t1
  simp only [f, g] at t1 t2
  norm_num at t1 t2 e1 e2
  linarith
