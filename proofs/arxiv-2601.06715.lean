import OMAStatements.S_arxiv_2601_06715
import Mathlib
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x
  intro p estimate
  set N := OMA.S_arxiv_2601_06715.gaussianNormalizer d t with hNdef
  have hN : 0 < N := Real.rpow_pos_of_pos (by positivity) _
  set f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => OMA.S_arxiv_2601_06715.gaussianKernel d t (y - x) with hfdef
  have hf0 : ∀ y, 0 ≤ f y := fun y => div_nonneg (Real.exp_pos _).le hN.le
  have hf1 : ∀ y, f y ≤ 1 / N := by
    intro y
    apply div_le_div_of_nonneg_right _ hN.le
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg ‖y - x‖]
    · linarith
  have hfm : Measurable f := by
    rw [hfdef]
    unfold OMA.S_arxiv_2601_06715.gaussianKernel
    fun_prop
  have hfb : ∀ᵐ y ∂μ, f y ∈ Set.Icc (0 : ℝ) (1 / N) := ae_of_all _ fun y => ⟨hf0 y, hf1 y⟩
  have hfL2 : MemLp f 2 μ := memLp_of_bounded hfb hfm.aestronglyMeasurable 2
  have hp : p = ∫ y, f y ∂μ := rfl
  have hp0 : 0 ≤ p := integral_nonneg hf0
  have hvar : Var[f; μ] ≤ p / N := by
    have h := variance_le_sub_mul_sub hfb hfm.aemeasurable
    rw [← hp] at h
    calc Var[f; μ] ≤ (1 / N - p) * (p - 0) := h
      _ ≤ p / N := by
        rw [sub_zero, sub_mul, div_mul_eq_mul_div, one_mul]
        nlinarith [sq_nonneg p]
  set ν := Measure.pi fun _ : Fin n => μ with hν
  set S : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := ∑ i, fun s => f (s i) with hS
  have hSapp : ∀ s, S s = ∑ i, f (s i) := fun s => by simp [hS, Finset.sum_apply]
  have hVS : Var[S; ν] = n * Var[f; μ] := by
    rw [hS, hν, variance_sum_pi (fun _ => hfL2)]
    simp
  have hint : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) => f (s i)) ν :=
    fun i => (hfL2.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
  have hEi : ∀ i : Fin n, ∫ s, f (s i) ∂ν = p := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => μ) i
    rw [hp, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    rw [hmp.map_eq]; exact hfm.aestronglyMeasurable
  have hES : ∫ s, S s ∂ν = n * p := by
    simp_rw [hSapp]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp [hEi]
  have hSm : AEMeasurable S ν := by
    rw [hS]
    exact Finset.aemeasurable_sum _ (fun i _ =>
      (hfm.comp (measurable_pi_apply i)).aemeasurable)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (∫ s, (estimate s - p) ^ 2 ∂ν) = ((n : ℝ)⁻¹) ^ 2 * Var[S; ν] := by
    rw [variance_eq_integral hSm, hES, ← integral_const_mul]
    congr 1
    funext s
    rw [hSapp]
    show ((n : ℝ)⁻¹ * ∑ i, f (s i) - p) ^ 2 = _
    field_simp
  rw [key, hVS]
  rw [show ((n : ℝ)⁻¹) ^ 2 * (n * Var[f; μ]) = Var[f; μ] / n by field_simp]
  rw [div_le_div_iff₀ hnpos (by positivity)]
  have := mul_le_mul_of_nonneg_right hvar hnpos.le
  calc Var[f; μ] * (n * N) = (Var[f; μ] * n) * N := by ring
    _ ≤ (p / N * n) * N := by
        apply mul_le_mul_of_nonneg_right _ hN.le
        exact this
    _ = p * n := by field_simp
