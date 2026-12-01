import OMAStatements.S_mo_431922

namespace OMA.DensityIteration
open OMA.S_mo_431922 Set MeasureTheory Filter
open scoped Topology

private theorem mean_zero {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) : mean f = 0 := by
  have flip := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) (fun x => x*f x)
  simp only [neg_neg,he,neg_mul,intervalIntegral.integral_neg] at flip
  unfold mean
  linarith

private noncomputable def flat (_ : ℝ) : ℝ := 1/2
private theorem flat_density : Density flat := by
  exact ⟨by intros; norm_num [flat],continuous_const.intervalIntegrable _ _,
    by norm_num [flat,intervalIntegral.integral_const]⟩

private theorem flat_means (β : ℝ) : mean (step β flat) = mean flat := by
  have hf : mean flat = 0 := mean_zero (fun _ => rfl)
  rw [hf]
  apply mean_zero
  intro x
  simp [step,hf,min_comm (-x) x,max_comm (-x) x,flat]

private noncomputable def bump (x : ℝ) := max 0 (1/4 - |x-1/2|)
private theorem bump_cont : Continuous bump := by unfold bump; fun_prop
private noncomputable def mass := ∫ x in (-1:ℝ)..1, bump x
private theorem mass_pos : 0 < mass := by
  have hinner : 0 < ∫ x in (3/8:ℝ)..(5/8:ℝ), bump x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (bump_cont.intervalIntegrable _ _)
    · intro x hx
      apply lt_max_of_lt_right
      obtain ⟨hl,hr⟩ := hx
      rw [sub_pos, abs_lt]
      constructor <;> linarith
    · norm_num
  exact hinner.trans_le (intervalIntegral.integral_mono_interval (by norm_num) (by norm_num)
    (by norm_num) (Filter.Eventually.of_forall (fun x => le_max_left 0 _))
    (bump_cont.intervalIntegrable (-1) 1))

private noncomputable def initial (x : ℝ) := mass⁻¹ * bump x
private theorem initial_density : Density initial := by
  refine ⟨fun x _ => mul_nonneg (inv_nonneg.mpr mass_pos.le) (le_max_left _ _),
    (continuous_const.mul bump_cont).intervalIntegrable _ _,?_⟩
  change (∫ x in (-1:ℝ)..1, mass⁻¹ * bump x) = 1
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

private noncomputable def probe (x : ℝ) := max 0 (|x-1/2| - 1/4)
private theorem probe_cont : Continuous probe := by unfold probe; fun_prop

private theorem product_zero (β : ℝ) (n : ℕ) (x : ℝ) :
    probe x * (step β)^[n] initial x = 0 := by
  by_cases hx : |x-1/2| ≤ 1/4
  · rw [probe,max_eq_left (sub_nonpos.mpr hx),zero_mul]
  · have hzero : initial x = 0 := by
      rw [initial,bump,max_eq_left (sub_nonpos.mpr (le_of_not_ge hx)),mul_zero]
    have hn : (step β)^[n] initial x = 0 := by
      induction n with
      | zero => exact hzero
      | succ n ih => simp only [Function.iterate_succ_apply',step,ih,mul_zero]
    rw [hn,mul_zero]

private theorem no_limit (β a : ℝ) (ha : 0 < probe a) : ¬ WeakLimit β initial a := by
  intro h
  have lim := h probe probe_cont.continuousOn
  simp only [product_zero,intervalIntegral.integral_zero] at lim
  exact ha.ne' (tendsto_nhds_unique lim tendsto_const_nhds)

end OMA.DensityIteration

open OMA.S_mo_431922 OMA.DensityIteration in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  rintro (h|h|h|h)
  · have bad := h (1/2) (by norm_num) (by norm_num) flat flat_density
    exact (flat_means _).not_lt bad
  · have bad := h 2 (by norm_num) flat flat_density
    exact (flat_means _).not_gt bad
  · exact no_limit (1/2) 0 (by norm_num [probe]) (h _ (by norm_num) (by norm_num) _ initial_density)
  · exact no_limit 2 1 (by norm_num [probe]) (h _ (by norm_num) _ initial_density)
