import OMAStatements.S_mo_146477
import Mathlib

namespace OMA.S_mo_146477.Aux
open OMA.S_mo_146477

abbrev V2 := lp (fun _ : ℕ => ℝ) 2

noncomputable def e (n : ℕ) : V2 := lp.single 2 n (1 : ℝ)

noncomputable def E (n : ℕ) : V2 := ((n : ℝ) + 1) • e n - (n : ℝ) • e (n - 1)

theorem sumE (N : ℕ) : ∑ n ∈ Finset.range (N + 1), E n = ((N : ℝ) + 1) • e N := by
  induction N with
  | zero => simp [E]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [E, Nat.add_sub_cancel]
    push_cast
    module

theorem cesE (N : ℕ) : cesaroAvg E N = e N := by
  unfold cesaroAvg
  rw [sumE, smul_smul]
  have : ((N + 1 : ℝ))⁻¹ * ((N : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
  rw [this, one_smul]

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e
  rw [lp.norm_single (by norm_num)]
  simp

theorem pettis_const {Ω W : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (x : W) : HasPettisIntegral μ (fun _ => x) x := by
  refine ⟨fun φ => MeasureTheory.integrable_const _, fun A _ => ?_, fun φ => ?_⟩
  · refine ⟨(μ.real A) • x, fun φ => ?_⟩
    simp [MeasureTheory.setIntegral_const]
  · simp

theorem norm_avg (σ : Equiv.Perm ℕ) (N : ℕ) :
    ‖cesaroAvg (fun n => e (σ n)) N‖ ^ 2 = 1 / ((N : ℝ) + 1) := by
  unfold cesaroAvg
  have hS : ∑ n ∈ Finset.range (N + 1), e (σ n)
      = ∑ i ∈ (Finset.range (N + 1)).image σ, lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
    rfl
  have hn := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num)
    (fun _ => (1 : ℝ)) ((Finset.range (N + 1)).image σ)
  simp only [Finset.card_image_of_injective _ σ.injective, Finset.card_range, norm_one, ENNReal.toReal_ofNat, Real.rpow_two, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hn
  beta_reduce
  rw [norm_smul, mul_pow, hS, hn]
  simp only [Real.norm_eq_abs, abs_inv, sq_abs, Nat.cast_add, Nat.cast_one]
  have : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [abs_of_nonneg (by positivity)]

end OMA.S_mo_146477.Aux

open OMA.S_mo_146477 OMA.S_mo_146477.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146477.main) := by
  intro H
  have hsep : DualSeparatesPoints V2 := fun x y h =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 h
  have key := H Unit (MeasureTheory.Measure.dirac ()) V2 hsep (fun n _ => E n) E 0
    (fun n => pettis_const _ _) (fun N => pettis_const _ _) ?_ ?_
  · have h1 := key.norm
    have h2 : (fun N : ℕ => ‖cesaroAvg E N‖) = fun _ => 1 := by
      funext N; rw [cesE, norm_e]
    rw [h2] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    simp at this
  · intro σ
    have hf : (fun n => cesaroAvg E (σ n)) = fun n => e (σ n) := funext fun n => cesE _
    rw [hf, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h0
    simp only [Real.sqrt_zero] at h3
    refine h3.congr (fun N => ?_)
    simp only [Function.comp]
    rw [← norm_avg σ N, Real.sqrt_sq (norm_nonneg _)]
  · intro φ
    have hs : ∀ N, φ (cesaroAvg E N) = (InnerProductSpace.toDual ℝ V2).symm φ N := by
      intro N
      rw [cesE]
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := e N) (y := φ)
      rw [← this]
      unfold e
      rw [lp.inner_single_right]
      simp
    simp only [hs, map_zero]
    set y := (InnerProductSpace.toDual ℝ V2).symm φ with hy
    have hsum := (y.2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal))
    have h4 := hsum.tendsto_atTop_zero
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
    simp only [Real.sqrt_zero] at h5
    have h6 : Filter.Tendsto (fun N : ℕ => ‖(y : ∀ _ : ℕ, ℝ) N‖) Filter.atTop (nhds 0) := by
      refine h5.congr (fun N => ?_)
      simp only [Function.comp, ENNReal.toReal_ofNat, Real.rpow_two]
      exact Real.sqrt_sq (norm_nonneg _)
    exact (tendsto_zero_iff_norm_tendsto_zero.mpr h6)
