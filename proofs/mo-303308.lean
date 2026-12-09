import OMAStatements.S_mo_303308
import Mathlib

namespace H303308

open MeasureTheory Set Filter OMA.S_mo_303308
open scoped Topology

theorem free_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 < free t x y := by
  unfold free
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.mpr
  positivity

theorem hasDerivAt_free_z {t : ℝ} (ht : 0 < t) (y z : ℝ) :
    HasDerivAt (fun z => free t z y) (-(z - y) / (2 * t) * free t z y) z := by
  unfold free
  have h1 : HasDerivAt (fun z : ℝ => -(z - y) ^ 2 / (4 * t)) (-(2 * (z - y)) / (4 * t)) z := by
    have := (((hasDerivAt_id z).sub_const y).pow 2).neg.div_const (4 * t)
    refine this.congr_deriv ?_
    simp
  have h2 := (h1.exp).div_const (Real.sqrt (4 * Real.pi * t))
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem deriv_free_z {t : ℝ} (ht : 0 < t) (y : ℝ) :
    deriv (fun z => free t z y) = fun z => -(z - y) / (2 * t) * free t z y := by
  funext z; exact (hasDerivAt_free_z ht y z).deriv

theorem hasDerivAt_free_zz {t : ℝ} (ht : 0 < t) (y z : ℝ) :
    HasDerivAt (fun z => -(z - y) / (2 * t) * free t z y)
      (((z - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * free t z y) z := by
  have h1 : HasDerivAt (fun z : ℝ => -(z - y) / (2 * t)) (-1 / (2 * t)) z := by
    have := ((hasDerivAt_id z).sub_const y).neg.div_const (2 * t)
    refine this.congr_deriv ?_
    simp
  have h2 := h1.mul (hasDerivAt_free_z ht y z)
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_free_t {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => free s x y) (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * free t x y) t := by
  unfold free
  have hinv : HasDerivAt (fun s : ℝ => -(x - y) ^ 2 / (4 * s)) ((x - y) ^ 2 / (4 * t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (-(x - y) ^ 2 / 4)
    have e : (fun s : ℝ => -(x - y) ^ 2 / (4 * s)) = fun s => -(x - y) ^ 2 / 4 * s⁻¹ := by
      funext s; ring
    rw [e]
    refine h.congr_deriv ?_
    field_simp
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have hS : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * s))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (4 * Real.pi)).sqrt (by simpa using hpos.ne')
    refine h.congr_deriv ?_
    simp
  have hSpos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr hpos
  have h := (hinv.exp).div hS hSpos.ne'
  refine h.congr_deriv ?_
  have hS2 : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt hpos.le
  have hS2' : Real.sqrt (4 * t * Real.pi) ^ 2 = 4 * t * Real.pi := Real.sq_sqrt (by positivity)
  field_simp
  first
    | (rw [hS2']; ring)
    | (rw [hS2]; ring)

end H303308

namespace H303308

open MeasureTheory Set Filter OMA.S_mo_303308
open scoped Topology

noncomputable def φ (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / Real.sqrt (4 * Real.pi)

theorem φ_nonneg (x : ℝ) : 0 ≤ φ x := by unfold φ; positivity

theorem φ_integral : ∫ x, φ x = 1 := by
  unfold φ
  rw [integral_div]
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1 / 4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [e, integral_gaussian]
  have : Real.pi / (1 / 4) = 4 * Real.pi := by ring
  rw [this, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

theorem φ_decay : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * φ x) (Bornology.cobounded ℝ)
    (𝓝 0) := by
  rw [Module.finrank_self]
  simp only [pow_one]
  have hψ : Tendsto (fun s : ℝ => s * Real.exp (-s ^ 2 / 4) / Real.sqrt (4 * Real.pi)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 1 * Real.exp (-s)) / Real.sqrt (4 * Real.pi))
        atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (Real.exp 1)
      have := this.div_const (Real.sqrt (4 * Real.pi))
      simpa using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · filter_upwards [eventually_ge_atTop 0] with s hs
      positivity
    · filter_upwards [eventually_ge_atTop 0] with s hs
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hexp : Real.exp (-s ^ 2 / 4) ≤ Real.exp 1 * Real.exp (-s) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (s / 2 - 1)]
      rw [pow_one]
      calc s * Real.exp (-s ^ 2 / 4) ≤ s * (Real.exp 1 * Real.exp (-s)) :=
            mul_le_mul_of_nonneg_left hexp hs
        _ = Real.exp 1 * (s * Real.exp (-s)) := by ring
  have hc := hψ.comp (tendsto_norm_cobounded_atTop (E := ℝ))
  refine hc.congr (fun x => ?_)
  simp only [Function.comp, φ, Real.norm_eq_abs, sq_abs]
  ring

theorem approx (y : ℝ) (g : ℝ → ℝ) (hg : Integrable g) (hgc : ContinuousAt g y) :
    Tendsto (fun t => ∫ x, free t x y * g x) (𝓝[>] 0) (𝓝 (g y)) := by
  have hmain := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume) φ_nonneg φ_integral
    φ_decay hg hgc
  rw [Module.finrank_self] at hmain
  have hc : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) (𝓝[>] 0) atTop := by
    have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := Real.continuous_sqrt.tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.mpr ht
    exact tendsto_inv_nhdsGT_zero.comp h1
  have h := hmain.comp hc
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, smul_eq_mul, pow_one]
  congr 1
  funext x
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  unfold free φ
  rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 * Real.pi by positivity) t]
  have e : -((Real.sqrt t)⁻¹ * (y - x)) ^ 2 / 4 = -(x - y) ^ 2 / (4 * t) := by
    rw [mul_pow, inv_pow, hsq]
    field_simp
    ring
  rw [e]
  field_simp

end H303308

namespace H303308

open MeasureTheory Set Filter OMA.S_mo_303308
open scoped Topology

noncomputable def hk : Kernel := fun t x y => if 0 < x * y then free t x y else 0

theorem isOpen_side (y : ℝ) : IsOpen {z : ℝ | 0 < z * y} :=
  isOpen_lt continuous_const (continuous_id.mul continuous_const)

theorem witness {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ a b : ℝ, HasDerivAt (fun s => hk s x y) b t ∧ HasDerivAt (fun z => hk t z y) a x ∧
      HasDerivAt (deriv (fun z => hk t z y)) b x := by
  by_cases hxy : 0 < x * y
  · have e1 : (fun s => hk s x y) = fun s => free s x y := by
      funext s; simp [hk, hxy]
    have e2 : (fun z => hk t z y) =ᶠ[𝓝 x] fun z => free t z y := by
      filter_upwards [(isOpen_side y).mem_nhds hxy] with z hz
      try simp only [mem_setOf_eq] at hz
      simp [hk, hz]
    have e3 := e2.deriv
    rw [deriv_free_z ht y] at e3
    refine ⟨-(x - y) / (2 * t) * free t x y, ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * free t x y,
      ?_, ?_, ?_⟩
    · rw [e1]; exact hasDerivAt_free_t ht x y
    · exact (hasDerivAt_free_z ht y x).congr_of_eventuallyEq e2
    · exact (hasDerivAt_free_zz ht y x).congr_of_eventuallyEq e3
  · have hx0 : x ≠ 0 := hx
    have hy0 : y ≠ 0 := hy
    have hneg : x * y < 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hx0 hy0) with h | h
      · exact h
      · exact absurd h hxy
    have e1 : (fun s => hk s x y) = fun _ => (0:ℝ) := by
      funext s; simp [hk, hxy]
    have e2 : (fun z => hk t z y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      have hO : IsOpen {z : ℝ | z * y < 0} :=
        isOpen_lt (continuous_id.mul continuous_const) continuous_const
      filter_upwards [hO.mem_nhds hneg] with z hz
      try simp only [mem_setOf_eq] at hz
      have : ¬ 0 < z * y := not_lt.mpr hz.le
      simp [hk, this]
    have e3 := e2.deriv
    simp only [deriv_const'] at e3
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · rw [e1]; exact hasDerivAt_const _ _
    · exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e2
    · exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e3

theorem hk_fundamental : Fundamental hk := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x _ y _
    unfold hk
    split_ifs
    · exact (free_pos ht x y).le
    · exact le_rfl
  · intro t ht x hx y hy
    exact witness ht hx hy
  · intro f hf hfc _ y hy
    let g : ℝ → ℝ := Set.indicator {x : ℝ | 0 < x * y} f
    have hyy : 0 < y * y := mul_self_pos.mpr hy
    have hgy : g y = f y := Set.indicator_of_mem (by simpa using hyy) f
    have hint : Integrable g :=
      (hf.integrable_of_hasCompactSupport hfc).indicator
        ((isOpen_side y).measurableSet)
    have hgc : ContinuousAt g y := by
      apply hf.continuousAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_side y).mem_nhds hyy] with z hz
      exact Set.indicator_of_mem (s := {x : ℝ | 0 < x * y}) hz f
    have hlim := approx y g hint hgc
    rw [hgy] at hlim
    refine hlim.congr (fun t => ?_)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      funext x
      by_cases hxy : 0 < x * y
      · simp [hk, g, hxy]
      · simp [hk, g, hxy]
    · intro x hx
      have : x = 0 := by simpa [U] using hx
      subst this
      simp [hk]
  · intro t ht x hx y hy
    obtain ⟨a, b, h1, _, h3⟩ := witness ht hx hy
    rw [h1.deriv, h3.deriv]

theorem main_proof : volume Uᶜ = 0 ∧ ∀ k, Minimal k → ∀ t > 0, ∀ x < 0,
    (∫ y in Icc (1:ℝ) 2, k t x y) < ∫ y in Icc (1:ℝ) 2, free t x y := by
  constructor
  · simp [U]
  · intro k hk' t ht x hx
    have hzero : ∀ y ∈ Icc (1:ℝ) 2, k t x y = 0 := by
      intro y hy
      have hxU : x ∈ U := by simp [U]; linarith
      have hyU : y ∈ U := by simp [U]; linarith [hy.1]
      have h1 := hk'.2 hk hk_fundamental t ht x hxU y hyU
      have h2 := hk'.1.1 t ht x hxU y hyU
      have hxy : ¬ 0 < x * y := by nlinarith [hy.1]
      have h3 : hk t x y = 0 := by simp [hk, hxy]
      linarith
    rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => hzero y hy)]
    rw [integral_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable
      unfold free; fun_prop
    · intro y _; exact free_pos ht x y
    · norm_num

end H303308

theorem OMA.solution : type_of% @OMA.S_mo_303308.main := H303308.main_proof
