import OMAStatements.S_mo_421001
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  set G : ℝ → ℝ := fun s => Real.exp (C * OMA.S_mo_421001.A a s) with hGdef
  have hA : ∀ t, HasDerivAt (OMA.S_mo_421001.A a) (a t) t := fun t =>
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous (OMA.S_mo_421001.A a) :=
    continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hG : ∀ t, HasDerivAt G (G t * (C * a t)) t := fun t =>
    ((hA t).const_mul C).exp
  have hGc : Continuous G := Real.continuous_exp.comp (continuous_const.mul hAc)
  have hGpos : ∀ t, 0 < G t := fun t => Real.exp_pos _
  have hFeq : ∀ t, OMA.S_mo_421001.F C T a t = -∫ s in T..t, G s := fun t => by
    simp only [OMA.S_mo_421001.F, hGdef]
    rw [intervalIntegral.integral_symm]
  have hF : ∀ t, HasDerivAt (OMA.S_mo_421001.F C T a) (-G t) t := fun t => by
    have h := (hGc.integral_hasStrictDerivAt T t).hasDerivAt.neg
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => hFeq s)
  have hFc : Continuous (OMA.S_mo_421001.F C T a) :=
    continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hFpos : ∀ t, t < T → 0 < OMA.S_mo_421001.F C T a t := fun t ht => by
    simp only [OMA.S_mo_421001.F]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hGc.intervalIntegrable _ _) (fun x _ => hGpos x) ht
  have hFT : OMA.S_mo_421001.F C T a T = 0 := by
    simp [OMA.S_mo_421001.F]
  have hXeq : ∀ t, OMA.S_mo_421001.X C T a t = G t / (C * OMA.S_mo_421001.F C T a t) :=
    fun t => rfl
  refine ⟨fun t ht => ?_, ?_⟩
  · have hFt := hFpos t ht
    have hden : C * OMA.S_mo_421001.F C T a t ≠ 0 := by positivity
    have h := (hG t).div ((hF t).const_mul C) hden
    have hfun : (G / fun y => C * OMA.S_mo_421001.F C T a y) =
        OMA.S_mo_421001.X C T a := funext fun s => (hXeq s).symm
    rw [hfun] at h
    refine h.congr_deriv ?_
    rw [hXeq]
    field_simp
    ring
  · have h1 : Tendsto G (𝓝[<] T) (𝓝 (G T)) := hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝 T) (𝓝 (C * 0)) := by
          rw [← hFT]
          exact (continuous_const.mul hFc).continuousAt.tendsto
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hFpos t ht)
    have h3 := (tendsto_inv_nhdsGT_zero.comp h2)
    have h4 := Tendsto.pos_mul_atTop (hGpos T) h1 h3
    refine h4.congr fun t => ?_
    simp only [Function.comp, hXeq, div_eq_mul_inv]
