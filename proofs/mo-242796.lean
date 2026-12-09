import OMAStatements.S_mo_242796
import Mathlib

namespace OMA.W225

open OMA.S_mo_242796
open scoped ContDiff

lemma hasDerivAt_x (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y => u y t) (fderiv ℝ (Function.uncurry u) (x, t) (1, 0)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h2 := ((hu.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt x h1
  exact h2

lemma hasDerivAt_t (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s => u x s) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 := ((hu.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2

lemma smooth_dir (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ g p v) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dx_smooth (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (dx u)) := by
  have : Function.uncurry (dx u) = fun p => fderiv ℝ (Function.uncurry u) p (1, 0) := by
    funext p
    exact (hasDerivAt_x u hu p.1 p.2).deriv
  rw [this]
  exact smooth_dir _ hu _

lemma dx_hasDerivAt (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y => u y t) (dx u x t) x := by
  have := hasDerivAt_x u hu x t
  rw [show dx u x t = _ from this.deriv]
  exact this

lemma periodic_deriv (f : ℝ → ℝ) (L : ℝ) (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hf y

lemma cont_x (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) :
    Continuous (fun y => u y t) :=
  hu.continuous.comp (continuous_id.prodMk continuous_const)


lemma cons (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ ∞ (Function.uncurry u)) (L : ℝ)
    (hper : ∀ t, Function.Periodic (fun x => u x t) L) (a b : ℝ)
    (heq : ∀ t ∈ Set.uIcc a b, Equation u t) :
    ∫ x in (0 : ℝ)..L, u x a = ∫ x in (0 : ℝ)..L, u x b := by
  have hu1 := dx_smooth u hu
  have hu2 := dx_smooth _ hu1
  have hu3 := dx_smooth _ hu2
  have hp1 : ∀ t, Function.Periodic (fun x => dx u x t) L := fun t =>
    periodic_deriv _ L (hper t)
  have hp2 : ∀ t, Function.Periodic (fun x => dx (dx u) x t) L := fun t =>
    periodic_deriv _ L (hp1 t)
  set m : ℝ → ℝ → ℝ := fun x s => u x s - dx (dx u) x s with hm
  have hmS : ContDiff ℝ ∞ (Function.uncurry m) := hu.sub hu2
  set T : ℝ → ℝ → ℝ := fun x s => fderiv ℝ (Function.uncurry m) (x, s) (0, 1) with hT
  have hTc : Continuous (Function.uncurry T) := (smooth_dir _ hmS _).continuous
  set R : ℝ → ℝ → ℝ := fun x t => u x t * dx (dx (dx u)) x t + 3 * dx u x t * dx (dx u) x t -
      4 * u x t ^ 2 * dx u x t with hR
  have hRc : Continuous (Function.uncurry R) := by
    have c0 := hu.continuous
    have c1 := hu1.continuous
    have c2 := hu2.continuous
    have c3 := hu3.continuous
    exact (c0.mul c3).add ((continuous_const.mul c1).mul c2) |>.sub
      (((continuous_const.mul (c0.pow 2))).mul c1)
  -- integral of u2 vanishes
  have hI2 : ∀ t, ∫ x in (0 : ℝ)..L, dx (dx u) x t = 0 := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => dx u x t)
      (fun x _ => dx_hasDerivAt (dx u) hu1 x t)
      ((cont_x _ hu2 t).intervalIntegrable _ _)]
    have := hp1 t 0
    simp only [zero_add] at this
    rw [this, sub_self]
  have hIm : ∀ t, ∫ x in (0 : ℝ)..L, m x t = ∫ x in (0 : ℝ)..L, u x t := by
    intro t
    simp only [hm]
    rw [intervalIntegral.integral_sub ((cont_x _ hu t).intervalIntegrable _ _)
      ((cont_x _ hu2 t).intervalIntegrable _ _), hI2 t, sub_zero]
  -- FTC in time
  have hFt : ∀ x, m x b - m x a = ∫ s in a..b, T x s := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => m x s)
      (fun s _ => hasDerivAt_t m hmS x s)]
    exact (hTc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  -- spatial FTC
  have hRx : ∀ s, ∫ x in (0 : ℝ)..L, R x s = 0 := by
    intro s
    have hd : ∀ y, HasDerivAt (fun y => u y s * dx (dx u) y s + dx u y s * dx u y s -
        4 / 3 * (u y s * (u y s * u y s))) (R y s) y := by
      intro y
      have d0 := dx_hasDerivAt u hu y s
      have d1 := dx_hasDerivAt _ hu1 y s
      have d2 := dx_hasDerivAt _ hu2 y s
      have := ((d0.mul d2).add (d1.mul d1)).sub ((d0.mul (d0.mul d0)).const_mul (4 / 3 : ℝ))
      refine this.congr_deriv ?_
      simp only [hR, Pi.mul_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((hRc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    have e0 := hper s 0
    have e1 := hp1 s 0
    have e2 := hp2 s 0
    simp only [zero_add] at e0 e1 e2
    simp [e0, e1, e2]
  have hswap : ∫ x in (0 : ℝ)..L, ∫ s in a..b, T x s = ∫ s in a..b, ∫ x in (0 : ℝ)..L, T x s := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hTc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hzero : ∫ s in a..b, ∫ x in (0 : ℝ)..L, T x s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro s hs
    refine Eq.trans ?_ (hRx s)
    show ∫ x in (0 : ℝ)..L, T x s = ∫ x in (0 : ℝ)..L, R x s
    congr 1
    funext x
    show fderiv ℝ (Function.uncurry m) (x, s) (0, 1) = R x s
    rw [← (hasDerivAt_t m hmS x s).deriv]
    exact heq s hs x
  have hdiff : ∫ x in (0 : ℝ)..L, (m x b - m x a) = 0 := by
    simp_rw [hFt]
    rw [hswap, hzero]
  rw [intervalIntegral.integral_sub
    ((cont_x m hmS b).intervalIntegrable 0 L) ((cont_x m hmS a).intervalIntegrable 0 L),
    sub_eq_zero] at hdiff
  rw [← hIm a, ← hIm b]
  exact hdiff.symm

end OMA.W225

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_242796.main := by
  refine ⟨0, fun f => f 0, ?_, ?_⟩
  · exact contDiff_apply ℝ ℝ (0 : Fin 1)
  intro L hL
  refine ⟨?_, ?_⟩
  · intro u a b hu hper heq
    simp only [OMA.S_mo_242796.conservedIntegral, Fin.val_zero, iteratedDeriv_zero]
    exact OMA.W225.cons u hu L hper a b heq
  · have hc : ∀ c : ℝ, ∀ t, OMA.S_mo_242796.Equation (fun _ _ => c) t := by
      intro c t x
      simp [OMA.S_mo_242796.dx]
    refine ⟨fun _ _ => 0, fun _ _ => 1, contDiff_const, contDiff_const,
      fun t => ⟨fun _ => rfl, fun _ => rfl, hc 0 t, hc 1 t⟩, ?_⟩
    simp only [OMA.S_mo_242796.conservedIntegral, Fin.val_zero, iteratedDeriv_zero]
    simp
    exact hL.ne
