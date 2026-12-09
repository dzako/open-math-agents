import OMAStatements.S_mo_373689
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hcd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hc : Continuous f := hd.continuous
  set g : ℝ → ℝ := fun t => f t ^ 2 + deriv f t ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  have hgper : Function.Periodic g ℓ := by
    intro t
    have hdt : deriv f (t + ℓ) = deriv f t := by
      rw [← deriv_comp_add_const]
      congr 1
      funext s; exact hper s
    simp only [hg, hper t, hdt]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  set I := ∫ t in (0 : ℝ)..ℓ, g t with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hℓ.le (fun t _ => hg0 t)
  -- a point where `f²` is at most its mean
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hℓ.le)
    ((hc.pow 2).continuousOn (s := Icc 0 ℓ))
  have hmean : ℓ * f y ^ 2 ≤ I := by
    have h1 : ∫ t in (0 : ℝ)..ℓ, f y ^ 2 ≤ ∫ t in (0 : ℝ)..ℓ, g t := by
      apply intervalIntegral.integral_mono_on hℓ.le
      · exact intervalIntegrable_const
      · exact hgc.intervalIntegrable _ _
      · intro t ht
        have hmin : f y ^ 2 ≤ f t ^ 2 := by simpa using hymin ht
        simp only [hg]; nlinarith [sq_nonneg (deriv f t)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    rw [hI]; exact h1
  -- move `x` into `[y, y + ℓ)`
  set x' := toIcoMod hℓ y x with hx'
  have hx'mem : x' ∈ Ico y (y + ℓ) := toIcoMod_mem_Ico hℓ y x
  have hfx : f x' = f x := by
    rw [hx', toIcoMod]
    exact hper.sub_zsmul_eq _
  -- FTC for `f²`
  have hderiv : ∀ t, HasDerivAt (fun t => f t ^ 2) (2 * f t * deriv f t) t := by
    intro t
    have e : (fun t => f t ^ 2) = fun t => f t * f t := by funext t; ring
    rw [e]
    exact ((hd t).hasDerivAt.mul (hd t).hasDerivAt).congr_deriv (by ring)
  have hftc : ∫ t in y..x', 2 * f t * deriv f t = f x' ^ 2 - f y ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((show Continuous (fun t => 2 * f t * deriv f t) by fun_prop).intervalIntegrable _ _)
  have hle1 : ∫ t in y..x', 2 * f t * deriv f t ≤ ∫ t in y..x', g t := by
    apply intervalIntegral.integral_mono_on hx'mem.1
    · exact (show Continuous (fun t => 2 * f t * deriv f t) by fun_prop).intervalIntegrable _ _
    · exact hgc.intervalIntegrable _ _
    · intro t _; simp only [hg]; nlinarith [sq_nonneg (f t - deriv f t)]
  have hle2 : ∫ t in y..x', g t ≤ ∫ t in y..y + ℓ, g t := by
    apply intervalIntegral.integral_mono_interval le_rfl hx'mem.1 hx'mem.2.le
    · exact Filter.Eventually.of_forall hg0
    · exact hgc.intervalIntegrable _ _
  have hshift : ∫ t in y..y + ℓ, g t = I := by
    rw [hI, hgper.intervalIntegral_add_eq y 0, zero_add]
  have key : f x ^ 2 ≤ f y ^ 2 + I := by
    rw [← hfx]; linarith
  have hy2 : f y ^ 2 ≤ I / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have hcoef : 1 + 1 / ℓ ≤ ℓ / 2 + 2 / ℓ := by
    rw [← sub_nonneg]
    have : ℓ / 2 + 2 / ℓ - (1 + 1 / ℓ) = ((ℓ - 1) ^ 2 + 1) / (2 * ℓ) := by
      field_simp; ring
    rw [this]; positivity
  calc f x ^ 2 ≤ I / ℓ + I := by linarith
    _ = (1 + 1 / ℓ) * I := by field_simp; ring
    _ ≤ (ℓ / 2 + 2 / ℓ) * I := mul_le_mul_of_nonneg_right hcoef hI0
