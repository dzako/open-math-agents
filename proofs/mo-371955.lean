import OMAStatements.S_mo_371955
import Mathlib

/-!
For t at least 1 the integral of the indicator over (0, t] is the length of (0, 1], namely 1.
On [0, 1] the integrand t * f t ^ 2 equals t, whose integral is 1/2. On (1, oo) the last
integrand is t * (1/t)^2 = 1/t, which is not integrable there.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have h1 : ∀ t ≥ (1:ℝ), (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    have hset : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩
        exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨a, by linarith⟩, c⟩
    show ∫ s in (0:ℝ)..t, Set.indicator (Iic 1) (fun _ => (1:ℝ)) s = 1
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iic, hset,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  refine ⟨h1, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (g := fun t => t) ?_, integral_id]
    · norm_num
    · intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      show x * (Set.indicator (Iic 1) (fun _ => (1:ℝ)) x) ^ 2 = x
      rw [Set.indicator_of_mem (show x ∈ Iic (1:ℝ) from hx.2)]
      ring
  · intro hI
    apply not_integrableOn_Ioi_inv (a := (1:ℝ))
    refine hI.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (1:ℝ) < x := hx
    have hne : x ≠ 0 := (by linarith : (0:ℝ) < x).ne'
    show x * ((∫ s in (0:ℝ)..x, f s) / x) ^ 2 = x⁻¹
    rw [h1 x hx'.le, one_div, sq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
