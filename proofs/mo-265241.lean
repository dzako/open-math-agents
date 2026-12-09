import OMAStatements.S_mo_265241
import Mathlib

namespace OMA.P265241
open Metric Set Complex

lemma circle_mean (h : ℂ → ℂ) (hd : DifferentiableOn ℂ h (closedBall 0 1))
    (hc : ∀ a ∈ sphere (0 : ℂ) 1, h a = h 1) : h 0 = h 1 := by
  have hdc : DiffContOnCl ℂ h (ball (0 : ℂ) 1) := hd.diffContOnCl_ball subset_rfl
  have H := hdc.circleIntegral_sub_inv_smul (mem_ball_self one_pos)
  have H2 : (∮ z in C(0, 1), (z - 0)⁻¹ • h z) = ∮ z in C(0, 1), (z - 0)⁻¹ • h 1 :=
    circleIntegral.integral_congr zero_le_one fun z hz => by rw [hc z hz]
  rw [H2, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self one_pos)] at H
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact (smul_right_injective ℂ hne H).symm

end OMA.P265241

open Metric Set OMA.P265241 OMA.S_mo_265241 in
theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hpre _ hz _ hrot f hf hinv x hx
  have hbih : ∀ a : ℂ, ‖a‖ = 1 → IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
    intro a ha
    have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; exact zero_ne_one ha
    refine ⟨hrot a ha, ?_, OMA.S_mo_265241.rotation z a⁻¹, hrot a⁻¹ (by rw [norm_inv, ha, inv_one]), ?_, ?_, ?_⟩
    · intro y _
      unfold OMA.S_mo_265241.rotation
      fun_prop
    · intro y _
      unfold OMA.S_mo_265241.rotation
      fun_prop
    · intro y _
      simp [OMA.S_mo_265241.rotation, smul_smul, inv_mul_cancel₀ ha0]
    · intro y _
      simp [OMA.S_mo_265241.rotation, smul_smul, mul_inv_cancel₀ ha0]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  have hnear : ∀ y ∈ ball z r, f y = f z := by
    intro y hy
    let h : ℂ → ℂ := fun l => f (z + l • (y - z))
    have hmaps : ∀ l ∈ closedBall (0 : ℂ) 1, z + l • (y - z) ∈ ball z r := by
      intro l hl
      rw [mem_closedBall, dist_zero_right] at hl
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖l‖ * ‖y - z‖ ≤ 1 * ‖y - z‖ := by gcongr
        _ < r := by rw [one_mul]; exact hy
    have hd : DifferentiableOn ℂ h (closedBall 0 1) := by
      intro l hl
      have h1 : DifferentiableAt ℂ f (z + l • (y - z)) :=
        (hf _ (hball (hmaps l hl))).differentiableAt
      have h2 : DifferentiableAt ℂ (fun l : ℂ => z + l • (y - z)) l := by fun_prop
      exact (h1.comp l h2).differentiableWithinAt
    have hyG : y ∈ G := hball hy
    have hc : ∀ a ∈ sphere (0 : ℂ) 1, h a = h 1 := by
      intro a ha
      rw [mem_sphere, dist_zero_right] at ha
      have e1 : h a = f (OMA.S_mo_265241.rotation z a y) := rfl
      have e2 : h 1 = f y := by simp [h]
      rw [e1, e2]
      exact hinv _ (hbih a ha) (by simp [OMA.S_mo_265241.rotation]) y hyG
    have := circle_mean h hd hc
    simpa [h] using this.symm
  have hev : f =ᶠ[nhds z] fun _ => f z :=
    Filter.eventually_of_mem (ball_mem_nhds z hr) hnear
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre hz hev hx
