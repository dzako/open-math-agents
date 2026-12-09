import OMAStatements.S_mo_99036
import Mathlib

namespace OMA.P99036
open Real Set OMA.S_mo_99036

noncomputable def ta : ℝ := 5 * π / 6 - 1 / 10
noncomputable def tb : ℝ := 5 * π / 6
noncomputable def tc : ℝ := ta + 96 / 1000
noncomputable def te : ℝ := ta + 95 / 1000
noncomputable def ρ : ℝ := 1 / sin ta
noncomputable def xr (θ : ℝ) : ℝ := (θ - tc) / (tb - tc)
noncomputable def rr (θ : ℝ) : ℝ :=
  (1 - smoothTransition (xr θ)) * ρ + smoothTransition (xr θ) * (1 / sin θ)

theorem hpi : 3 < π ∧ π < 3.15 := ⟨pi_gt_three, pi_lt_d2⟩

theorem ord : 0 < ta ∧ ta < te ∧ te < tc ∧ tc < tb ∧ tb < π ∧ π / 2 < ta := by
  obtain ⟨h1, h2⟩ := hpi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ta, tb, tc, te] <;> linarith

theorem sin_ta_le : sin ta ≤ 3 / 5 := by
  have e : ta = π - (π / 6 + 1 / 10) := by simp only [ta]; ring
  rw [e, sin_pi_sub, sin_add, sin_pi_div_six]
  have h1 : cos (1 / 10 : ℝ) ≤ 1 := cos_le_one _
  have h2 : sin (1 / 10 : ℝ) ≤ 1 / 10 := sin_le (by norm_num)
  have h3 : 0 ≤ sin (1 / 10 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num)
    (by linarith [hpi.1])
  have h4 : cos (π / 6) ≤ 1 := cos_le_one _
  nlinarith

theorem sin_bounds (θ : ℝ) (h1 : ta ≤ θ) (h2 : θ ≤ tb) :
    1 / 2 ≤ sin θ ∧ sin θ ≤ sin ta := by
  obtain ⟨p1, p2⟩ := hpi
  have e : sin θ = sin (π - θ) := (sin_pi_sub θ).symm
  have e2 : sin ta = sin (π - ta) := (sin_pi_sub ta).symm
  simp only [ta, tb] at h1 h2
  constructor
  · rw [e, ← sin_pi_div_six]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  · rw [e, e2]
    apply sin_le_sin_of_le_of_le_pi_div_two
    all_goals (try simp only [ta])
    all_goals linarith

theorem sin_pos_on (θ : ℝ) (h1 : ta ≤ θ) (h2 : θ ≤ tb) : 0 < sin θ := by
  linarith [(sin_bounds θ h1 h2).1]

theorem hasDerivAt_inv_sin (θ : ℝ) (h : sin θ ≠ 0) :
    HasDerivAt (fun θ => 1 / sin θ) (-(cos θ) / sin θ ^ 2) θ := by
  have := (hasDerivAt_const θ (1 : ℝ)).div (hasDerivAt_sin θ) h
  exact this.congr_deriv (by ring)

theorem line_J_eq (θ : ℝ) (h1 : ta ≤ θ) (h2 : θ ≤ tb) :
    1 / (sin θ ^ 2 * √(1 + (deriv (fun θ => 1 / sin θ) θ / (1 / sin θ)) ^ 2)) = 1 / sin θ := by
  have hs := sin_pos_on θ h1 h2
  rw [(hasDerivAt_inv_sin θ hs.ne').deriv]
  have e : 1 + (-(cos θ) / sin θ ^ 2 / (1 / sin θ)) ^ 2 = (1 / sin θ) ^ 2 := by
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  rw [e, sqrt_sq (by positivity)]
  field_simp

theorem line_J'_eq (θ : ℝ) (h1 : ta ≤ θ) (h2 : θ ≤ tb) :
    (1 / √((1 / sin θ) ^ 2 + deriv (fun θ => 1 / sin θ) θ ^ 2)) * ((1 / sin θ) ^ 2 / sin θ ^ 2)
      = 1 / sin θ ^ 2 := by
  have hs := sin_pos_on θ h1 h2
  rw [(hasDerivAt_inv_sin θ hs.ne').deriv]
  have e : (1 / sin θ) ^ 2 + (-(cos θ) / sin θ ^ 2) ^ 2 = (1 / sin θ ^ 2) ^ 2 := by
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  rw [e, sqrt_sq (by positivity)]
  field_simp

theorem rr_const (θ : ℝ) (h2 : θ < tc) : rr =ᶠ[nhds θ] fun _ => ρ := by
  have hpos : 0 < tb - tc := by linarith [ord.2.2.2.1]
  filter_upwards [Iio_mem_nhds h2] with y hy
  have : xr y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [show y < tc from hy]) hpos.le
  simp only [rr, smoothTransition.zero_of_nonpos this]
  ring

theorem rho_pos : 0 < ρ := by
  have := sin_pos_on ta le_rfl (by linarith [ord.2.1, ord.2.2.1, ord.2.2.2.1])
  simp only [ρ]; positivity

theorem rho_ge : 5 / 3 ≤ ρ := by
  have h0 := sin_pos_on ta le_rfl (by linarith [ord.2.1, ord.2.2.1, ord.2.2.2.1])
  simp only [ρ]
  rw [le_div_iff₀ h0]
  linarith [sin_ta_le]

theorem rr_contDiff : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rr (Ioo (π / 2) π) := by
  have hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) xr := (contDiff_id.sub contDiff_const).div_const _
  have hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun θ => smoothTransition (xr θ) :=
    smoothTransition.contDiff.comp hx
  apply ContDiffOn.add
  · exact ((contDiff_const.sub hS).mul contDiff_const).contDiffOn
  · refine hS.contDiffOn.mul (contDiffOn_const.div contDiff_sin.contDiffOn ?_)
    intro θ hθ
    exact (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hpi.1]) hθ.2).ne'

theorem Icc_sub : Icc ta tb ⊆ Ioo (π / 2) π := fun θ hθ =>
  ⟨by linarith [hθ.1, ord.2.2.2.2.2], by linarith [hθ.2, ord.2.2.2.2.1]⟩

theorem rr_ge (θ : ℝ) (h1 : ta ≤ θ) (h2 : θ ≤ tb) : ρ ≤ rr θ := by
  have hs := sin_pos_on θ h1 h2
  have hb := (sin_bounds θ h1 h2).2
  have hta := sin_pos_on ta le_rfl (by linarith [ord.2.1, ord.2.2.1, ord.2.2.2.1])
  have h3 : ρ ≤ 1 / sin θ := by
    simp only [ρ]; exact one_div_le_one_div_of_le hs hb
  have h4 := smoothTransition.nonneg (xr θ)
  simp only [rr]
  nlinarith

theorem admissible : Admissible ta tb 1 rr := by
  have o := ord
  have hta := sin_pos_on ta le_rfl (by linarith)
  have htb := sin_pos_on tb (by linarith) le_rfl
  refine ⟨rr_contDiff.mono Icc_sub, fun θ hθ => lt_of_lt_of_le rho_pos (rr_ge θ hθ.1 hθ.2),
    ?_, ?_, ?_⟩
  · have : xr ta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp only [tc]; linarith)
      (by linarith)
    simp only [rr, smoothTransition.zero_of_nonpos this, ρ, sub_zero, one_mul, zero_mul, add_zero]
    exact one_div_mul_cancel hta.ne'
  · have : 1 ≤ xr tb := by
      simp only [xr]; rw [div_self (by linarith)]
    simp only [rr, smoothTransition.one_of_one_le this, sub_self, zero_mul, zero_add, one_mul]
    exact one_div_mul_cancel htb.ne'
  · intro θ hθ
    have hs := sin_pos_on θ hθ.1 hθ.2
    have hb := (sin_bounds θ hθ.1 hθ.2).2
    have h4 := smoothTransition.nonneg (xr θ)
    have h5 := smoothTransition.le_one (xr θ)
    have h6 : ρ * sin θ ≤ 1 := by
      simp only [ρ]; rw [div_mul_eq_mul_div, one_mul, div_le_one hta]; exact hb
    have h7 : 1 / sin θ * sin θ = 1 := by field_simp
    calc rr θ * sin θ = (1 - smoothTransition (xr θ)) * (ρ * sin θ)
          + smoothTransition (xr θ) * (1 / sin θ * sin θ) := by simp only [rr]; ring
      _ ≤ (1 - smoothTransition (xr θ)) * 1 + smoothTransition (xr θ) * 1 := by
          rw [h7]; nlinarith
      _ = 1 := by ring

theorem deriv_rr_cont : ContinuousOn (deriv rr) (Icc ta tb) :=
  (rr_contDiff.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono Icc_sub

theorem rr_cont : ContinuousOn rr (Icc ta tb) :=
  (rr_contDiff.continuousOn).mono Icc_sub

theorem sin_cont : ContinuousOn sin (Icc ta tb) := continuous_sin.continuousOn

theorem fJ_cont : ContinuousOn (fun θ => 1 / (sin θ ^ 2 * √(1 + (deriv rr θ / rr θ) ^ 2)))
    (Icc ta tb) := by
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul (sin_cont.pow 2)
    apply continuous_sqrt.comp_continuousOn
    exact continuousOn_const.add ((deriv_rr_cont.div rr_cont fun θ hθ =>
      (lt_of_lt_of_le rho_pos (rr_ge θ hθ.1 hθ.2)).ne').pow 2)
  · intro θ hθ
    have := sin_pos_on θ hθ.1 hθ.2
    have : 0 < √(1 + (deriv rr θ / rr θ) ^ 2) := sqrt_pos.2 (by positivity)
    positivity

theorem fJ'_cont : ContinuousOn
    (fun θ => (1 / √(rr θ ^ 2 + deriv rr θ ^ 2)) * (rr θ ^ 2 / sin θ ^ 2)) (Icc ta tb) := by
  apply ContinuousOn.mul
  · apply ContinuousOn.div continuousOn_const
    · exact continuous_sqrt.comp_continuousOn ((rr_cont.pow 2).add (deriv_rr_cont.pow 2))
    · intro θ hθ
      have := lt_of_lt_of_le rho_pos (rr_ge θ hθ.1 hθ.2)
      exact (sqrt_pos.2 (by positivity)).ne'
  · exact (rr_cont.pow 2).div (sin_cont.pow 2) fun θ hθ =>
      (pow_pos (sin_pos_on θ hθ.1 hθ.2) 2).ne'

theorem J_rr_ge : 95 / 1000 * (25 / 9) ≤ J ta tb rr := by
  have o := ord
  have hI := fJ_cont
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := te)
    ((hI.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    ((hI.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))]
  have h2 : 0 ≤ ∫ θ in te..tb, 1 / (sin θ ^ 2 * √(1 + (deriv rr θ / rr θ) ^ 2)) :=
    intervalIntegral.integral_nonneg (by linarith) fun θ hθ => by positivity
  have h1 : ∫ θ in ta..te, (25 / 9 : ℝ) ≤
      ∫ θ in ta..te, 1 / (sin θ ^ 2 * √(1 + (deriv rr θ / rr θ) ^ 2)) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hI.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    intro θ hθ
    have hθ2 : θ ≤ tb := by linarith [hθ.2]
    rw [(rr_const θ (by linarith [hθ.2])).deriv_eq, deriv_const, zero_div]
    have hs := sin_pos_on θ hθ.1 hθ2
    have hb := (sin_bounds θ hθ.1 hθ2).2
    have hs2 : sin θ ^ 2 ≤ 9 / 25 := by nlinarith [sin_ta_le]
    rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, sqrt_one, mul_one, le_div_iff₀ (by positivity)]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have : te - ta = 95 / 1000 := by simp only [te]; ring
  rw [this] at h1
  linarith

theorem J_line_le : J ta tb (fun θ => 1 / sin θ) ≤ 2 * (1 / 10) := by
  have o := ord
  unfold J
  rw [intervalIntegral.integral_congr (g := fun θ => 1 / sin θ) (fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    exact line_J_eq θ hθ.1 hθ.2)]
  have h : ∫ θ in ta..tb, 1 / sin θ ≤ ∫ θ in ta..tb, (2 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuousOn_const.div sin_cont fun θ hθ => (sin_pos_on θ hθ.1 hθ.2).ne').intervalIntegrable_of_Icc
        (by linarith)) intervalIntegrable_const
    intro θ hθ
    have := (sin_bounds θ hθ.1 hθ.2).1
    show 1 / sin θ ≤ 2
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have : tb - ta = 1 / 10 := by simp only [ta, tb]; ring
  rw [this] at h
  linarith

theorem J'_rr_ge : 95 / 1000 * (5 / 3 * (25 / 9)) ≤ J' ta tb rr := by
  have o := ord
  have hI := fJ'_cont
  unfold J'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := te)
    ((hI.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    ((hI.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))]
  have h2 : 0 ≤ ∫ θ in te..tb, (1 / √(rr θ ^ 2 + deriv rr θ ^ 2)) * (rr θ ^ 2 / sin θ ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun θ hθ => by positivity
  have h1 : ∫ θ in ta..te, (5 / 3 * (25 / 9) : ℝ) ≤
      ∫ θ in ta..te, (1 / √(rr θ ^ 2 + deriv rr θ ^ 2)) * (rr θ ^ 2 / sin θ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hI.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    intro θ hθ
    have hθ2 : θ ≤ tb := by linarith [hθ.2]
    have hc := rr_const θ (by linarith [hθ.2])
    rw [hc.deriv_eq, deriv_const, hc.eq_of_nhds]
    have hs := sin_pos_on θ hθ.1 hθ2
    have hb := (sin_bounds θ hθ.1 hθ2).2
    have hs2 : sin θ ^ 2 ≤ 9 / 25 := by nlinarith [sin_ta_le]
    have hr := rho_pos
    have hr2 := rho_ge
    rw [show ρ ^ 2 + (0 : ℝ) ^ 2 = ρ ^ 2 by ring, sqrt_sq hr.le]
    rw [show 1 / ρ * (ρ ^ 2 / sin θ ^ 2) = ρ / sin θ ^ 2 by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have : te - ta = 95 / 1000 := by simp only [te]; ring
  rw [this] at h1
  linarith

theorem J'_line_le : J' ta tb (fun θ => 1 / sin θ) ≤ 4 * (1 / 10) := by
  have o := ord
  unfold J'
  rw [intervalIntegral.integral_congr (g := fun θ => 1 / sin θ ^ 2) (fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    exact line_J'_eq θ hθ.1 hθ.2)]
  have h : ∫ θ in ta..tb, 1 / sin θ ^ 2 ≤ ∫ θ in ta..tb, (4 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuousOn_const.div (sin_cont.pow 2) fun θ hθ =>
        (pow_pos (sin_pos_on θ hθ.1 hθ.2) 2).ne').intervalIntegrable_of_Icc (by linarith))
      intervalIntegrable_const
    intro θ hθ
    have := (sin_bounds θ hθ.1 hθ.2).1
    show 1 / sin θ ^ 2 ≤ 4
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have : tb - ta = 1 / 10 := by simp only [ta, tb]; ring
  rw [this] at h
  linarith

end OMA.P99036

open Real OMA.P99036 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  have o := ord
  rintro (h | h)
  · have := h ta tb 1 o.1 (by linarith) o.2.2.2.2.1 rr admissible
    have h1 := J_rr_ge
    have h2 := J_line_le

    linarith
  · have := h ta tb 1 o.1 (by linarith) o.2.2.2.2.1 rr admissible
    have h1 := J'_rr_ge
    have h2 := J'_line_le

    linarith
