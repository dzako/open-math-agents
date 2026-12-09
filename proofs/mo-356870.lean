import OMAStatements.S_mo_356870
import Mathlib

open MeasureTheory Filter

namespace OMA.P_mo_356870

lemma one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hderiv : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := by
      intro u
      have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        have h2' := ((hasDerivAt_pow 2 u).div_const 2).const_sub 1
        norm_num at h2'
        exact h2'
      have h12 := h1.sub h2
      rw [sub_neg_eq_add, add_comm] at h12
      exact h12
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · intro u hu
        exact (hderiv u).hasDerivWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        exact sub_nonneg.mpr (Real.sin_le hu0)
    have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp [g] at hg0
    norm_num at hg0
    linarith
  rcases le_total 0 θ with h | h
  · exact hnonneg θ h
  · have h1 := hnonneg (-θ) (neg_nonneg.mpr h)
    simpa [Real.cos_neg, neg_sq] using h1

lemma exists_freq_large_charFun (d : ℕ) (hd : 0 < d) (μ : Measure (OMA.S_mo_356870.Vec d))
    [IsProbabilityMeasure μ] (hball : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : OMA.S_mo_356870.Vec d, ‖ω‖ = Real.sqrt d ∧ (1 / 2 : ℝ) ≤ ‖charFun μ ω‖ := by
  have hint : ∀ i : Fin d, Integrable (fun x : OMA.S_mo_356870.Vec d => (x i) ^ 2) μ := by
    intro i
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((PiLp.continuous_apply 2 (fun _ => ℝ) i).pow 2).aestronglyMeasurable
    · filter_upwards [hball] with x hx
      have hxi : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs, abs_sq]
      have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hxi) 2
      have h1 : ‖x‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg x]
      exact hsq.trans h1
  have hsum_le : ∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ ≤ 1 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hint i)]
    have hle1 : ∀ᵐ x ∂μ, ∑ i : Fin d, (x i) ^ 2 ≤ (1 : ℝ) := by
      filter_upwards [hball] with x hx
      have hnorm : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      nlinarith [norm_nonneg x]
    calc ∫ x, ∑ i : Fin d, (x i) ^ 2 ∂μ ≤ ∫ _x : OMA.S_mo_356870.Vec d, (1 : ℝ) ∂μ := by
          apply integral_mono_ae
          · exact integrable_finsetSum Finset.univ (fun i _ => hint i)
          · exact integrable_const 1
          · exact hle1
      _ = 1 := by simp
  have hex_i : ∃ i : Fin d, ∫ x, (x i) ^ 2 ∂μ ≤ 1 / (d : ℝ) := by
    by_contra h
    push Not at h
    have hlt : (1 : ℝ) < ∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ := by
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      calc (1 : ℝ) = ∑ _i : Fin d, (1 / (d : ℝ)) := by
            simp [hdpos.ne']
        _ < ∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ := by
            apply Finset.sum_lt_sum_of_nonempty
            · exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
            · intro i _
              exact h i
    linarith
  rcases hex_i with ⟨i, hi⟩
  let t : ℝ := Real.sqrt d
  let ω : OMA.S_mo_356870.Vec d := WithLp.toLp 2 (Pi.single i t)
  refine ⟨ω, ?_, ?_⟩
  · have hnorm_sq : ‖ω‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ω, Pi.single_apply, Real.norm_eq_abs, sq_abs]
    have ht0 : 0 ≤ t := Real.sqrt_nonneg d
    nlinarith [norm_nonneg ω]
  · have hcf : charFun μ ω = ∫ x, Complex.exp (↑(inner ℝ x ω) * Complex.I) ∂μ := by
      rw [charFun_apply]
    have hint_exp : Integrable (fun x : OMA.S_mo_356870.Vec d => Complex.exp (↑(inner ℝ x ω) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
      · filter_upwards with x
        have hre : (↑(inner ℝ x ω) * Complex.I).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
    have hre_cf : (charFun μ ω).re = ∫ x, Real.cos (t * x i) ∂μ := by
      rw [hcf]
      change Complex.reCLM (∫ x, Complex.exp (↑(inner ℝ x ω) * Complex.I) ∂μ) = _
      rw [← Complex.reCLM.integral_comp_comm hint_exp]
      congr 1 with x
      have hinner : inner ℝ x ω = t * x i := by
        rw [PiLp.inner_apply]
        simp [ω, Pi.single_apply, RCLike.inner_apply]
      change (Complex.exp (↑(inner ℝ x ω) * Complex.I)).re = Real.cos (t * x i)
      rw [hinner, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hcos_lb : (1 / 2 : ℝ) ≤ ∫ x, Real.cos (t * x i) ∂μ := by
      have hint_quad : Integrable (fun x : OMA.S_mo_356870.Vec d => 1 - t ^ 2 * (x i) ^ 2 / 2) μ := by
        exact (integrable_const 1).sub (((hint i).const_mul (t ^ 2)).div_const 2)
      have hint_cos : Integrable (fun x : OMA.S_mo_356870.Vec d => Real.cos (t * x i)) μ := by
        refine (integrable_const (1 : ℝ)).mono' ?_ ?_
        · exact (Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) i))).aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
      have hmono : ∫ x, (1 - t ^ 2 * (x i) ^ 2 / 2) ∂μ ≤ ∫ x, Real.cos (t * x i) ∂μ := by
        apply integral_mono hint_quad hint_cos
        intro x
        have h := one_sub_sq_div_two_le_cos (t * x i)
        linarith [show (t * x i) ^ 2 / 2 = t ^ 2 * (x i) ^ 2 / 2 by ring]
      have hcalc : ∫ x, (1 - t ^ 2 * (x i) ^ 2 / 2) ∂μ = 1 - t ^ 2 / 2 * ∫ x, (x i) ^ 2 ∂μ := by
        rw [integral_sub (integrable_const 1) (((hint i).const_mul (t ^ 2)).div_const 2)]
        simp [integral_div, integral_const_mul]
        ring
      have ht_sq : t ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hbound : 1 - t ^ 2 / 2 * ∫ x, (x i) ^ 2 ∂μ ≥ 1 / 2 := by
        have h1 : t ^ 2 / 2 * ∫ x, (x i) ^ 2 ∂μ ≤ (d : ℝ) / 2 * (1 / (d : ℝ)) := by
          rw [ht_sq]
          exact mul_le_mul_of_nonneg_left hi (by positivity)
        have h2 : (d : ℝ) / 2 * (1 / (d : ℝ)) = 1 / 2 := by
          field_simp [hdpos.ne']
        linarith
      linarith
    exact hcos_lb.trans (hre_cf ▸ Complex.re_le_norm (charFun μ ω))

lemma tendsto_stretchedExponential_sqrt (C : ℝ) :
    Tendsto (fun d : ℕ => OMA.S_mo_356870.StretchedExponential C (Real.sqrt d)) atTop (nhds 0) := by
  have h1 : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 : Tendsto (fun x : ℝ => x ^ (99 / 100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)
  have h4 : Tendsto (fun x : ℝ => C * Real.exp (-x)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  exact h4.comp (h3.comp (h2.comp h1))

end OMA.P_mo_356870

open OMA.P_mo_356870

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  intro hmain
  rcases hmain with ⟨D, μ, C, hC, hprob, hdec⟩ | ⟨D, μ, C, K, hC, hK, hprob, hdec⟩ | ⟨D, μ, R, hprob, hRpos, hRlim, hdec⟩
  · have hlim := tendsto_stretchedExponential_sqrt C
    have hev : ∀ᶠ d : ℕ in atTop, OMA.S_mo_356870.StretchedExponential C (Real.sqrt d) < 1 / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨d, hdD, hd1, hlt⟩ := (eventually_ge_atTop D |>.and (eventually_ge_atTop 1 |>.and hev)).exists
    have := (hprob d hdD).1
    obtain ⟨ω, hωnorm, hωlb⟩ := exists_freq_large_charFun d (by omega) (μ d) (hprob d hdD).2
    have hωub := hdec d hdD ω (by rw [hωnorm]; exact Real.sqrt_nonneg d)
    rw [hωnorm] at hωub
    linarith
  · have hlim := tendsto_stretchedExponential_sqrt C
    have hev1 : ∀ᶠ d : ℕ in atTop, OMA.S_mo_356870.StretchedExponential C (Real.sqrt d) < 1 / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ d : ℕ in atTop, K * Real.log d ≤ Real.sqrt d := by
      filter_upwards [eventually_ge_atTop (Nat.ceil ((4 * K) ^ 4) + 1)] with d hd
      have hdpos : (0 : ℝ) < d := by
        have : 1 ≤ d := le_trans (Nat.le_add_left 1 _) hd
        exact Nat.cast_pos.mpr (by omega)
      have h4K : (4 * K) ^ (4 : ℕ) ≤ (d : ℝ) := by
        have h1 : (4 * K) ^ 4 ≤ (Nat.ceil ((4 * K) ^ 4) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((4 * K) ^ 4) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hd
        exact h1.trans h2
      have hpow : 4 * K ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
        have h0 : 4 * K = ((4 * K) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h0]
        exact Real.rpow_le_rpow (by positivity) h4K (by norm_num)
      have hlog : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
        have hsub : Real.log ((d : ℝ) ^ (1 / 4 : ℝ)) ≤ (d : ℝ) ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hdpos _)
        rw [Real.log_rpow hdpos] at hsub
        linarith
      calc K * Real.log d ≤ K * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog hK.le
        _ = (4 * K) * (d : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hdpos.le _)
        _ = Real.sqrt d := by
            rw [← Real.rpow_add hdpos, Real.sqrt_eq_rpow]
            norm_num
    obtain ⟨d, hdD, hd1, hlt, hlogd⟩ :=
      (eventually_ge_atTop D |>.and (eventually_ge_atTop 1 |>.and (hev1.and hev2))).exists
    have := (hprob d hdD).1
    obtain ⟨ω, hωnorm, hωlb⟩ := exists_freq_large_charFun d (by omega) (μ d) (hprob d hdD).2
    have hωub := hdec d hdD ω (by rw [hωnorm]; exact hlogd)
    rw [hωnorm] at hωub
    linarith
  · obtain ⟨C, hC, hdec1⟩ := hdec 1 (by norm_num)
    have hevR : ∀ᶠ d : ℕ in atTop, R d ≤ (d : ℝ) ^ (1 / 4 : ℝ) := hRlim (1 / 4) (by norm_num)
    have hevC : ∀ᶠ d : ℕ in atTop, C / (Real.sqrt d) ^ 1 < 1 / 2 := by
      have hlim : Tendsto (fun d : ℕ => C / (Real.sqrt d) ^ 1) atTop (nhds 0) := by
        have h1 : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
          simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        simpa using (tendsto_const_nhds (x := C)).div_atTop (h2.comp h1)
      exact hlim.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨d, hdD, hd1, hRd, hClt⟩ :=
      (eventually_ge_atTop D |>.and (eventually_ge_atTop 1 |>.and (hevR.and hevC))).exists
    have := (hprob d hdD).1
    obtain ⟨ω, hωnorm, hωlb⟩ := exists_freq_large_charFun d (by omega) (μ d) (hprob d hdD).2
    have hRle : R d ≤ ‖ω‖ := by
      rw [hωnorm, Real.sqrt_eq_rpow]
      have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      exact hRd.trans (Real.rpow_le_rpow_of_exponent_le hd1r (by norm_num))
    have hωub := hdec1 d hdD ω hRle
    rw [hωnorm] at hωub
    linarith
