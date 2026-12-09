import OMAStatements.S_mo_337163

open UpperHalfPlane MatrixGroups ModularForm

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [sq, ← Complex.cpow_add _ _ hz]
  norm_num

private lemma cpow_half_pow_24 {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)) ^ (24 : ℕ) = z ^ (12 : ℕ) := by
  rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, cpow_half_sq hz]

private lemma sl_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (γ : Matrix.GLPos (Fin 2) ℝ) τ
  simpa [UpperHalfPlane.denom] using h

private lemma eta_pow_24_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (eta (γ • τ : ℍ)) ^ (24 : ℕ) =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (12 : ℕ) * (eta (τ : ℂ)) ^ (24 : ℕ) := by
  have hmod : (((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ) τ) = CuspForm.discriminant τ := by
    have h := SlashInvariantForm.slash_action_eqn CuspForm.discriminant (γ : GL (Fin 2) ℝ)
      (by exact ⟨γ, rfl⟩)
    exact congrArg (fun f : ℍ → ℂ => f τ) h
  rw [ModularForm.SL_slash_apply] at hmod
  change (eta (γ • τ : ℍ)) ^ 24 *
      (UpperHalfPlane.denom (γ : Matrix.GLPos (Fin 2) ℝ) τ) ^ (-(12 : ℤ)) =
      (eta (τ : ℂ)) ^ 24 at hmod
  simp only [UpperHalfPlane.denom, zpow_neg] at hmod
  have hd : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (12 : ℕ) ≠ 0 :=
    pow_ne_zero 12 (sl_denom_ne_zero γ τ)
  have h1 : (eta (γ • τ : ℍ)) ^ 24 *
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12)⁻¹ = (eta (τ : ℂ)) ^ 24 := by
    simpa [mul_comm] using hmod
  calc (eta (γ • τ : ℍ)) ^ 24
      = ((eta (γ • τ : ℍ)) ^ 24 *
          ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12)⁻¹) *
          (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12 := by
        rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    _ = (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12 * (eta (τ : ℂ)) ^ 24 := by
        rw [h1, mul_comm]

private lemma continuous_denom_cpow_half (γ : SL(2, ℤ)) :
    Continuous (fun τ : ℍ =>
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) := by
  by_cases hc : γ 1 0 = 0
  · simp only [hc, Int.cast_zero, zero_mul, zero_add]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro τ
    have hcont : ContinuousAt (fun z : ℍ =>
        ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) τ :=
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt
    have hslit : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ∈ Complex.slitPlane := by
      right
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_ne_zero
    exact ContinuousAt.cpow hcont continuousAt_const hslit

private lemma exists_eta_multiplier :
    ∃ w : SL(2, ℤ) → ℂ, (∀ γ, w γ ^ 24 = 1) ∧
      ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        eta (γ • τ : ℍ) =
          w γ * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) * eta (τ : ℂ) := by
  let ψ : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    eta (γ • τ : ℍ) /
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) * eta (τ : ℂ))
  have hψ24 : ∀ γ τ, (ψ γ τ) ^ 24 = 1 := by
    intro γ τ
    dsimp only [ψ]
    rw [div_pow, mul_pow, cpow_half_pow_24 (sl_denom_ne_zero γ τ), eta_pow_24_smul γ τ]
    have hd : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12 * (eta (τ : ℂ)) ^ 24 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 12 (sl_denom_ne_zero γ τ)) (pow_ne_zero 24 (eta_ne_zero τ.im_pos))
    exact div_self hd
  have hψcont : ∀ γ, Continuous (ψ γ) := by
    intro γ
    have heta_cont : Continuous (fun τ : ℍ => eta (τ : ℂ)) := by
      rw [continuous_iff_continuousAt]
      intro τ
      exact (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt
    have hsmul_cont : Continuous (fun τ : ℍ => γ • τ) :=
      continuous_const_smul (γ : Matrix.GLPos (Fin 2) ℝ)
    refine Continuous.div (heta_cont.comp hsmul_cont)
      ((continuous_denom_cpow_half γ).mul heta_cont) ?_
    intro τ
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (sl_denom_ne_zero γ τ)))
      (eta_ne_zero τ.im_pos)
  have hconst : ∀ γ τ₁ τ₂, ψ γ τ₁ = ψ γ τ₂ := by
    intro γ τ₁ τ₂
    by_contra hne
    have hfin : ({z : ℂ | z ^ 24 = 1} : Set ℂ).Finite := by
      have hne0 : (Polynomial.X ^ 24 - 1 : Polynomial ℂ) ≠ 0 := by
        intro h
        have := congrArg (fun p : Polynomial ℂ => p.eval 0) h
        simp at this
      refine ((Polynomial.X ^ 24 - 1 : Polynomial ℂ).roots.toFinset.finite_toSet).subset ?_
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      exact sub_eq_zero.mpr hz
    let S₁ : Set ℂ := {ψ γ τ₁}
    let S₂ : Set ℂ := {z : ℂ | z ^ 24 = 1} \ {ψ γ τ₁}
    have hU₁ : IsClosed (ψ γ ⁻¹' S₁) := isClosed_singleton.preimage (hψcont γ)
    have hU₂ : IsClosed (ψ γ ⁻¹' S₂) := (hfin.sdiff.isClosed).preimage (hψcont γ)
    have hcov : (Set.univ : Set ℍ) ⊆ (ψ γ ⁻¹' S₁) ∪ (ψ γ ⁻¹' S₂) := by
      intro τ _
      by_cases h : ψ γ τ = ψ γ τ₁
      · exact Or.inl h
      · exact Or.inr ⟨hψ24 γ τ, h⟩
    have hne₁ : ((Set.univ : Set ℍ) ∩ (ψ γ ⁻¹' S₁)).Nonempty := ⟨τ₁, trivial, rfl⟩
    have hne₂ : ((Set.univ : Set ℍ) ∩ (ψ γ ⁻¹' S₂)).Nonempty :=
      ⟨τ₂, trivial, hψ24 γ τ₂, Ne.symm hne⟩
    obtain ⟨τ, _, hτ₁, _, hτ₂⟩ :=
      isPreconnected_closed_iff.mp (isPreconnected_univ (α := ℍ)) _ _ hU₁ hU₂ hcov hne₁ hne₂
    exact hτ₂ hτ₁
  let τ₀ : ℍ := ⟨Complex.I, by simp⟩
  refine ⟨fun γ => ψ γ τ₀, fun γ => hψ24 γ τ₀, fun γ τ => ?_⟩
  have hEq : ψ γ τ = ψ γ τ₀ := hconst γ τ τ₀
  have hden : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) * eta (τ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (sl_denom_ne_zero γ τ)))
      (eta_ne_zero τ.im_pos)
  dsimp only
  rw [← hEq, mul_assoc]
  exact (div_mul_cancel₀ _ hden).symm

private lemma neg_one_cpow_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  have h : (↑Real.pi * Complex.I) * (1 / 2 : ℂ) = (↑(Real.pi / 2) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_337163.main := by
  constructor
  · intro m
    obtain ⟨w, hw24, hw_eta⟩ := exists_eta_multiplier
    refine ⟨fun γ => (w γ) ^ (-m), ?_, ?_⟩
    · intro γ
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw24 γ, one_zpow]
    · intro f γ γ'
      funext τ
      simp only [OMA.S_mo_337163.hslash]
      have hcocycle :
          w (γ * γ') * ((((γ * γ') 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ * γ') 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
          w γ * ((((γ 1 0 : ℤ) : ℂ) * ((γ' • τ : ℍ) : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) *
          (w γ' * ((((γ' 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ' 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ))) := by
        have h1 := hw_eta (γ * γ') τ
        have h2 := hw_eta γ (γ' • τ)
        have h3 := hw_eta γ' τ
        rw [mul_smul] at h1
        rw [h3] at h2
        have h4 : (w (γ * γ') *
            ((((γ * γ') 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ * γ') 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) *
            eta (τ : ℂ) =
            (w γ * ((((γ 1 0 : ℤ) : ℂ) * ((γ' • τ : ℍ) : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) *
            (w γ' * ((((γ' 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ' 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)))) *
            eta (τ : ℂ) := by
          rw [← h1, h2]
          ring
        exact mul_right_cancel₀ (eta_ne_zero τ.im_pos) h4
      have hpow := congrArg (fun z : ℂ => z ^ (-m)) hcocycle
      simp only [mul_zpow] at hpow
      rw [mul_smul]
      linear_combination (f (γ • (γ' • τ))) * hpow.symm
  · intro m hm
    rintro ⟨v, hv_sign, hv_act⟩
    let τ : ℍ := ⟨Complex.I, by simp⟩
    let f : ℍ → ℂ := fun _ => 1
    have h1 := congrArg (fun g : ℍ → ℂ => g τ) (hv_act f 1 1)
    simp only [OMA.S_mo_337163.hslash, f, mul_one] at h1
    have hdenom1 : (((1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((1 : SL(2, ℤ)) 1 1 : ℤ) : ℂ) = 1 := by
      simp
    rw [hdenom1, Complex.one_cpow, one_zpow, mul_one] at h1
    have hv1_ne0 : v 1 ≠ 0 := by
      rcases hv_sign 1 with h | h <;> rw [h] <;> norm_num
    have hv1 : v 1 = 1 := mul_left_cancel₀ hv1_ne0 (by simpa using h1)
    have hneg := congrArg (fun g : ℍ → ℂ => g τ) (hv_act f (-1) (-1))
    simp only [OMA.S_mo_337163.hslash, f, mul_one, neg_mul_neg] at hneg
    have hdenom_neg1 :
        ((((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ℂ)) = -1 := by
      simp
    have hdenom_neg1' :
        ((((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (((-1 : SL(2, ℤ)) • τ : ℍ) : ℂ) +
          (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ℂ)) = -1 := by
      simp
    rw [hdenom1, hdenom_neg1, hdenom_neg1', Complex.one_cpow, one_zpow, mul_one,
        neg_one_cpow_half, hv1] at hneg
    have hv_neg1_sq : v (-1) * v (-1) = 1 := by
      rcases hv_sign (-1) with h | h <;> rw [h] <;> norm_num
    have hI_sq : Complex.I ^ (-m) * Complex.I ^ (-m) = -1 := by
      rw [← mul_zpow, ← sq, Complex.I_sq]
      obtain ⟨k, rfl⟩ := hm
      rw [show -(2 * k + 1 : ℤ) = 2 * (-k - 1) + 1 by ring, zpow_add₀ (by norm_num),
          zpow_mul, zpow_two]
      norm_num
    have hcontra : (-1 : ℂ) = 1 := by
      calc (-1 : ℂ) = (v (-1) * v (-1)) * (Complex.I ^ (-m) * Complex.I ^ (-m)) := by
            rw [hv_neg1_sq, hI_sq, one_mul]
        _ = v (-1) * Complex.I ^ (-m) * (v (-1) * Complex.I ^ (-m)) := by ring
        _ = 1 := hneg
    norm_num at hcontra
