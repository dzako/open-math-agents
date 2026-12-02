import OMAStatements.S_mo_312724

namespace OMA.P_mo_312724

open OMA.S_mo_312724
open MeasureTheory FourierTransform Filter
open scoped Real Topology ENNReal

/-! ### Section 1: 1D Exponential Taylor-FTC Identity and Two-Term Optimization -/

private lemma exp_taylor_integral_eq (k : ℕ) (hk : 1 ≤ k) (a T : ℝ) :
    (1 : ℝ) =
      (∑ m ∈ Finset.range k, (a * T) ^ m / (m.factorial : ℝ)) * Real.exp (-a * T) +
      a ^ k / ((k - 1).factorial : ℝ) *
        ∫ t in (0 : ℝ)..T, t ^ (k - 1) * Real.exp (-a * t) := by
  let S : ℝ → ℝ := fun t => ∑ m ∈ Finset.range k, (a * t) ^ m / (m.factorial : ℝ)
  let S' : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (k - 1), a * (a * t) ^ j / (j.factorial : ℝ)
  let F : ℝ → ℝ := fun t => -(S t) * Real.exp (-a * t)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hS_eq : S = fun s =>
        (∑ j ∈ Finset.range (k - 1), (a * s) ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
      ext s
      simp only [S]
      conv_lhs => rw [hk_eq, Finset.sum_range_succ']
      simp
    rw [hS_eq]
    have hsum : HasDerivAt
        (fun s => ∑ j ∈ Finset.range (k - 1), (a * s) ^ (j + 1) / ((j + 1).factorial : ℝ))
        (S' t) t := by
      have hterm : ∀ j ∈ Finset.range (k - 1),
          HasDerivAt (fun s => (a * s) ^ (j + 1) / ((j + 1).factorial : ℝ))
            (a * (a * t) ^ j / (j.factorial : ℝ)) t := by
        intro j _
        have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        have hpow := (hlin.pow (j + 1)).div_const ((j + 1).factorial : ℝ)
        refine hpow.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      simpa [S'] using HasDerivAt.fun_sum hterm
    simpa using hsum.add_const (1 : ℝ)
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (a ^ k / ((k - 1).factorial : ℝ) * (t ^ (k - 1) * Real.exp (-a * t))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      simpa [mul_comm] using hlin.exp
    have hmul := (hS_deriv t).neg.fun_mul hexp
    refine hmul.congr_deriv ?_
    have hdiff : a * S t - S' t = a ^ k / ((k - 1).factorial : ℝ) * t ^ (k - 1) := by
      simp only [S, S']
      rw [Finset.mul_sum]
      have hsplit : ∑ x ∈ Finset.range k, a * ((a * t) ^ x / (x.factorial : ℝ)) =
          (∑ j ∈ Finset.range (k - 1), a * ((a * t) ^ j / (j.factorial : ℝ))) +
            a * ((a * t) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
        conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ]
      rw [hsplit]
      have hcongr : ∑ j ∈ Finset.range (k - 1), a * ((a * t) ^ j / (j.factorial : ℝ)) =
          ∑ j ∈ Finset.range (k - 1), a * (a * t) ^ j / (j.factorial : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hcongr, add_sub_cancel_left]
      have hpow : a * (a * t) ^ (k - 1) = a ^ k * t ^ (k - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
      calc a * ((a * t) ^ (k - 1) / ((k - 1).factorial : ℝ))
          = (a * (a * t) ^ (k - 1)) / ((k - 1).factorial : ℝ) := by ring
        _ = (a ^ k * t ^ (k - 1)) / ((k - 1).factorial : ℝ) := by rw [hpow]
        _ = a ^ k / ((k - 1).factorial : ℝ) * t ^ (k - 1) := by ring
    calc
      -(S' t) * Real.exp (-a * t) + -(S t) * (-a * Real.exp (-a * t))
          = (a * S t - S' t) * Real.exp (-a * t) := by ring
      _ = a ^ k / ((k - 1).factorial : ℝ) * t ^ (k - 1) * Real.exp (-a * t) := by rw [hdiff]
      _ = a ^ k / ((k - 1).factorial : ℝ) * (t ^ (k - 1) * Real.exp (-a * t)) := by ring
  have hcont : Continuous (fun t : ℝ =>
      a ^ k / ((k - 1).factorial : ℝ) * (t ^ (k - 1) * Real.exp (-a * t))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF_deriv t) (hcont.intervalIntegrable 0 T)
  have hF0 : F 0 = -1 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    simp only [F, S, mul_zero, Real.exp_zero, mul_one]
    rw [hk_eq, Finset.sum_range_succ']
    simp
  rw [intervalIntegral.integral_const_mul, hF0] at hftc
  simp only [F] at hftc
  linarith

private lemma optimize_two_term_bound {q β A B C₁ C₂ y : ℝ}
    (hq : 0 < q) (hβ : 1 + 2 / q < β) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (hbound : ∀ T : ℝ, 0 < T →
      y ≤ C₁ * T ^ (-(1 / q)) * A + C₂ * T ^ ((β - 1) / 2 - 1 / q) * B) :
    y ≤ (C₁ + C₂) * A ^ (1 - 2 / (q * (β - 1))) * B ^ (2 / (q * (β - 1))) := by
  have hβ1 : 0 < β - 1 := by
    have : 0 < 2 / q := div_pos two_pos hq
    linarith
  have hp : 0 < (β - 1) / 2 - 1 / q := by
    have h2 : 2 / q = 2 * (1 / q) := by ring
    linarith
  by_cases hA0 : A = 0
  · subst hA0
    have hy0 : y ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      let M := C₂ * B + 1
      have hM : 0 < M := by positivity
      let T := (ε / M) ^ (1 / ((β - 1) / 2 - 1 / q))
      have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hε hM) _
      have h := hbound T hT
      simp only [mul_zero, zero_add] at h
      have hTp : T ^ ((β - 1) / 2 - 1 / q) = ε / M := by
        dsimp [T]
        rw [← Real.rpow_mul (div_pos hε hM).le]
        have h1 : 1 / ((β - 1) / 2 - 1 / q) * ((β - 1) / 2 - 1 / q) = 1 :=
          one_div_mul_cancel hp.ne'
        rw [h1, Real.rpow_one]
      rw [hTp] at h
      have hle : C₂ * (ε / M) * B ≤ ε := by
        have hCB : C₂ * B ≤ M := by dsimp [M]; linarith
        calc C₂ * (ε / M) * B = (C₂ * B) * (ε / M) := by ring
          _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right hCB (div_pos hε hM).le
          _ = ε := mul_div_cancel₀ ε hM.ne'
      linarith
    have h0 : y = 0 := le_antisymm hy0 hy
    rw [h0]
    positivity
  · by_cases hB0 : B = 0
    · subst hB0
      have hy0 : y ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        let M := C₁ * A + 1
        have hM : 0 < M := by positivity
        let T := (M / ε) ^ q
        have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hM hε) _
        have h := hbound T hT
        simp only [mul_zero, add_zero] at h
        have hTq : T ^ (-(1 / q)) = ε / M := by
          dsimp [T]
          rw [← Real.rpow_mul (div_pos hM hε).le]
          have h1 : q * -(1 / q) = -1 := by field_simp [hq.ne']
          rw [h1, Real.rpow_neg_one, inv_div]
        rw [hTq] at h
        have hle : C₁ * (ε / M) * A ≤ ε := by
          have hCA : C₁ * A ≤ M := by dsimp [M]; linarith
          calc C₁ * (ε / M) * A = (C₁ * A) * (ε / M) := by ring
            _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right hCA (div_pos hε hM).le
            _ = ε := mul_div_cancel₀ ε hM.ne'
        linarith
      have h0 : y = 0 := le_antisymm hy0 hy
      rw [h0]
      positivity
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let α : ℝ := 2 / (q * (β - 1))
      let T : ℝ := (A / B) ^ (2 / (β - 1))
      have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
      have h := hbound T hT
      have hT1 : T ^ (-(1 / q)) * A = A ^ (1 - α) * B ^ α := by
        dsimp only [T]
        rw [← Real.rpow_mul (div_pos hApos hBpos).le]
        have hexp : 2 / (β - 1) * -(1 / q) = -α := by
          dsimp only [α]; field_simp [hq.ne', hβ1.ne']
        rw [hexp, Real.div_rpow hApos.le hBpos.le, Real.rpow_neg hApos.le, Real.rpow_neg hBpos.le,
          div_inv_eq_mul]
        have hAeq : (A ^ α)⁻¹ * A = A ^ (1 - α) := by
          rw [← Real.rpow_neg hApos.le, mul_comm]
          conv_lhs => arg 1; rw [← Real.rpow_one A]
          rw [← Real.rpow_add hApos, sub_eq_add_neg]
        calc (A ^ α)⁻¹ * B ^ α * A = ((A ^ α)⁻¹ * A) * B ^ α := by ring
          _ = A ^ (1 - α) * B ^ α := by rw [hAeq]
      have hT2 : T ^ ((β - 1) / 2 - 1 / q) * B = A ^ (1 - α) * B ^ α := by
        dsimp only [T]
        rw [← Real.rpow_mul (div_pos hApos hBpos).le]
        have hexp : 2 / (β - 1) * ((β - 1) / 2 - 1 / q) = 1 - α := by
          dsimp only [α]; field_simp [hq.ne', hβ1.ne']
        rw [hexp, Real.div_rpow hApos.le hBpos.le]
        have hBeq : B / B ^ (1 - α) = B ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one B]
          rw [← Real.rpow_sub hBpos]
          ring_nf
        calc A ^ (1 - α) / B ^ (1 - α) * B = A ^ (1 - α) * (B / B ^ (1 - α)) := by ring
          _ = A ^ (1 - α) * B ^ α := by rw [hBeq]
      calc y ≤ C₁ * (T ^ (-(1 / q)) * A) + C₂ * (T ^ ((β - 1) / 2 - 1 / q) * B) := by linarith
        _ = C₁ * (A ^ (1 - α) * B ^ α) + C₂ * (A ^ (1 - α) * B ^ α) := by rw [hT1, hT2]
        _ = (C₁ + C₂) * A ^ (1 - α) * B ^ α := by ring

/-! ### Section 2: Fourier Continuity, Gaussian Tails, 1D IBP, and 2D Kernel Decay -/

private lemma continuous_fourier_of_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : R2 → E} (hf : Integrable f volume) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by
      change Continuous (fun p : R2 × R2 => inner ℝ p.1 p.2)
      exact continuous_inner) hf

private lemma continuous_fourierInv_of_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : R2 → E} (hf : Integrable f volume) : Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by
      change Continuous (fun p : R2 × R2 => -inner ℝ p.1 p.2)
      exact continuous_inner.neg) hf

private lemma poly_gaussian_le_inv_one_add_sq (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
      (1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) ≤ C * (1 + s ^ 2)⁻¹ := by
  let M : ℕ := N + 1
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
    have : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  let C : ℝ := ((M.factorial : ℝ) + 1) * 2 ^ M
  refine ⟨C, by positivity, fun s => ?_⟩
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have h1 : (1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) * (1 + s ^ 2) =
      (1 + s ^ 2) ^ M * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) := by
    dsimp [M]; rw [pow_succ]; ring
  rw [h1]
  have hpow : (1 + s ^ 2) ^ M ≤ 2 ^ M * (1 + (s ^ 2) ^ M) := by
    by_cases hs : s ^ 2 ≤ 1
    · calc (1 + s ^ 2) ^ M ≤ (1 + 1) ^ M := by gcongr
        _ = 2 ^ M * 1 := by ring
        _ ≤ 2 ^ M * (1 + (s ^ 2) ^ M) := by
          have : 0 ≤ (s ^ 2) ^ M := by positivity
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
    · push Not at hs
      calc (1 + s ^ 2) ^ M ≤ (s ^ 2 + s ^ 2) ^ M := by gcongr
        _ = 2 ^ M * (s ^ 2) ^ M := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ M * (1 + (s ^ 2) ^ M) := by
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
  have hexp1 : 1 ≤ Real.exp (4 * Real.pi ^ 2 * s ^ 2) :=
    Real.one_le_exp (by positivity)
  have hexp2 : (s ^ 2) ^ M / (M.factorial : ℝ) ≤ Real.exp (4 * Real.pi ^ 2 * s ^ 2) := by
    have hle : (s ^ 2) ^ M ≤ (4 * Real.pi ^ 2 * s ^ 2) ^ M := by
      gcongr
      nlinarith [sq_nonneg s]
    calc (s ^ 2) ^ M / (M.factorial : ℝ)
        ≤ (4 * Real.pi ^ 2 * s ^ 2) ^ M / (M.factorial : ℝ) := by gcongr
      _ ≤ Real.exp (4 * Real.pi ^ 2 * s ^ 2) :=
          Real.pow_div_factorial_le_exp _ (by positivity) M
  have hsum : 1 + (s ^ 2) ^ M ≤ ((M.factorial : ℝ) + 1) * Real.exp (4 * Real.pi ^ 2 * s ^ 2) := by
    have hfac : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have h2 : (s ^ 2) ^ M ≤ (M.factorial : ℝ) * Real.exp (4 * Real.pi ^ 2 * s ^ 2) := by
      have := (div_le_iff₀ hfac).mp hexp2
      linarith
    nlinarith
  have htot : (1 + s ^ 2) ^ M ≤ C * Real.exp (4 * Real.pi ^ 2 * s ^ 2) := by
    calc (1 + s ^ 2) ^ M ≤ 2 ^ M * (1 + (s ^ 2) ^ M) := hpow
      _ ≤ 2 ^ M * (((M.factorial : ℝ) + 1) * Real.exp (4 * Real.pi ^ 2 * s ^ 2)) := by gcongr
      _ = C * Real.exp (4 * Real.pi ^ 2 * s ^ 2) := by dsimp [C]; ring
  calc (1 + s ^ 2) ^ M * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))
      ≤ C * Real.exp (4 * Real.pi ^ 2 * s ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) := by
        gcongr
    _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integrable_poly_gaussian_1d (N : ℕ) :
    Integrable (fun s : ℝ => (1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))) volume := by
  obtain ⟨C, _, hC⟩ := poly_gaussian_le_inv_one_add_sq N
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC s

private lemma tendsto_poly_gaussian_zero_atTop (N : ℕ) :
    Tendsto (fun s : ℝ => (1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := poly_gaussian_le_inv_one_add_sq N
  refine squeeze_zero (fun s => by positivity) hC ?_
  have hsq : Tendsto (fun s : ℝ => 1 + s ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul C

private lemma tendsto_poly_gaussian_zero_atBot (N : ℕ) :
    Tendsto (fun s : ℝ => (1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))) atBot (𝓝 0) := by
  have hcomp := (tendsto_poly_gaussian_zero_atTop N).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using hcomp

private noncomputable def eR2 : (ℝ × ℝ) ≃ᵐ R2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_eR2 : MeasurePreserving eR2 (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma eR2_apply_0 (a b : ℝ) : eR2 (a, b) 0 = a := by
  simp [eR2, MeasurableEquiv.finTwoArrow]

private lemma eR2_apply_1 (a b : ℝ) : eR2 (a, b) 1 = b := by
  simp [eR2, MeasurableEquiv.finTwoArrow]

private lemma norm_sq_eR2 (a b : ℝ) : ‖eR2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, eR2_apply_0, eR2_apply_1]

private lemma inner_eR2 (z : R2) (a b : ℝ) :
    inner ℝ (eR2 (a, b)) z = a * z 0 + b * z 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, eR2_apply_0, eR2_apply_1, mul_comm]

private lemma integrable_poly_gaussian_2d (N : ℕ) :
    Integrable (fun ξ : R2 => (1 + ‖ξ‖ ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) volume := by
  have h1 := integrable_poly_gaussian_1d N
  have hprod : Integrable (fun p : ℝ × ℝ =>
      ((1 + p.1 ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * p.1 ^ 2))) *
      ((1 + p.2 ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * p.2 ^ 2)))) (volume.prod volume) :=
    h1.mul_prod h1
  have hpull : Integrable (fun p : ℝ × ℝ =>
      (1 + ‖eR2 p‖ ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * ‖eR2 p‖ ^ 2))) (volume.prod volume) := by
    refine hprod.mono' (by fun_prop) (Eventually.of_forall fun ⟨a, b⟩ => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_sq_eR2]
    have hle : 1 + (a ^ 2 + b ^ 2) ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hexp : Real.exp (-(4 * Real.pi ^ 2 * (a ^ 2 + b ^ 2))) =
        Real.exp (-(4 * Real.pi ^ 2 * a ^ 2)) * Real.exp (-(4 * Real.pi ^ 2 * b ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hpow : (1 + (a ^ 2 + b ^ 2)) ^ N ≤ (1 + a ^ 2) ^ N * (1 + b ^ 2) ^ N := by
      rw [← mul_pow]; gcongr
    have he1 : 0 ≤ Real.exp (-(4 * Real.pi ^ 2 * a ^ 2)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp (-(4 * Real.pi ^ 2 * b ^ 2)) := (Real.exp_pos _).le
    calc (1 + (a ^ 2 + b ^ 2)) ^ N *
            (Real.exp (-(4 * Real.pi ^ 2 * a ^ 2)) * Real.exp (-(4 * Real.pi ^ 2 * b ^ 2)))
        ≤ ((1 + a ^ 2) ^ N * (1 + b ^ 2) ^ N) *
            (Real.exp (-(4 * Real.pi ^ 2 * a ^ 2)) * Real.exp (-(4 * Real.pi ^ 2 * b ^ 2))) := by
          gcongr
      _ = ((1 + a ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * a ^ 2))) *
            ((1 + b ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * b ^ 2))) := by ring
  exact (measurePreserving_eR2.integrable_comp_emb eR2.measurableEmbedding).mp hpull

private lemma fourier_ibp_1d {g g' : ℝ → ℂ} (a : ℝ)
    (hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s)
    (hg : Integrable g volume) (hg' : Integrable g' volume)
    (htop : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0)) :
    ∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g' s =
      -(↑(2 * Real.pi * a) * Complex.I) *
        ∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g s := by
  let c : ℂ := ↑(2 * Real.pi * a) * Complex.I
  let e : ℝ → ℂ := fun s => Complex.exp (↑(2 * Real.pi * a * s) * Complex.I)
  have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have he_deriv : ∀ s : ℝ, HasDerivAt e (c * e s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => (↑(2 * Real.pi * a * t) : ℂ) * Complex.I) c s := by
      have hr : HasDerivAt (fun t : ℝ => 2 * Real.pi * a * t) (2 * Real.pi * a) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * a)
      exact (hr.ofReal_comp).mul_const Complex.I
    simpa [e, mul_comm] using h1.cexp
  have hprod_deriv : ∀ s : ℝ, HasDerivAt (fun t => e t * g t) (c * (e s * g s) + e s * g' s) s := by
    intro s
    exact ((he_deriv s).fun_mul (hderiv s)).congr_deriv (by ring)
  have hInt_eg : Integrable (fun s => e s * g s) volume := by
    refine hg.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hg.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    simp [he_norm s]
  have hInt_eg' : Integrable (fun s => e s * g' s) volume := by
    refine hg'.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hg'.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    simp [he_norm s]
  have hInt_tot : Integrable (fun s => c * (e s * g s) + e s * g' s) volume :=
    (hInt_eg.const_mul c).add hInt_eg'
  have hftc : ∀ R : ℝ,
      ∫ s in (-R)..R, (c * (e s * g s) + e s * g' s) = e R * g R - e (-R) * g (-R) := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprod_deriv s)
      (hInt_tot.intervalIntegrable)
  have htend1 : Tendsto (fun R : ℝ => ∫ s in (-R)..R, (c * (e s * g s) + e s * g' s)) atTop
      (𝓝 (∫ s : ℝ, (c * (e s * g s) + e s * g' s))) :=
    intervalIntegral_tendsto_integral hInt_tot tendsto_neg_atTop_atBot tendsto_id
  have htend_pos : Tendsto (fun R : ℝ => e R * g R) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_zero_iff_norm_tendsto_zero.mp htop
    simpa [he_norm] using h
  have htend_neg : Tendsto (fun R : ℝ => e (-R) * g (-R)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_zero_iff_norm_tendsto_zero.mp (hbot.comp tendsto_neg_atTop_atBot)
    simpa [Function.comp_def, he_norm] using h
  have htend2 : Tendsto (fun R : ℝ => ∫ s in (-R)..R, (c * (e s * g s) + e s * g' s)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun R : ℝ => e R * g R - e (-R) * g (-R)) atTop (𝓝 (0 - 0)) :=
      htend_pos.sub htend_neg
    simp only [sub_zero] at hsub
    exact hsub.congr fun R => (hftc R).symm
  have hzero : ∫ s : ℝ, (c * (e s * g s) + e s * g' s) = 0 := tendsto_nhds_unique htend1 htend2
  rw [integral_add (hInt_eg.const_mul c) hInt_eg', integral_const_mul] at hzero
  linear_combination hzero

private lemma fourier_ibp_1d_three {g g₁ g₂ g₃ : ℝ → ℂ} (a : ℝ)
    (hd1 : ∀ s, HasDerivAt g (g₁ s) s)
    (hd2 : ∀ s, HasDerivAt g₁ (g₂ s) s)
    (hd3 : ∀ s, HasDerivAt g₂ (g₃ s) s)
    (hi0 : Integrable g volume) (hi1 : Integrable g₁ volume)
    (hi2 : Integrable g₂ volume) (hi3 : Integrable g₃ volume)
    (ht0 : Tendsto g atTop (𝓝 0)) (hb0 : Tendsto g atBot (𝓝 0))
    (ht1 : Tendsto g₁ atTop (𝓝 0)) (hb1 : Tendsto g₁ atBot (𝓝 0))
    (ht2 : Tendsto g₂ atTop (𝓝 0)) (hb2 : Tendsto g₂ atBot (𝓝 0)) :
    (2 * Real.pi * |a|) ^ 3 *
      ‖∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g s‖ ≤
      ∫ s : ℝ, ‖g₃ s‖ := by
  have h1 := fourier_ibp_1d a hd1 hi0 hi1 ht0 hb0
  have h2 := fourier_ibp_1d a hd2 hi1 hi2 ht1 hb1
  have h3 := fourier_ibp_1d a hd3 hi2 hi3 ht2 hb2
  have hcomb : ∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g₃ s =
      (-(↑(2 * Real.pi * a) * Complex.I)) ^ 3 *
        ∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g s := by
    rw [h3, h2, h1]; ring
  have hnorm_c : ‖(-(↑(2 * Real.pi * a) * Complex.I)) ^ 3‖ = (2 * Real.pi * |a|) ^ 3 := by
    rw [norm_pow, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  calc (2 * Real.pi * |a|) ^ 3 *
        ‖∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g s‖
      = ‖(-(↑(2 * Real.pi * a) * Complex.I)) ^ 3 *
          ∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g s‖ := by
        rw [norm_mul, hnorm_c]
    _ = ‖∫ s : ℝ, Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g₃ s‖ := by rw [← hcomb]
    _ ≤ ∫ s : ℝ, ‖Complex.exp (↑(2 * Real.pi * a * s) * Complex.I) * g₃ s‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, ‖g₃ s‖ := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma inv_one_add_cube_le_rpow (z : R2) :
    (1 + ‖z‖ ^ 2) ^ (3 / 2 : ℝ) ≤
      6 * (1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3) := by
  let M : ℝ := max 1 (max |z 0| |z 1|)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hz0 : |z 0| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hz1 : |z 1| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hnorm : 1 + ‖z‖ ^ 2 ≤ 3 * M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    have h0 : |z 0| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (z 0)]
    have h1 : |z 1| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (z 1)]
    nlinarith [sq_nonneg M]
  have h3pow : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
    have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 6 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
  have hM3 : M ^ 3 ≤ 1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3 := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h0 : |z 0| ^ 3 ≤ (2 * Real.pi * |z 0|) ^ 3 := by
      gcongr; nlinarith [abs_nonneg (z 0)]
    have h1 : |z 1| ^ 3 ≤ (2 * Real.pi * |z 1|) ^ 3 := by
      gcongr; nlinarith [abs_nonneg (z 1)]
    have hmax : M = 1 ∨ M = |z 0| ∨ M = |z 1| := by
      rcases max_choice 1 (max |z 0| |z 1|) with h | h
      · exact Or.inl h
      · rcases max_choice |z 0| |z 1| with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmax with h | h | h
    · rw [h]; nlinarith [pow_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg (z 0))) 3,
        pow_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg (z 1))) 3]
    · rw [h]; nlinarith [pow_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg (z 1))) 3]
    · rw [h]; nlinarith [pow_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg (z 0))) 3]
  calc (1 + ‖z‖ ^ 2) ^ (3 / 2 : ℝ)
      ≤ (3 * M ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hnorm (by positivity)
    _ = 3 ^ (3 / 2 : ℝ) * (M ^ 2) ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ = 3 ^ (3 / 2 : ℝ) * M ^ 3 := by
        congr 1
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hMpos.le]
        norm_num
    _ ≤ 6 * M ^ 3 := by gcongr
    _ ≤ 6 * (1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3) := by gcongr

private lemma kernel_decay_from_ibp {H H0₁ H0₂ H0₃ H1₁ H1₂ H1₃ : R2 → ℂ} {q' : ℝ}
    (hH_cont : Continuous H)
    (hiH : Integrable H volume)
    (hi0₁ : Integrable H0₁ volume) (hi0₂ : Integrable H0₂ volume) (hi0₃ : Integrable H0₃ volume)
    (hi1₁ : Integrable H1₁ volume) (hi1₂ : Integrable H1₂ volume) (hi1₃ : Integrable H1₃ volume)
    (hd0_1 : ∀ a b, HasDerivAt (fun s => H (eR2 (s, b))) (H0₁ (eR2 (a, b))) a)
    (hd0_2 : ∀ a b, HasDerivAt (fun s => H0₁ (eR2 (s, b))) (H0₂ (eR2 (a, b))) a)
    (hd0_3 : ∀ a b, HasDerivAt (fun s => H0₂ (eR2 (s, b))) (H0₃ (eR2 (a, b))) a)
    (hd1_1 : ∀ a b, HasDerivAt (fun s => H (eR2 (a, s))) (H1₁ (eR2 (a, b))) b)
    (hd1_2 : ∀ a b, HasDerivAt (fun s => H1₁ (eR2 (a, s))) (H1₂ (eR2 (a, b))) b)
    (hd1_3 : ∀ a b, HasDerivAt (fun s => H1₂ (eR2 (a, s))) (H1₃ (eR2 (a, b))) b)
    (ht0_0 : ∀ b, Tendsto (fun s => H (eR2 (s, b))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H (eR2 (s, b))) atBot (𝓝 0))
    (ht0_1 : ∀ b, Tendsto (fun s => H0₁ (eR2 (s, b))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H0₁ (eR2 (s, b))) atBot (𝓝 0))
    (ht0_2 : ∀ b, Tendsto (fun s => H0₂ (eR2 (s, b))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H0₂ (eR2 (s, b))) atBot (𝓝 0))
    (ht1_0 : ∀ a, Tendsto (fun s => H (eR2 (a, s))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H (eR2 (a, s))) atBot (𝓝 0))
    (ht1_1 : ∀ a, Tendsto (fun s => H1₁ (eR2 (a, s))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H1₁ (eR2 (a, s))) atBot (𝓝 0))
    (ht1_2 : ∀ a, Tendsto (fun s => H1₂ (eR2 (a, s))) atTop (𝓝 0) ∧
                  Tendsto (fun s => H1₂ (eR2 (a, s))) atBot (𝓝 0))
    (hq' : 1 < q') :
    Integrable (𝓕⁻ H) volume ∧
    𝓕 (𝓕⁻ H) = H ∧
    eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume < ⊤ := by
  let M : ℝ := (∫ ξ : R2, ‖H ξ‖) + (∫ ξ : R2, ‖H0₃ ξ‖) + (∫ ξ : R2, ‖H1₃ ξ‖)
  have hcomp : ∀ {f : R2 → ℂ}, Integrable f volume →
      Integrable (fun p : ℝ × ℝ => f (eR2 p)) (volume.prod volume) := fun hf =>
    (measurePreserving_eR2.integrable_comp_emb eR2.measurableEmbedding).mpr hf
  have hH_prod := hcomp hiH
  have h0₁_prod := hcomp hi0₁
  have h0₂_prod := hcomp hi0₂
  have h0₃_prod := hcomp hi0₃
  have h1₁_prod := hcomp hi1₁
  have h1₂_prod := hcomp hi1₂
  have h1₃_prod := hcomp hi1₃
  have hK_b0 : ∀ z : R2, ‖𝓕⁻ H z‖ ≤ ∫ ξ : R2, ‖H ξ‖ := by
    intro z
    rw [Real.fourierInv_eq']
    calc ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • H ξ‖
        ≤ ∫ ξ : R2, ‖Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • H ξ‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ ξ : R2, ‖H ξ‖ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hK_b1 : ∀ z : R2, (2 * Real.pi * |z 0|) ^ 3 * ‖𝓕⁻ H z‖ ≤ ∫ ξ : R2, ‖H0₃ ξ‖ := by
    intro z
    rw [Real.fourierInv_eq']
    have hpull : ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • H ξ =
        ∫ p : ℝ × ℝ, Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) *
          H (eR2 p) ∂(volume.prod volume) := by
      rw [← measurePreserving_eR2.integral_comp eR2.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => ?_)
      simp [inner_eR2]
    rw [hpull]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) * H (eR2 p))
        (volume.prod volume) := by
      refine hH_prod.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hH_prod.aestronglyMeasurable)
        (Eventually.of_forall fun ⟨a, b⟩ => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hswap : ∫ p : ℝ × ℝ, Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) *
          H (eR2 p) ∂(volume.prod volume) =
        ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
          ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b)) := by
      rw [integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hswap]
    have hstep : ∀ᵐ b : ℝ ∂volume,
        (2 * Real.pi * |z 0|) ^ 3 *
          ‖Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
            ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b))‖ ≤
        ∫ a : ℝ, ‖H0₃ (eR2 (a, b))‖ := by
      filter_upwards [hH_prod.prod_left_ae, h0₁_prod.prod_left_ae, h0₂_prod.prod_left_ae,
        h0₃_prod.prod_left_ae] with b hb0 hb1 hb2 hb3
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact fourier_ibp_1d_three (z 0) (fun a => hd0_1 a b) (fun a => hd0_2 a b)
        (fun a => hd0_3 a b) hb0 hb1 hb2 hb3 (ht0_0 b).1 (ht0_0 b).2 (ht0_1 b).1 (ht0_1 b).2
        (ht0_2 b).1 (ht0_2 b).2
    have hint_lhs : Integrable (fun b : ℝ =>
        ‖Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
          ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b))‖) volume := by
      have h1 : Integrable (fun b : ℝ => ∫ a : ℝ,
          Complex.exp (↑(2 * Real.pi * (a * z 0 + b * z 1)) * Complex.I) * H (eR2 (a, b))) volume :=
        hprod_int.integral_prod_right
      have heq : ∀ b : ℝ,
          Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
            ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b)) =
          ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * (a * z 0 + b * z 1)) * Complex.I) * H (eR2 (a, b)) := by
        intro b
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact h1.norm.congr (Eventually.of_forall fun b => by dsimp only; rw [heq b])
    calc (2 * Real.pi * |z 0|) ^ 3 *
          ‖∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
            ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b))‖
        ≤ (2 * Real.pi * |z 0|) ^ 3 *
          ∫ b : ℝ, ‖Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
            ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b))‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = ∫ b : ℝ, (2 * Real.pi * |z 0|) ^ 3 *
            ‖Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) *
              ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) * H (eR2 (a, b))‖ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ b : ℝ, ∫ a : ℝ, ‖H0₃ (eR2 (a, b))‖ :=
          integral_mono_ae (hint_lhs.const_mul _) h0₃_prod.norm.integral_prod_right hstep
      _ = ∫ p : ℝ × ℝ, ‖H0₃ (eR2 p)‖ ∂(volume.prod volume) := (integral_prod_symm _ h0₃_prod.norm).symm
      _ = ∫ ξ : R2, ‖H0₃ ξ‖ :=
          measurePreserving_eR2.integral_comp eR2.measurableEmbedding (fun ξ => ‖H0₃ ξ‖)
  have hK_b2 : ∀ z : R2, (2 * Real.pi * |z 1|) ^ 3 * ‖𝓕⁻ H z‖ ≤ ∫ ξ : R2, ‖H1₃ ξ‖ := by
    intro z
    rw [Real.fourierInv_eq']
    have hpull : ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • H ξ =
        ∫ p : ℝ × ℝ, Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) *
          H (eR2 p) ∂(volume.prod volume) := by
      rw [← measurePreserving_eR2.integral_comp eR2.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => ?_)
      simp [inner_eR2]
    rw [hpull]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) * H (eR2 p))
        (volume.prod volume) := by
      refine hH_prod.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hH_prod.aestronglyMeasurable)
        (Eventually.of_forall fun ⟨a, b⟩ => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hswap : ∫ p : ℝ × ℝ, Complex.exp (↑(2 * Real.pi * (p.1 * z 0 + p.2 * z 1)) * Complex.I) *
          H (eR2 p) ∂(volume.prod volume) =
        ∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
          ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b)) := by
      rw [integral_prod _ hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hswap]
    have hstep : ∀ᵐ a : ℝ ∂volume,
        (2 * Real.pi * |z 1|) ^ 3 *
          ‖Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
            ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b))‖ ≤
        ∫ b : ℝ, ‖H1₃ (eR2 (a, b))‖ := by
      filter_upwards [hH_prod.prod_right_ae, h1₁_prod.prod_right_ae, h1₂_prod.prod_right_ae,
        h1₃_prod.prod_right_ae] with a ha0 ha1 ha2 ha3
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact fourier_ibp_1d_three (z 1) (fun b => hd1_1 a b) (fun b => hd1_2 a b)
        (fun b => hd1_3 a b) ha0 ha1 ha2 ha3 (ht1_0 a).1 (ht1_0 a).2 (ht1_1 a).1 (ht1_1 a).2
        (ht1_2 a).1 (ht1_2 a).2
    have hint_lhs : Integrable (fun a : ℝ =>
        ‖Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
          ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b))‖) volume := by
      have h1 : Integrable (fun a : ℝ => ∫ b : ℝ,
          Complex.exp (↑(2 * Real.pi * (a * z 0 + b * z 1)) * Complex.I) * H (eR2 (a, b))) volume :=
        hprod_int.integral_prod_left
      have heq : ∀ a : ℝ,
          Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
            ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b)) =
          ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * (a * z 0 + b * z 1)) * Complex.I) * H (eR2 (a, b)) := by
        intro a
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact h1.norm.congr (Eventually.of_forall fun a => by dsimp only; rw [heq a])
    calc (2 * Real.pi * |z 1|) ^ 3 *
          ‖∫ a : ℝ, Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
            ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b))‖
        ≤ (2 * Real.pi * |z 1|) ^ 3 *
          ∫ a : ℝ, ‖Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
            ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b))‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = ∫ a : ℝ, (2 * Real.pi * |z 1|) ^ 3 *
            ‖Complex.exp (↑(2 * Real.pi * z 0 * a) * Complex.I) *
              ∫ b : ℝ, Complex.exp (↑(2 * Real.pi * z 1 * b) * Complex.I) * H (eR2 (a, b))‖ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ a : ℝ, ∫ b : ℝ, ‖H1₃ (eR2 (a, b))‖ :=
          integral_mono_ae (hint_lhs.const_mul _) h1₃_prod.norm.integral_prod_left hstep
      _ = ∫ p : ℝ × ℝ, ‖H1₃ (eR2 p)‖ ∂(volume.prod volume) := (integral_prod _ h1₃_prod.norm).symm
      _ = ∫ ξ : R2, ‖H1₃ ξ‖ :=
          measurePreserving_eR2.integral_comp eR2.measurableEmbedding (fun ξ => ‖H1₃ ξ‖)
  have hK_decay : ∀ z : R2, ‖𝓕⁻ H z‖ ≤ (6 * M) * (1 + ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro z
    have hmul : (1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3) * ‖𝓕⁻ H z‖ ≤ M := by
      have h0 := hK_b0 z; have h1 := hK_b1 z; have h2 := hK_b2 z
      dsimp [M]; linarith
    have hinv := inv_one_add_cube_le_rpow z
    have hpos : 0 < (1 + ‖z‖ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖𝓕⁻ H z‖ * (1 + ‖z‖ ^ 2) ^ (3 / 2 : ℝ)
        ≤ ‖𝓕⁻ H z‖ * (6 * (1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3)) := by
          gcongr
      _ = 6 * ((1 + (2 * Real.pi * |z 0|) ^ 3 + (2 * Real.pi * |z 1|) ^ 3) * ‖𝓕⁻ H z‖) := by ring
      _ ≤ 6 * M := by gcongr
  have hK_cont : Continuous (𝓕⁻ H) := continuous_fourierInv_of_integrable hiH
  have hdom : Integrable (fun z : R2 => (1 + ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ))) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := R2) (μ := volume) (r := (3 : ℝ))
      (by simp; norm_num)
    simpa [neg_div] using h
  have hiK : Integrable (𝓕⁻ H) volume :=
    (hdom.const_mul (6 * M)).mono' hK_cont.aestronglyMeasurable (Eventually.of_forall hK_decay)
  have hiFH : Integrable (𝓕 H) volume := by
    have heq : 𝓕 H = fun z => 𝓕⁻ H (-z) := by
      ext z
      rw [Real.fourier_eq', Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [inner_neg_right]
    rw [heq]
    exact hiK.comp_neg
  have hinv_eq : 𝓕 (𝓕⁻ H) = H := hH_cont.fourier_fourierInv_eq hiH hiFH
  have hLp : eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume < ⊤ := by
    have hq'0 : ENNReal.ofReal q' ≠ 0 := by simp; linarith
    have hq'top : ENNReal.ofReal q' ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'top, ENNReal.toReal_ofReal (by linarith)]
    have hpow_int : Integrable (fun z : R2 => ‖𝓕⁻ H z‖ ^ q') volume := by
      let B0 : ℝ := ∫ ξ : R2, ‖H ξ‖
      refine (hiK.norm.const_mul (B0 ^ (q' - 1))).mono'
        (hK_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hz : ‖𝓕⁻ H z‖ = 0
      · rw [hz, Real.zero_rpow (by linarith)]; positivity
      · have hpos : 0 < ‖𝓕⁻ H z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        have hq'm : 0 ≤ q' - 1 := by linarith
        have hpow_le : ‖𝓕⁻ H z‖ ^ (q' - 1) ≤ B0 ^ (q' - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (hK_b0 z) hq'm
        calc ‖𝓕⁻ H z‖ ^ q' = ‖𝓕⁻ H z‖ ^ (q' - 1) * ‖𝓕⁻ H z‖ := by
              conv_lhs => rw [show q' = (q' - 1) + 1 by ring]
              rw [Real.rpow_add hpos, Real.rpow_one]
          _ ≤ B0 ^ (q' - 1) * ‖𝓕⁻ H z‖ :=
              mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    have hlt : ∫⁻ z : R2, ‖𝓕⁻ H z‖ₑ ^ q' < ⊤ := by
      have heq : (∫⁻ z : R2, ‖𝓕⁻ H z‖ₑ ^ q') = ∫⁻ z : R2, ENNReal.ofReal (‖𝓕⁻ H z‖ ^ q') := by
        refine lintegral_congr fun z => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
      rw [heq]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
        Real.rpow_nonneg (norm_nonneg _) _)).mp hpow_int.2
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  exact ⟨hiK, hinv_eq, hLp⟩

/-! ### Section 3: Gaussian Product-Rule Helper & Verification for `phi1` and `psi1` -/

private lemma hasDerivAt_mul_gaussian {p p₁ p₂ p₃ : ℝ → ℝ} (c : ℝ)
    (hd1 : ∀ s, HasDerivAt p (p₁ s) s)
    (hd2 : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hd3 : ∀ s, HasDerivAt p₂ (p₃ s) s) :
    let E : ℝ → ℝ := fun s => Real.exp (-(4 * Real.pi ^ 2 * (s ^ 2 + c ^ 2)))
    let α : ℝ := 8 * Real.pi ^ 2
    let g₁ : ℝ → ℝ := fun s => (p₁ s - α * s * p s) * E s
    let g₂ : ℝ → ℝ := fun s => (p₂ s - 2 * α * s * p₁ s + ((α * s) ^ 2 - α) * p s) * E s
    let g₃ : ℝ → ℝ := fun s =>
      (p₃ s - 3 * α * s * p₂ s + 3 * ((α * s) ^ 2 - α) * p₁ s +
        (-(α * s) ^ 3 + 3 * α ^ 2 * s) * p s) * E s
    (∀ s, HasDerivAt (fun t => p t * E t) (g₁ s) s) ∧
    (∀ s, HasDerivAt g₁ (g₂ s) s) ∧
    (∀ s, HasDerivAt g₂ (g₃ s) s) := by
  intro E α g₁ g₂ g₃
  have hE : ∀ s, HasDerivAt E (-(α * s) * E s) s := by
    intro s
    have harg : HasDerivAt (fun t : ℝ => -(4 * Real.pi ^ 2 * (t ^ 2 + c ^ 2))) (-(α * s)) s := by
      have hsq := ((hasDerivAt_id s).pow 2).add_const (c ^ 2)
      exact (hsq.const_mul (4 * Real.pi ^ 2)).neg.congr_deriv (by dsimp [α]; ring)
    simpa [E, mul_comm] using harg.exp
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((hd1 s).fun_mul (hE s)).congr_deriv (by ring)
  · have hq : HasDerivAt (fun t => p₁ t - α * t * p t)
        (p₂ s - α * p s - α * s * p₁ s) s := by
      have hlin : HasDerivAt (fun t : ℝ => α * t) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      exact ((hd2 s).fun_sub (hlin.fun_mul (hd1 s))).congr_deriv (by ring)
    exact (hq.fun_mul (hE s)).congr_deriv (by ring)
  · have hq : HasDerivAt (fun t => p₂ t - 2 * α * t * p₁ t + ((α * t) ^ 2 - α) * p t)
        (p₃ s - 2 * α * p₁ s - 2 * α * s * p₂ s +
          (2 * α ^ 2 * s) * p s + ((α * s) ^ 2 - α) * p₁ s) s := by
      have hlin1 : HasDerivAt (fun t : ℝ => 2 * α * t) (2 * α) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * α)
      have hlin2 : HasDerivAt (fun t : ℝ => (α * t) ^ 2 - α) (2 * α ^ 2 * s) s := by
        have hl : HasDerivAt (fun t : ℝ => α * t) α s := by
          simpa using (hasDerivAt_id s).const_mul α
        exact ((hl.pow 2).sub_const α).congr_deriv (by ring)
      exact (((hd3 s).fun_sub (hlin1.fun_mul (hd2 s))).fun_add
        (hlin2.fun_mul (hd1 s))).congr_deriv (by ring)
    exact (hq.fun_mul (hE s)).congr_deriv (by ring)

private lemma hasDerivAt_sq_add_rpow (c γ : ℝ) (hγ : 1 < γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s ^ 2 + c ^ 2) ^ γ)
      (2 * γ * t * (t ^ 2 + c ^ 2) ^ (γ - 1)) t := by
  by_cases h0 : t ^ 2 + c ^ 2 = 0
  · have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    subst ht0; subst hc0
    simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun s : ℝ => |s| ^ (2 * γ - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 := (Real.continuousAt_rpow_const (0 : ℝ) (2 * γ - 1) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h2
      exact h2.comp h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (Eventually.of_forall fun s => ?_) htend
    by_cases hs : s = 0
    · subst hs; simp [Real.zero_rpow (by linarith : 2 * γ - 1 ≠ 0)]
    · have hpos : 0 < |s| := abs_pos.mpr hs
      have hzero : ((0 : ℝ) ^ 2) ^ γ = 0 := by
        rw [zero_pow (by norm_num : 2 ≠ 0), Real.zero_rpow (by linarith)]
      simp only [zero_add, hzero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_abs, abs_mul, abs_inv]
      rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg s) _), ← sq_abs s,
        ← Real.rpow_natCast |s| 2, ← Real.rpow_mul hpos.le]
      have h1 : |s|⁻¹ * |s| ^ ((2 : ℕ) * γ) = |s| ^ (2 * γ - 1) := by
        rw [← Real.rpow_neg_one |s|, ← Real.rpow_add hpos]
        push_cast; ring_nf
      rw [h1]
  · have harg : HasDerivAt (fun s : ℝ => s ^ 2 + c ^ 2) (2 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      exact hsq.add_const (c ^ 2)
    have hrpow := (Real.hasDerivAt_rpow_const (p := γ) (x := t ^ 2 + c ^ 2) (Or.inl h0)).comp t harg
    exact hrpow.congr_deriv (by ring)

private lemma hasDerivAt_sq_add_nat_three (c : ℝ) (m : ℕ) :
    let p : ℝ → ℝ := fun s => (s ^ 2 + c ^ 2) ^ m
    let p₁ : ℝ → ℝ := fun s => 2 * (m : ℝ) * s * (s ^ 2 + c ^ 2) ^ (m - 1)
    let p₂ : ℝ → ℝ := fun s =>
      2 * (m : ℝ) * (s ^ 2 + c ^ 2) ^ (m - 1) +
      4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s ^ 2 * (s ^ 2 + c ^ 2) ^ (m - 2)
    let p₃ : ℝ → ℝ := fun s =>
      12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s * (s ^ 2 + c ^ 2) ^ (m - 2) +
      8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * s ^ 3 * (s ^ 2 + c ^ 2) ^ (m - 3)
    (∀ s, HasDerivAt p (p₁ s) s) ∧
    (∀ s, HasDerivAt p₁ (p₂ s) s) ∧
    (∀ s, HasDerivAt p₂ (p₃ s) s) := by
  intro p p₁ p₂ p₃
  have hpow : ∀ (n : ℕ) (s : ℝ),
      HasDerivAt (fun t : ℝ => (t ^ 2 + c ^ 2) ^ n) (2 * (n : ℝ) * s * (s ^ 2 + c ^ 2) ^ (n - 1)) s := by
    intro n s
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have harg : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * s) s := hsq.add_const (c ^ 2)
    exact (harg.pow n).congr_deriv (by ring)
  refine ⟨fun s => hpow m s, fun s => ?_, fun s => ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ => 2 * (m : ℝ) * t) (2 * (m : ℝ)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * (m : ℝ))
    have hsub : m - 1 - 1 = m - 2 := by omega
    refine (hlin.fun_mul (hpow (m - 1) s)).congr_deriv ?_
    dsimp [p₂]; rw [hsub]; ring
  · have h1 := (hpow (m - 1) s).const_mul (2 * (m : ℝ))
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have h2l : HasDerivAt (fun t : ℝ => 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ 2)
        (8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s) s :=
      (hsq.const_mul (4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ))).congr_deriv (by ring)
    have h2 := h2l.fun_mul (hpow (m - 2) s)
    have hsub : m - 1 - 1 = m - 2 := by omega
    have hsub2 : m - 2 - 1 = m - 3 := by omega
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp [p₃]; rw [hsub, hsub2]; ring

private lemma hasDerivAt_sq_add_rpow_three (c γ : ℝ) (hγ : 3 < γ) :
    let p : ℝ → ℝ := fun s => (s ^ 2 + c ^ 2) ^ γ
    let p₁ : ℝ → ℝ := fun s => 2 * γ * s * (s ^ 2 + c ^ 2) ^ (γ - 1)
    let p₂ : ℝ → ℝ := fun s =>
      2 * γ * (s ^ 2 + c ^ 2) ^ (γ - 1) +
      4 * γ * (γ - 1) * s ^ 2 * (s ^ 2 + c ^ 2) ^ (γ - 2)
    let p₃ : ℝ → ℝ := fun s =>
      12 * γ * (γ - 1) * s * (s ^ 2 + c ^ 2) ^ (γ - 2) +
      8 * γ * (γ - 1) * (γ - 2) * s ^ 3 * (s ^ 2 + c ^ 2) ^ (γ - 3)
    (∀ s, HasDerivAt p (p₁ s) s) ∧
    (∀ s, HasDerivAt p₁ (p₂ s) s) ∧
    (∀ s, HasDerivAt p₂ (p₃ s) s) := by
  intro p p₁ p₂ p₃
  have hd1 := hasDerivAt_sq_add_rpow c γ (by linarith)
  have hd2 := hasDerivAt_sq_add_rpow c (γ - 1) (by linarith)
  have hd3 := hasDerivAt_sq_add_rpow c (γ - 2) (by linarith)
  refine ⟨hd1, fun s => ?_, fun s => ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ => 2 * γ * t) (2 * γ) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * γ)
    refine (hlin.fun_mul (hd2 s)).congr_deriv ?_
    dsimp [p₂]; ring_nf
  · have h1 := (hd2 s).const_mul (2 * γ)
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have h2l : HasDerivAt (fun t : ℝ => 4 * γ * (γ - 1) * t ^ 2) (8 * γ * (γ - 1) * s) s :=
      (hsq.const_mul (4 * γ * (γ - 1))).congr_deriv (by ring)
    have h2 := h2l.fun_mul (hd3 s)
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp [p₃]; ring_nf

private noncomputable def phi1 (m : ℕ) (ξ : R2) : ℂ :=
  ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m / (m.factorial : ℝ)) *
    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ)

private noncomputable def psi1 (γ : ℝ) (j : Fin 2) (ξ : R2) : ℂ :=
  (2 * Real.pi * Complex.I) * (ξ j : ℂ) *
    (((2 * Real.pi) ^ (2 * γ) * (‖ξ‖ ^ 2) ^ γ *
      Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ)

private lemma poly_bound_integrable_and_tendsto {f : R2 → ℂ} {C : ℝ} {N : ℕ}
    (hf_cont : Continuous f) (hC : 0 ≤ C)
    (hbound : ∀ ξ : R2, ‖f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) :
    Integrable f volume ∧
    (∀ b : ℝ, Tendsto (fun s => f (eR2 (s, b))) atTop (𝓝 0) ∧
              Tendsto (fun s => f (eR2 (s, b))) atBot (𝓝 0)) ∧
    (∀ a : ℝ, Tendsto (fun s => f (eR2 (a, s))) atTop (𝓝 0) ∧
              Tendsto (fun s => f (eR2 (a, s))) atBot (𝓝 0)) := by
  have hint : Integrable f volume := by
    refine ((integrable_poly_gaussian_2d N).const_mul C).mono' hf_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    calc ‖f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := hbound ξ
      _ = C * ((1 + ‖ξ‖ ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by ring
  have hline : ∀ (b : ℝ) (hswap : Bool),
      Tendsto (fun s => f (if hswap then eR2 (b, s) else eR2 (s, b))) atTop (𝓝 0) ∧
      Tendsto (fun s => f (if hswap then eR2 (b, s) else eR2 (s, b))) atBot (𝓝 0) := by
    intro b hswap
    have hdom : ∀ s : ℝ,
        ‖f (if hswap then eR2 (b, s) else eR2 (s, b))‖ ≤
          (C * (1 + b ^ 2) ^ N) * ((1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))) := by
      intro s
      have hnorm : ‖if hswap then eR2 (b, s) else eR2 (s, b)‖ ^ 2 = s ^ 2 + b ^ 2 := by
        cases hswap <;> simp [norm_sq_eR2, add_comm]
      have hb := hbound (if hswap then eR2 (b, s) else eR2 (s, b))
      rw [hnorm] at hb
      have hle : 1 + (s ^ 2 + b ^ 2) ≤ (1 + s ^ 2) * (1 + b ^ 2) := by
        nlinarith [sq_nonneg s, sq_nonneg b]
      have hpow : (1 + (s ^ 2 + b ^ 2)) ^ N ≤ (1 + s ^ 2) ^ N * (1 + b ^ 2) ^ N := by
        rw [← mul_pow]; gcongr
      have hexp : Real.exp (-(4 * Real.pi ^ 2 * (s ^ 2 + b ^ 2))) ≤
          Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg b, sq_nonneg Real.pi]
      calc ‖f (if hswap then eR2 (b, s) else eR2 (s, b))‖
          ≤ C * (1 + (s ^ 2 + b ^ 2)) ^ N * Real.exp (-(4 * Real.pi ^ 2 * (s ^ 2 + b ^ 2))) := hb
        _ ≤ C * ((1 + s ^ 2) ^ N * (1 + b ^ 2) ^ N) * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2)) := by
            gcongr
        _ = (C * (1 + b ^ 2) ^ N) * ((1 + s ^ 2) ^ N * Real.exp (-(4 * Real.pi ^ 2 * s ^ 2))) := by
            ring
    constructor
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun s => norm_nonneg _) hdom ?_
      simpa using (tendsto_poly_gaussian_zero_atTop N).const_mul (C * (1 + b ^ 2) ^ N)
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun s => norm_nonneg _) hdom ?_
      simpa using (tendsto_poly_gaussian_zero_atBot N).const_mul (C * (1 + b ^ 2) ^ N)
  refine ⟨hint, fun b => by simpa using hline b false, fun a => by simpa using hline a true⟩

private lemma continuous_coord_R2 (r : Fin 2) : Continuous (fun ξ : R2 => ξ r) :=
  (EuclideanSpace.proj (𝕜 := ℝ) r).continuous

private lemma phi1_kernel_props (m : ℕ) {q' : ℝ} (hq' : 1 < q') :
    Integrable (phi1 m) volume ∧
    Integrable (𝓕⁻ (phi1 m)) volume ∧
    𝓕 (𝓕⁻ (phi1 m)) = phi1 m ∧
    eLpNorm (𝓕⁻ (phi1 m)) (ENNReal.ofReal q') volume < ⊤ := by
  let c0 : ℝ := (4 * Real.pi ^ 2) ^ m / (m.factorial : ℝ)
  let α : ℝ := 8 * Real.pi ^ 2
  let E : R2 → ℝ := fun ξ => Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  let P : R2 → ℝ := fun ξ => (‖ξ‖ ^ 2) ^ m
  let P1 : Fin 2 → R2 → ℝ := fun r ξ => 2 * (m : ℝ) * ξ r * (‖ξ‖ ^ 2) ^ (m - 1)
  let P2 : Fin 2 → R2 → ℝ := fun r ξ =>
    2 * (m : ℝ) * (‖ξ‖ ^ 2) ^ (m - 1) +
    4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (m - 2)
  let P3 : Fin 2 → R2 → ℝ := fun r ξ =>
    12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ξ r * (‖ξ‖ ^ 2) ^ (m - 2) +
    8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (m - 3)
  let H1 : Fin 2 → R2 → ℂ := fun r ξ =>
    ((c0 * ((P1 r ξ - α * ξ r * P ξ) * E ξ) : ℝ) : ℂ)
  let H2 : Fin 2 → R2 → ℂ := fun r ξ =>
    ((c0 * ((P2 r ξ - 2 * α * ξ r * P1 r ξ + ((α * ξ r) ^ 2 - α) * P ξ) * E ξ) : ℝ) : ℂ)
  let H3 : Fin 2 → R2 → ℂ := fun r ξ =>
    ((c0 * ((P3 r ξ - 3 * α * ξ r * P2 r ξ + 3 * ((α * ξ r) ^ 2 - α) * P1 r ξ +
      (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ) * E ξ) : ℝ) : ℂ)
  have hphi_eq : ∀ ξ : R2, phi1 m ξ = ((c0 * (P ξ * E ξ) : ℝ) : ℂ) := by
    intro ξ; simp only [phi1, c0, P, E, mul_pow]; congr 1; ring
  have hcoord : ∀ (r : Fin 2) (ξ : R2), |ξ r| ≤ 1 + ‖ξ‖ ^ 2 := by
    intro r ξ
    have h1 : |ξ r| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ r
    nlinarith [norm_nonneg ξ]
  have hle_P : ∀ ξ : R2, |P ξ| ≤ (1 + ‖ξ‖ ^ 2) ^ (m + 3) := fun ξ => by
    rw [abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (by linarith) m).trans
      (pow_le_pow_right₀ (by linarith [sq_nonneg ‖ξ‖]) (by omega))
  have hle_P1 : ∀ r ξ, |P1 r ξ| ≤ (2 * (m : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 4) := fun r ξ => by
    dsimp [P1]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (by positivity : 0 ≤ (‖ξ‖ ^ 2) ^ (m - 1))]
    have h2 : (‖ξ‖ ^ 2) ^ (m - 1) ≤ (1 + ‖ξ‖ ^ 2) ^ (m + 3) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) (m - 1)).trans
        (pow_le_pow_right₀ (by linarith [sq_nonneg ‖ξ‖]) (by omega))
    calc 2 * (m : ℝ) * |ξ r| * (‖ξ‖ ^ 2) ^ (m - 1)
        ≤ 2 * (m : ℝ) * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by gcongr; exact hcoord r ξ
      _ = 2 * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 4) := by rw [pow_succ]; ring
  have hle_P2 : ∀ r ξ,
      |P2 r ξ| ≤ (2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
    intro r ξ
    dsimp [P2]
    have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    have ht1 : |2 * (m : ℝ) * (‖ξ‖ ^ 2) ^ (m - 1)| ≤ 2 * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact (pow_le_pow_left₀ (by positivity) (by linarith) (m - 1)).trans
        (pow_le_pow_right₀ h1 (by omega))
    have ht2 : |4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (m - 2)| ≤
        4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : (ξ r) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
        rw [← sq_abs (ξ r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 2
      have hpw : (‖ξ‖ ^ 2) ^ (m - 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (m + 3) :=
        (pow_le_pow_left₀ (by positivity) (by linarith) (m - 2)).trans
          (pow_le_pow_right₀ h1 (by omega))
      calc 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (m - 2)
          ≤ 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by
            gcongr
        _ = 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
            rw [mul_assoc, ← pow_add]; ring_nf
    exact (abs_add_le _ _).trans (by linarith)
  have hle_P3 : ∀ r ξ,
      |P3 r ξ| ≤ (12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) +
          8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
    intro r ξ
    dsimp [P3]
    have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    have ht1 : |12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ξ r * (‖ξ‖ ^ 2) ^ (m - 2)| ≤
        12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (‖ξ‖ ^ 2) ^ (m - 2))]
      have hpw : (‖ξ‖ ^ 2) ^ (m - 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (m + 5) :=
        (pow_le_pow_left₀ (by positivity) (by linarith) (m - 2)).trans
          (pow_le_pow_right₀ h1 (by omega))
      calc 12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * |ξ r| * (‖ξ‖ ^ 2) ^ (m - 2)
          ≤ 12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
            gcongr; exact hcoord r ξ
        _ = 12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
            rw [pow_succ]; ring
    have ht2 : |8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) *
          (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (m - 3)| ≤
        8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)),
        abs_pow, abs_of_nonneg (by positivity : 0 ≤ (‖ξ‖ ^ 2) ^ (m - 3))]
      have h3 : |ξ r| ^ 3 ≤ (1 + ‖ξ‖ ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 3
      have hpw : (‖ξ‖ ^ 2) ^ (m - 3) ≤ (1 + ‖ξ‖ ^ 2) ^ (m + 3) :=
        (pow_le_pow_left₀ (by positivity) (by linarith) (m - 3)).trans
          (pow_le_pow_right₀ h1 (by omega))
      calc 8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * |ξ r| ^ 3 * (‖ξ‖ ^ 2) ^ (m - 3)
          ≤ 8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) *
              (1 + ‖ξ‖ ^ 2) ^ 3 * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by gcongr
        _ = 8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
            rw [mul_assoc, ← pow_add]; ring_nf
    exact (abs_add_le _ _).trans (by linarith)
  have hcont_phi : Continuous (phi1 m) := by unfold phi1; fun_prop
  have hcont_P : Continuous P := by dsimp [P]; fun_prop
  have hcont_E : Continuous E := by dsimp [E]; fun_prop
  have hcont_P1 : ∀ r, Continuous (P1 r) := fun r =>
    ((continuous_const.mul (continuous_coord_R2 r)).mul (by fun_prop))
  have hcont_P2 : ∀ r, Continuous (P2 r) := fun r =>
    (continuous_const.mul (by fun_prop)).add
      ((continuous_const.mul ((continuous_coord_R2 r).pow 2)).mul (by fun_prop))
  have hcont_P3 : ∀ r, Continuous (P3 r) := fun r =>
    ((continuous_const.mul (continuous_coord_R2 r)).mul (by fun_prop)).add
      ((continuous_const.mul ((continuous_coord_R2 r).pow 3)).mul (by fun_prop))
  have hcont_H1 : ∀ r, Continuous (H1 r) := fun r =>
    Complex.continuous_ofReal.comp (continuous_const.mul
      (((hcont_P1 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul hcont_P)).mul hcont_E))
  have hcont_H2 : ∀ r, Continuous (H2 r) := fun r =>
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((((hcont_P2 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_P1 r))).add
        ((((continuous_const.mul (continuous_coord_R2 r)).pow 2).sub continuous_const).mul
          hcont_P)).mul hcont_E))
  have hcont_H3 : ∀ r, Continuous (H3 r) := fun r =>
    Complex.continuous_ofReal.comp (continuous_const.mul
      (((((hcont_P3 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_P2 r))).add
        ((continuous_const.mul (((continuous_const.mul (continuous_coord_R2 r)).pow 2).sub
          continuous_const)).mul (hcont_P1 r))).add
        (((((continuous_const.mul (continuous_coord_R2 r)).pow 3).neg).add
          (continuous_const.mul (continuous_coord_R2 r))).mul hcont_P)).mul hcont_E))
  have hprops0 := poly_bound_integrable_and_tendsto (f := phi1 m) (C := c0) (N := m + 3)
    hcont_phi (by positivity) (fun ξ => by
      rw [hphi_eq ξ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ c0), abs_of_nonneg (Real.exp_pos _).le]
      have := hle_P ξ
      calc c0 * (|P ξ| * E ξ) ≤ c0 * ((1 + ‖ξ‖ ^ 2) ^ (m + 3) * E ξ) := by gcongr
        _ = c0 * (1 + ‖ξ‖ ^ 2) ^ (m + 3) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
            ring)
  have hprops1 : ∀ r, Integrable (H1 r) volume ∧
      (∀ b, Tendsto (fun s => H1 r (eR2 (s, b))) atTop (𝓝 0) ∧
            Tendsto (fun s => H1 r (eR2 (s, b))) atBot (𝓝 0)) ∧
      (∀ a, Tendsto (fun s => H1 r (eR2 (a, s))) atTop (𝓝 0) ∧
            Tendsto (fun s => H1 r (eR2 (a, s))) atBot (𝓝 0)) := fun r => by
    refine poly_bound_integrable_and_tendsto (C := c0 * (2 * (m : ℝ) + α)) (N := m + 4)
      (hcont_H1 r) (by positivity) (fun ξ => ?_)
    change ‖((c0 * ((P1 r ξ - α * ξ r * P ξ) * E ξ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ c0), abs_of_nonneg (Real.exp_pos _).le]
    have h1 := hle_P1 r ξ
    have h2 : |α * ξ r * P ξ| ≤ α * (1 + ‖ξ‖ ^ 2) ^ (m + 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α)]
      calc α * |ξ r| * |P ξ| ≤ α * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by
            gcongr; exact hcoord r ξ; exact hle_P ξ
        _ = α * (1 + ‖ξ‖ ^ 2) ^ (m + 4) := by rw [pow_succ]; ring
    have hsub : |P1 r ξ - α * ξ r * P ξ| ≤ (2 * (m : ℝ) + α) * (1 + ‖ξ‖ ^ 2) ^ (m + 4) :=
      (abs_sub _ _).trans (by linarith)
    calc c0 * (|P1 r ξ - α * ξ r * P ξ| * E ξ)
        ≤ c0 * (((2 * (m : ℝ) + α) * (1 + ‖ξ‖ ^ 2) ^ (m + 4)) * E ξ) := by gcongr
      _ = c0 * (2 * (m : ℝ) + α) * (1 + ‖ξ‖ ^ 2) ^ (m + 4) *
            Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by dsimp [E]; ring
  have hprops2 : ∀ r, Integrable (H2 r) volume ∧
      (∀ b, Tendsto (fun s => H2 r (eR2 (s, b))) atTop (𝓝 0) ∧
            Tendsto (fun s => H2 r (eR2 (s, b))) atBot (𝓝 0)) ∧
      (∀ a, Tendsto (fun s => H2 r (eR2 (a, s))) atTop (𝓝 0) ∧
            Tendsto (fun s => H2 r (eR2 (a, s))) atBot (𝓝 0)) := fun r => by
    let C2 : ℝ := 2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) + 4 * α * (m : ℝ) + α ^ 2 + α
    refine poly_bound_integrable_and_tendsto (C := c0 * C2) (N := m + 5)
      (hcont_H2 r) (by positivity) (fun ξ => ?_)
    change ‖((c0 * ((P2 r ξ - 2 * α * ξ r * P1 r ξ + ((α * ξ r) ^ 2 - α) * P ξ) * E ξ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ c0), abs_of_nonneg (Real.exp_pos _).le]
    have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    have h1 := hle_P2 r ξ
    have h2 : |2 * α * ξ r * P1 r ξ| ≤ 4 * α * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
      calc 2 * α * |ξ r| * |P1 r ξ|
          ≤ 2 * α * (1 + ‖ξ‖ ^ 2) * (2 * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 4)) := by
            gcongr; exact hcoord r ξ; exact hle_P1 r ξ
        _ = 4 * α * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by rw [pow_succ]; ring
    have h3 : |((α * ξ r) ^ 2 - α) * P ξ| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
      rw [abs_mul]
      have ha : |(α * ξ r) ^ 2 - α| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        calc |(α * ξ r) ^ 2 - α| ≤ |(α * ξ r) ^ 2| + |α| := abs_sub _ _
          _ = α ^ 2 * |ξ r| ^ 2 + α := by
              rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_abs, abs_of_nonneg (by positivity)]
          _ ≤ α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 + α * (1 + ‖ξ‖ ^ 2) ^ 2 := by
              have hs1 : |ξ r| ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 2
              have hs2 : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by nlinarith
              nlinarith [sq_nonneg α, show 0 ≤ α by positivity]
          _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
      calc |(α * ξ r) ^ 2 - α| * |P ξ|
          ≤ ((α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by
            gcongr; exact hle_P ξ
        _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by rw [mul_assoc, ← pow_add]; ring_nf
    have htot : |P2 r ξ - 2 * α * ξ r * P1 r ξ + ((α * ξ r) ^ 2 - α) * P ξ| ≤
        C2 * (1 + ‖ξ‖ ^ 2) ^ (m + 5) := by
      have ha1 := abs_add_le (P2 r ξ - 2 * α * ξ r * P1 r ξ) (((α * ξ r) ^ 2 - α) * P ξ)
      have ha2 := abs_sub (P2 r ξ) (2 * α * ξ r * P1 r ξ)
      dsimp [C2]; linarith
    calc c0 * (|P2 r ξ - 2 * α * ξ r * P1 r ξ + ((α * ξ r) ^ 2 - α) * P ξ| * E ξ)
        ≤ c0 * ((C2 * (1 + ‖ξ‖ ^ 2) ^ (m + 5)) * E ξ) := by gcongr
      _ = c0 * C2 * (1 + ‖ξ‖ ^ 2) ^ (m + 5) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
          dsimp [E]; ring
  have hprops3 : ∀ r, Integrable (H3 r) volume := fun r => by
    let C3 : ℝ := (12 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) +
        8 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) +
        3 * α * (2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) +
        3 * (α ^ 2 + α) * (2 * (m : ℝ)) + (α ^ 3 + 3 * α ^ 2)
    refine (poly_bound_integrable_and_tendsto (C := c0 * C3) (N := m + 6)
      (hcont_H3 r) (by positivity) (fun ξ => ?_)).1
    change ‖((c0 * ((P3 r ξ - 3 * α * ξ r * P2 r ξ + 3 * ((α * ξ r) ^ 2 - α) * P1 r ξ +
      (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ) * E ξ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ c0), abs_of_nonneg (Real.exp_pos _).le]
    have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    have h1 := hle_P3 r ξ
    have h2 : |3 * α * ξ r * P2 r ξ| ≤
        3 * α * (2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * α)]
      calc 3 * α * |ξ r| * |P2 r ξ|
          ≤ 3 * α * (1 + ‖ξ‖ ^ 2) *
              ((2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 5)) := by
            gcongr; exact hcoord r ξ; exact hle_P2 r ξ
        _ = 3 * α * (2 * (m : ℝ) + 4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
            rw [pow_succ]; ring
    have h3 : |3 * ((α * ξ r) ^ 2 - α) * P1 r ξ| ≤
        3 * (α ^ 2 + α) * (2 * (m : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have ha : |(α * ξ r) ^ 2 - α| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        calc |(α * ξ r) ^ 2 - α| ≤ |(α * ξ r) ^ 2| + |α| := abs_sub _ _
          _ = α ^ 2 * |ξ r| ^ 2 + α := by
              rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_abs, abs_of_nonneg (by positivity)]
          _ ≤ α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 + α * (1 + ‖ξ‖ ^ 2) ^ 2 := by
              have hs1 : |ξ r| ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 2
              have hs2 : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by nlinarith
              nlinarith [sq_nonneg α, show 0 ≤ α by positivity]
          _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
      calc 3 * |(α * ξ r) ^ 2 - α| * |P1 r ξ|
          ≤ 3 * ((α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2) * (2 * (m : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (m + 4)) := by
            gcongr; exact hle_P1 r ξ
        _ = 3 * (α ^ 2 + α) * (2 * (m : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
            have : (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (m + 4) = (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
              rw [← pow_add]; ring_nf
            linear_combination 3 * (α ^ 2 + α) * (2 * (m : ℝ)) * this
    have h4 : |(-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ| ≤
        (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      rw [abs_mul]
      have ha : |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r| ≤ (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3 := by
        calc |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r|
            ≤ |-(α * ξ r) ^ 3| + |3 * α ^ 2 * ξ r| := abs_add_le _ _
          _ = α ^ 3 * |ξ r| ^ 3 + 3 * α ^ 2 * |ξ r| := by
              rw [abs_neg, abs_pow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α),
                abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * α ^ 2)]
              ring
          _ ≤ α ^ 3 * (1 + ‖ξ‖ ^ 2) ^ 3 + 3 * α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 3 := by
              have hs1 : |ξ r| ^ 3 ≤ (1 + ‖ξ‖ ^ 2) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 3
              have hs2 : |ξ r| ≤ (1 + ‖ξ‖ ^ 2) ^ 3 :=
                (hcoord r ξ).trans (le_self_pow₀ hge1 (by norm_num))
              nlinarith [pow_nonneg (show 0 ≤ α by positivity) 3, sq_nonneg α]
          _ = (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3 := by ring
      calc |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r| * |P ξ|
          ≤ ((α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3) * (1 + ‖ξ‖ ^ 2) ^ (m + 3) := by
            gcongr; exact hle_P ξ
        _ = (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by rw [mul_assoc, ← pow_add]; ring_nf
    have htot : |P3 r ξ - 3 * α * ξ r * P2 r ξ + 3 * ((α * ξ r) ^ 2 - α) * P1 r ξ +
          (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ| ≤ C3 * (1 + ‖ξ‖ ^ 2) ^ (m + 6) := by
      have ha1 := abs_add_le (P3 r ξ - 3 * α * ξ r * P2 r ξ + 3 * ((α * ξ r) ^ 2 - α) * P1 r ξ)
        ((-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ)
      have ha2 := abs_add_le (P3 r ξ - 3 * α * ξ r * P2 r ξ) (3 * ((α * ξ r) ^ 2 - α) * P1 r ξ)
      have ha3 := abs_sub (P3 r ξ) (3 * α * ξ r * P2 r ξ)
      dsimp [C3]; linarith
    calc c0 * (|P3 r ξ - 3 * α * ξ r * P2 r ξ + 3 * ((α * ξ r) ^ 2 - α) * P1 r ξ +
            (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * P ξ| * E ξ)
        ≤ c0 * ((C3 * (1 + ‖ξ‖ ^ 2) ^ (m + 6)) * E ξ) := by gcongr
      _ = c0 * C3 * (1 + ‖ξ‖ ^ 2) ^ (m + 6) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
          dsimp [E]; ring
  have hd0 : ∀ b,
      (∀ a, HasDerivAt (fun s => phi1 m (eR2 (s, b))) (H1 0 (eR2 (a, b))) a) ∧
      (∀ a, HasDerivAt (fun s => H1 0 (eR2 (s, b))) (H2 0 (eR2 (a, b))) a) ∧
      (∀ a, HasDerivAt (fun s => H2 0 (eR2 (s, b))) (H3 0 (eR2 (a, b))) a) := by
    intro b
    obtain ⟨hp1, hp2, hp3⟩ := hasDerivAt_sq_add_nat_three b m
    obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian b hp1 hp2 hp3
    refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
    · have h := ((hg1 a).const_mul c0).ofReal_comp
      simpa only [hphi_eq, H1, P, P1, E, norm_sq_eR2, eR2_apply_0] using h
    · have h := ((hg2 a).const_mul c0).ofReal_comp
      simpa only [H1, H2, P, P1, P2, E, norm_sq_eR2, eR2_apply_0] using h
    · have h := ((hg3 a).const_mul c0).ofReal_comp
      simpa only [H2, H3, P, P1, P2, P3, E, norm_sq_eR2, eR2_apply_0] using h
  have hd1 : ∀ a,
      (∀ b, HasDerivAt (fun s => phi1 m (eR2 (a, s))) (H1 1 (eR2 (a, b))) b) ∧
      (∀ b, HasDerivAt (fun s => H1 1 (eR2 (a, s))) (H2 1 (eR2 (a, b))) b) ∧
      (∀ b, HasDerivAt (fun s => H2 1 (eR2 (a, s))) (H3 1 (eR2 (a, b))) b) := by
    intro a
    obtain ⟨hp1, hp2, hp3⟩ := hasDerivAt_sq_add_nat_three a m
    obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian a hp1 hp2 hp3
    have hns : ∀ s : ℝ, ‖eR2 (a, s)‖ ^ 2 = s ^ 2 + a ^ 2 := fun s => by
      rw [norm_sq_eR2, add_comm]
    refine ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩
    · have h := ((hg1 b).const_mul c0).ofReal_comp
      simpa only [hphi_eq, H1, P, P1, E, hns, eR2_apply_1] using h
    · have h := ((hg2 b).const_mul c0).ofReal_comp
      simpa only [H1, H2, P, P1, P2, E, hns, eR2_apply_1] using h
    · have h := ((hg3 b).const_mul c0).ofReal_comp
      simpa only [H2, H3, P, P1, P2, P3, E, hns, eR2_apply_1] using h
  have hk := kernel_decay_from_ibp hcont_phi hprops0.1
    (hprops1 0).1 (hprops2 0).1 (hprops3 0)
    (hprops1 1).1 (hprops2 1).1 (hprops3 1)
    (fun a b => (hd0 b).1 a) (fun a b => (hd0 b).2.1 a) (fun a b => (hd0 b).2.2 a)
    (fun a b => (hd1 a).1 b) (fun a b => (hd1 a).2.1 b) (fun a b => (hd1 a).2.2 b)
    hprops0.2.1 (hprops1 0).2.1 (hprops2 0).2.1
    hprops0.2.2 (hprops1 1).2.2 (hprops2 1).2.2 hq'
  exact ⟨hprops0.1, hk.1, hk.2.1, hk.2.2⟩

private noncomputable def psi1P (γ : ℝ) (j : Fin 2) (ξ : R2) : ℝ := ξ j * (‖ξ‖ ^ 2) ^ γ

private noncomputable def psi1P1 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℝ :=
  let q := (‖ξ‖ ^ 2) ^ γ
  let q1 := 2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)
  if r = j then q + ξ j * q1 else ξ j * q1

private noncomputable def psi1P2 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℝ :=
  let q1 := 2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)
  let q2 := 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) + 4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)
  if r = j then 2 * q1 + ξ j * q2 else ξ j * q2

private noncomputable def psi1P3 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℝ :=
  let q2 := 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) + 4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)
  let q3 := 12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
    8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)
  if r = j then 3 * q2 + ξ j * q3 else ξ j * q3

private noncomputable def psi1H1 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℂ :=
  let c0 : ℂ := (2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)
  let α : ℝ := 8 * Real.pi ^ 2
  let E : ℝ := Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  c0 * (((psi1P1 γ j r ξ - α * ξ r * psi1P γ j ξ) * E : ℝ) : ℂ)

private noncomputable def psi1H2 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℂ :=
  let c0 : ℂ := (2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)
  let α : ℝ := 8 * Real.pi ^ 2
  let E : ℝ := Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  c0 * (((psi1P2 γ j r ξ - 2 * α * ξ r * psi1P1 γ j r ξ +
    ((α * ξ r) ^ 2 - α) * psi1P γ j ξ) * E : ℝ) : ℂ)

private noncomputable def psi1H3 (γ : ℝ) (j r : Fin 2) (ξ : R2) : ℂ :=
  let c0 : ℂ := (2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)
  let α : ℝ := 8 * Real.pi ^ 2
  let E : ℝ := Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  c0 * (((psi1P3 γ j r ξ - 3 * α * ξ r * psi1P2 γ j r ξ +
    3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ +
    (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * psi1P γ j ξ) * E : ℝ) : ℂ)

private lemma psi1_eq_P (γ : ℝ) (j : Fin 2) (ξ : R2) :
    psi1 γ j ξ = ((2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)) *
      ((psi1P γ j ξ * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  simp only [psi1, psi1P, Complex.ofReal_mul]; ring

private lemma psi1_derivs {γ : ℝ} (hγ3 : 3 < γ) (j : Fin 2) :
    (∀ a b, HasDerivAt (fun s => psi1 γ j (eR2 (s, b))) (psi1H1 γ j 0 (eR2 (a, b))) a) ∧
    (∀ a b, HasDerivAt (fun s => psi1H1 γ j 0 (eR2 (s, b))) (psi1H2 γ j 0 (eR2 (a, b))) a) ∧
    (∀ a b, HasDerivAt (fun s => psi1H2 γ j 0 (eR2 (s, b))) (psi1H3 γ j 0 (eR2 (a, b))) a) ∧
    (∀ a b, HasDerivAt (fun s => psi1 γ j (eR2 (a, s))) (psi1H1 γ j 1 (eR2 (a, b))) b) ∧
    (∀ a b, HasDerivAt (fun s => psi1H1 γ j 1 (eR2 (a, s))) (psi1H2 γ j 1 (eR2 (a, b))) b) ∧
    (∀ a b, HasDerivAt (fun s => psi1H2 γ j 1 (eR2 (a, s))) (psi1H3 γ j 1 (eR2 (a, b))) b) := by
  let c0 : ℂ := (2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)
  have hd_line : ∀ (r : Fin 2) (c : ℝ),
      (∀ s, HasDerivAt (fun t => if r = j then t * (t ^ 2 + c ^ 2) ^ γ
          else c * (t ^ 2 + c ^ 2) ^ γ)
        (if r = j then (s ^ 2 + c ^ 2) ^ γ + s * (2 * γ * s * (s ^ 2 + c ^ 2) ^ (γ - 1))
          else c * (2 * γ * s * (s ^ 2 + c ^ 2) ^ (γ - 1))) s) ∧
      (∀ s, HasDerivAt
        (fun t => if r = j then (t ^ 2 + c ^ 2) ^ γ + t * (2 * γ * t * (t ^ 2 + c ^ 2) ^ (γ - 1))
          else c * (2 * γ * t * (t ^ 2 + c ^ 2) ^ (γ - 1)))
        (if r = j then 2 * (2 * γ * s * (s ^ 2 + c ^ 2) ^ (γ - 1)) +
            s * (2 * γ * (s ^ 2 + c ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * s ^ 2 * (s ^ 2 + c ^ 2) ^ (γ - 2))
          else c * (2 * γ * (s ^ 2 + c ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * s ^ 2 * (s ^ 2 + c ^ 2) ^ (γ - 2))) s) ∧
      (∀ s, HasDerivAt
        (fun t => if r = j then 2 * (2 * γ * t * (t ^ 2 + c ^ 2) ^ (γ - 1)) +
            t * (2 * γ * (t ^ 2 + c ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * t ^ 2 * (t ^ 2 + c ^ 2) ^ (γ - 2))
          else c * (2 * γ * (t ^ 2 + c ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * t ^ 2 * (t ^ 2 + c ^ 2) ^ (γ - 2)))
        (if r = j then 3 * (2 * γ * (s ^ 2 + c ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * s ^ 2 * (s ^ 2 + c ^ 2) ^ (γ - 2)) +
            s * (12 * γ * (γ - 1) * s * (s ^ 2 + c ^ 2) ^ (γ - 2) +
              8 * γ * (γ - 1) * (γ - 2) * s ^ 3 * (s ^ 2 + c ^ 2) ^ (γ - 3))
          else c * (12 * γ * (γ - 1) * s * (s ^ 2 + c ^ 2) ^ (γ - 2) +
              8 * γ * (γ - 1) * (γ - 2) * s ^ 3 * (s ^ 2 + c ^ 2) ^ (γ - 3))) s) := by
    intro r c
    obtain ⟨hq1, hq2, hq3⟩ := hasDerivAt_sq_add_rpow_three c γ hγ3
    split_ifs
    · refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
      · exact ((hasDerivAt_id s).fun_mul (hq1 s)).congr_deriv (by dsimp only [id]; ring)
      · exact ((hq1 s).fun_add ((hasDerivAt_id s).fun_mul (hq2 s))).congr_deriv
          (by dsimp only [id]; ring)
      · exact (((hq2 s).const_mul 2).fun_add ((hasDerivAt_id s).fun_mul (hq3 s))).congr_deriv
          (by dsimp only [id]; ring)
    · exact ⟨fun s => (hq1 s).const_mul c, fun s => (hq2 s).const_mul c,
        fun s => (hq3 s).const_mul c⟩
  have hd0 : ∀ b,
      (∀ a, HasDerivAt (fun s => psi1 γ j (eR2 (s, b))) (psi1H1 γ j 0 (eR2 (a, b))) a) ∧
      (∀ a, HasDerivAt (fun s => psi1H1 γ j 0 (eR2 (s, b))) (psi1H2 γ j 0 (eR2 (a, b))) a) ∧
      (∀ a, HasDerivAt (fun s => psi1H2 γ j 0 (eR2 (s, b))) (psi1H3 γ j 0 (eR2 (a, b))) a) := by
    intro b
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · obtain ⟨hp1, hp2, hp3⟩ := hd_line 0 b
      obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian b hp1 hp2 hp3
      refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
      · simpa only [psi1_eq_P, psi1H1, psi1P, psi1P1, norm_sq_eR2, eR2_apply_0, ite_true] using
          ((hg1 a).ofReal_comp).const_mul c0
      · simpa only [psi1H1, psi1H2, psi1P, psi1P1, psi1P2, norm_sq_eR2, eR2_apply_0, ite_true] using
          ((hg2 a).ofReal_comp).const_mul c0
      · simpa only [psi1H2, psi1H3, psi1P, psi1P1, psi1P2, psi1P3, norm_sq_eR2, eR2_apply_0,
          ite_true] using ((hg3 a).ofReal_comp).const_mul c0
    · obtain ⟨hp1, hp2, hp3⟩ := hd_line 0 b
      obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian b hp1 hp2 hp3
      refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
      · simpa only [psi1_eq_P, psi1H1, psi1P, psi1P1, norm_sq_eR2, eR2_apply_0, eR2_apply_1,
          show ((0 : Fin 2) ≠ (1 : Fin 2)) by decide, ite_false] using
          ((hg1 a).ofReal_comp).const_mul c0
      · simpa only [psi1H1, psi1H2, psi1P, psi1P1, psi1P2, norm_sq_eR2, eR2_apply_0, eR2_apply_1,
          show ((0 : Fin 2) ≠ (1 : Fin 2)) by decide, ite_false] using
          ((hg2 a).ofReal_comp).const_mul c0
      · simpa only [psi1H2, psi1H3, psi1P, psi1P1, psi1P2, psi1P3, norm_sq_eR2, eR2_apply_0,
          eR2_apply_1, show ((0 : Fin 2) ≠ (1 : Fin 2)) by decide, ite_false] using
          ((hg3 a).ofReal_comp).const_mul c0
  have hd1 : ∀ a,
      (∀ b, HasDerivAt (fun s => psi1 γ j (eR2 (a, s))) (psi1H1 γ j 1 (eR2 (a, b))) b) ∧
      (∀ b, HasDerivAt (fun s => psi1H1 γ j 1 (eR2 (a, s))) (psi1H2 γ j 1 (eR2 (a, b))) b) ∧
      (∀ b, HasDerivAt (fun s => psi1H2 γ j 1 (eR2 (a, s))) (psi1H3 γ j 1 (eR2 (a, b))) b) := by
    intro a
    have hns : ∀ s : ℝ, ‖eR2 (a, s)‖ ^ 2 = s ^ 2 + a ^ 2 := fun s => by
      rw [norm_sq_eR2, add_comm]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · obtain ⟨hp1, hp2, hp3⟩ := hd_line 1 a
      obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian a hp1 hp2 hp3
      refine ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩
      · simpa only [psi1_eq_P, psi1H1, psi1P, psi1P1, hns, eR2_apply_0, eR2_apply_1,
          show ((1 : Fin 2) ≠ (0 : Fin 2)) by decide, ite_false] using
          ((hg1 b).ofReal_comp).const_mul c0
      · simpa only [psi1H1, psi1H2, psi1P, psi1P1, psi1P2, hns, eR2_apply_0, eR2_apply_1,
          show ((1 : Fin 2) ≠ (0 : Fin 2)) by decide, ite_false] using
          ((hg2 b).ofReal_comp).const_mul c0
      · simpa only [psi1H2, psi1H3, psi1P, psi1P1, psi1P2, psi1P3, hns, eR2_apply_0, eR2_apply_1,
          show ((1 : Fin 2) ≠ (0 : Fin 2)) by decide, ite_false] using
          ((hg3 b).ofReal_comp).const_mul c0
    · obtain ⟨hp1, hp2, hp3⟩ := hd_line 1 a
      obtain ⟨hg1, hg2, hg3⟩ := hasDerivAt_mul_gaussian a hp1 hp2 hp3
      refine ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩
      · simpa only [psi1_eq_P, psi1H1, psi1P, psi1P1, hns, eR2_apply_1, ite_true]
          using ((hg1 b).ofReal_comp).const_mul c0
      · simpa only [psi1H1, psi1H2, psi1P, psi1P1, psi1P2, hns, eR2_apply_1, ite_true]
          using ((hg2 b).ofReal_comp).const_mul c0
      · simpa only [psi1H2, psi1H3, psi1P, psi1P1, psi1P2, psi1P3, hns, eR2_apply_1, ite_true]
          using ((hg3 b).ofReal_comp).const_mul c0
  exact ⟨fun a b => (hd0 b).1 a, fun a b => (hd0 b).2.1 a, fun a b => (hd0 b).2.2 a,
         fun a b => (hd1 a).1 b, fun a b => (hd1 a).2.1 b, fun a b => (hd1 a).2.2 b⟩

private lemma psi1_poly_bounds {γ : ℝ} (hγ3 : 3 < γ) (hγ4 : γ ≤ 4) (j r : Fin 2) (ξ : R2) :
    |psi1P γ j ξ| ≤ (1 + ‖ξ‖ ^ 2) ^ 5 ∧
    |psi1P1 γ j r ξ| ≤ 9 * (1 + ‖ξ‖ ^ 2) ^ 6 ∧
    |psi1P2 γ j r ξ| ≤ 72 * (1 + ‖ξ‖ ^ 2) ^ 7 ∧
    |psi1P3 γ j r ξ| ≤ 504 * (1 + ‖ξ‖ ^ 2) ^ 8 := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : 0 ≤ γ - 1 := by linarith
  have hγ2 : 0 ≤ γ - 2 := by linarith
  have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hcoord : ∀ i : Fin 2, |ξ i| ≤ 1 + ‖ξ‖ ^ 2 := fun i => by
    have h1 : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    nlinarith [norm_nonneg ξ]
  have hrpow_le : ∀ (e : ℝ), 0 ≤ e → e ≤ 4 → (‖ξ‖ ^ 2) ^ e ≤ (1 + ‖ξ‖ ^ 2) ^ 4 := by
    intro e he0 he4
    calc (‖ξ‖ ^ 2) ^ e ≤ (1 + ‖ξ‖ ^ 2) ^ e := Real.rpow_le_rpow (sq_nonneg _) (by linarith) he0
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 he4
      _ = (1 + ‖ξ‖ ^ 2) ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hQ : |(‖ξ‖ ^ 2) ^ γ| ≤ (1 + ‖ξ‖ ^ 2) ^ 4 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    exact hrpow_le γ hγ0 hγ4
  have hQ1 : |2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)| ≤ 8 * (1 + ‖ξ‖ ^ 2) ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hγ0, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    calc 2 * γ * |ξ r| * (‖ξ‖ ^ 2) ^ (γ - 1)
        ≤ 2 * 4 * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 4 := by
          gcongr; exact hcoord r; exact hrpow_le (γ - 1) hγ1 (by linarith)
      _ = 8 * (1 + ‖ξ‖ ^ 2) ^ 5 := by ring
  have hQ2 : |2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) + 4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)| ≤
      56 * (1 + ‖ξ‖ ^ 2) ^ 6 := by
    have ht1 : |2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1)| ≤ 8 * (1 + ‖ξ‖ ^ 2) ^ 6 := by
      rw [abs_of_nonneg (by positivity)]
      calc 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) ≤ 2 * 4 * (1 + ‖ξ‖ ^ 2) ^ 4 := by
            gcongr; exact hrpow_le (γ - 1) hγ1 (by linarith)
        _ ≤ 8 * (1 + ‖ξ‖ ^ 2) ^ 6 := by
            have := pow_le_pow_right₀ hge1 (by norm_num : 4 ≤ 6); linarith
    have ht2 : |4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)| ≤ 48 * (1 + ‖ξ‖ ^ 2) ^ 6 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : (ξ r) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
        rw [← sq_abs (ξ r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord r) 2
      have h1 : 4 * γ * (γ - 1) ≤ 48 := by nlinarith
      calc 4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)
          ≤ 48 * (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 4 := by
            gcongr; exact hrpow_le (γ - 2) hγ2 (by linarith)
        _ = 48 * (1 + ‖ξ‖ ^ 2) ^ 6 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hQ3 : |12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
      8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)| ≤ 336 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
    have ht1 : |12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2)| ≤ 144 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * γ * (γ - 1)),
        abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      have h1 : 12 * γ * (γ - 1) ≤ 144 := by nlinarith
      calc 12 * γ * (γ - 1) * |ξ r| * (‖ξ‖ ^ 2) ^ (γ - 2)
          ≤ 144 * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 4 := by
            gcongr; exact hcoord r; exact hrpow_le (γ - 2) hγ2 (by linarith)
        _ = 144 * (1 + ‖ξ‖ ^ 2) ^ 5 := by ring
        _ ≤ 144 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
            have := pow_le_pow_right₀ hge1 (by norm_num : 5 ≤ 7); linarith
    have ht2 : |8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)| ≤
        192 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * γ * (γ - 1) * (γ - 2)),
        abs_pow, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      have h1 : 8 * γ * (γ - 1) * (γ - 2) ≤ 192 := by
        have h12 : γ * (γ - 1) ≤ 12 := by nlinarith
        have h3 : γ - 2 ≤ 2 := by linarith
        nlinarith [show 0 ≤ γ * (γ - 1) by positivity]
      have h3 : |ξ r| ^ 3 ≤ (1 + ‖ξ‖ ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hcoord r) 3
      calc 8 * γ * (γ - 1) * (γ - 2) * |ξ r| ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)
          ≤ 192 * (1 + ‖ξ‖ ^ 2) ^ 3 * (1 + ‖ξ‖ ^ 2) ^ 4 := by
            gcongr; exact hrpow_le (γ - 3) (by linarith) (by linarith)
        _ = 192 * (1 + ‖ξ‖ ^ 2) ^ 7 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psi1P; rw [abs_mul]
    calc |ξ j| * |(‖ξ‖ ^ 2) ^ γ| ≤ (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 4 := by gcongr; exact hcoord j
      _ = (1 + ‖ξ‖ ^ 2) ^ 5 := by ring
  · unfold psi1P1; dsimp only
    have hpos6 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ 6 := by positivity
    have hmul : |ξ j * (2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1))| ≤ 8 * (1 + ‖ξ‖ ^ 2) ^ 6 := by
      rw [abs_mul]
      calc |ξ j| * |2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)|
          ≤ (1 + ‖ξ‖ ^ 2) * (8 * (1 + ‖ξ‖ ^ 2) ^ 5) := by gcongr; exact hcoord j
        _ = 8 * (1 + ‖ξ‖ ^ 2) ^ 6 := by ring
    have hQ' : |(‖ξ‖ ^ 2) ^ γ| ≤ (1 + ‖ξ‖ ^ 2) ^ 6 :=
      hQ.trans (pow_le_pow_right₀ hge1 (by norm_num : 4 ≤ 6))
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith)
    · linarith
  · unfold psi1P2; dsimp only
    have hpos7 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ 7 := by positivity
    have hmul : |ξ j * (2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
        4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2))| ≤ 56 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul]
      calc |ξ j| * |2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)|
          ≤ (1 + ‖ξ‖ ^ 2) * (56 * (1 + ‖ξ‖ ^ 2) ^ 6) := by gcongr; exact hcoord j
        _ = 56 * (1 + ‖ξ‖ ^ 2) ^ 7 := by ring
    have h1 : |2 * (2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1))| ≤ 16 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)| ≤ 2 * (8 * (1 + ‖ξ‖ ^ 2) ^ 5) := by gcongr
        _ = 16 * (1 + ‖ξ‖ ^ 2) ^ 5 := by ring
        _ ≤ 16 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
            have := pow_le_pow_right₀ hge1 (by norm_num : 5 ≤ 7); linarith
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith)
    · linarith
  · unfold psi1P3; dsimp only
    have hpos8 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ 8 := by positivity
    have hmul : |ξ j * (12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
        8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3))| ≤ 336 * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      rw [abs_mul]
      calc |ξ j| * |12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
              8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)|
          ≤ (1 + ‖ξ‖ ^ 2) * (336 * (1 + ‖ξ‖ ^ 2) ^ 7) := by gcongr; exact hcoord j
        _ = 336 * (1 + ‖ξ‖ ^ 2) ^ 8 := by ring
    have h2 : |3 * (2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
        4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2))| ≤ 168 * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      calc 3 * |2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
              4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)|
          ≤ 3 * (56 * (1 + ‖ξ‖ ^ 2) ^ 6) := by gcongr
        _ = 168 * (1 + ‖ξ‖ ^ 2) ^ 6 := by ring
        _ ≤ 168 * (1 + ‖ξ‖ ^ 2) ^ 8 := by
            have := pow_le_pow_right₀ hge1 (by norm_num : 6 ≤ 8); linarith
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith)
    · linarith

private lemma psi1_kernel_props {γ q' : ℝ} (hγ3 : 3 < γ) (hγ4 : γ ≤ 4) (j : Fin 2) (hq' : 1 < q') :
    Integrable (psi1 γ j) volume ∧
    Integrable (𝓕⁻ (psi1 γ j)) volume ∧
    𝓕 (𝓕⁻ (psi1 γ j)) = psi1 γ j ∧
    eLpNorm (𝓕⁻ (psi1 γ j)) (ENNReal.ofReal q') volume < ⊤ := by
  let c0 : ℂ := (2 * Real.pi * Complex.I) * (((2 * Real.pi) ^ (2 * γ) : ℝ) : ℂ)
  let c0r : ℝ := ‖c0‖
  let α : ℝ := 8 * Real.pi ^ 2
  have hcoord : ∀ (r : Fin 2) (ξ : R2), |ξ r| ≤ 1 + ‖ξ‖ ^ 2 := fun r ξ => by
    have h1 : |ξ r| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ r
    nlinarith [norm_nonneg ξ]
  have hcont_rpow : ∀ e : ℝ, 0 < e → Continuous (fun ξ : R2 => (‖ξ‖ ^ 2) ^ e) := fun e he =>
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inr he.le)
  have hcont_P : Continuous (psi1P γ j) := (continuous_coord_R2 j).mul (hcont_rpow γ (by linarith))
  have hcont_P1 : ∀ r, Continuous (psi1P1 γ j r) := fun r => by
    unfold psi1P1
    by_cases h : r = j
    · subst h
      have hq1 : Continuous (fun ξ : R2 => 2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)) :=
        (continuous_const.mul (continuous_coord_R2 r)).mul (hcont_rpow (γ - 1) (by linarith))
      simp only [ite_true]
      exact (hcont_rpow γ (by linarith)).add ((continuous_coord_R2 r).mul hq1)
    · have hq1 : Continuous (fun ξ : R2 => 2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)) :=
        (continuous_const.mul (continuous_coord_R2 r)).mul (hcont_rpow (γ - 1) (by linarith))
      simp only [h, ite_false]
      exact (continuous_coord_R2 j).mul hq1
  have hcont_P2 : ∀ r, Continuous (psi1P2 γ j r) := fun r => by
    unfold psi1P2
    by_cases h : r = j
    · subst h
      have hq1 : Continuous (fun ξ : R2 => 2 * γ * ξ r * (‖ξ‖ ^ 2) ^ (γ - 1)) :=
        (continuous_const.mul (continuous_coord_R2 r)).mul (hcont_rpow (γ - 1) (by linarith))
      have hq2 : Continuous (fun ξ : R2 => 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
          4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)) :=
        (continuous_const.mul (hcont_rpow (γ - 1) (by linarith))).add
          ((continuous_const.mul ((continuous_coord_R2 r).pow 2)).mul (hcont_rpow (γ - 2) (by linarith)))
      simp only [ite_true]
      exact (continuous_const.mul hq1).add ((continuous_coord_R2 r).mul hq2)
    · have hq2 : Continuous (fun ξ : R2 => 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
          4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)) :=
        (continuous_const.mul (hcont_rpow (γ - 1) (by linarith))).add
          ((continuous_const.mul ((continuous_coord_R2 r).pow 2)).mul (hcont_rpow (γ - 2) (by linarith)))
      simp only [h, ite_false]
      exact (continuous_coord_R2 j).mul hq2
  have hcont_P3 : ∀ r, Continuous (psi1P3 γ j r) := fun r => by
    unfold psi1P3
    by_cases h : r = j
    · subst h
      have hq2 : Continuous (fun ξ : R2 => 2 * γ * (‖ξ‖ ^ 2) ^ (γ - 1) +
          4 * γ * (γ - 1) * (ξ r) ^ 2 * (‖ξ‖ ^ 2) ^ (γ - 2)) :=
        (continuous_const.mul (hcont_rpow (γ - 1) (by linarith))).add
          ((continuous_const.mul ((continuous_coord_R2 r).pow 2)).mul (hcont_rpow (γ - 2) (by linarith)))
      have hq3 : Continuous (fun ξ : R2 => 12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
          8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)) :=
        ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_rpow (γ - 2) (by linarith))).add
          ((continuous_const.mul ((continuous_coord_R2 r).pow 3)).mul (hcont_rpow (γ - 3) (by linarith)))
      simp only [ite_true]
      exact (continuous_const.mul hq2).add ((continuous_coord_R2 r).mul hq3)
    · have hq3 : Continuous (fun ξ : R2 => 12 * γ * (γ - 1) * ξ r * (‖ξ‖ ^ 2) ^ (γ - 2) +
          8 * γ * (γ - 1) * (γ - 2) * (ξ r) ^ 3 * (‖ξ‖ ^ 2) ^ (γ - 3)) :=
        ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_rpow (γ - 2) (by linarith))).add
          ((continuous_const.mul ((continuous_coord_R2 r).pow 3)).mul (hcont_rpow (γ - 3) (by linarith)))
      simp only [h, ite_false]
      exact (continuous_coord_R2 j).mul hq3
  have hcont_E : Continuous (fun ξ : R2 => Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by fun_prop
  have hcont_psi : Continuous (psi1 γ j) := by
    have heq : psi1 γ j = fun ξ => c0 * ((psi1P γ j ξ * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
      funext (psi1_eq_P γ j)
    rw [heq]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (hcont_P.mul hcont_E))
  have hcont_H1 : ∀ r, Continuous (psi1H1 γ j r) := fun r =>
    continuous_const.mul (Complex.continuous_ofReal.comp
      (((hcont_P1 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul hcont_P)).mul hcont_E))
  have hcont_H2 : ∀ r, Continuous (psi1H2 γ j r) := fun r =>
    continuous_const.mul (Complex.continuous_ofReal.comp
      ((((hcont_P2 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_P1 r))).add
        ((((continuous_const.mul (continuous_coord_R2 r)).pow 2).sub continuous_const).mul
          hcont_P)).mul hcont_E))
  have hcont_H3 : ∀ r, Continuous (psi1H3 γ j r) := fun r =>
    continuous_const.mul (Complex.continuous_ofReal.comp
      (((((hcont_P3 r).sub ((continuous_const.mul (continuous_coord_R2 r)).mul (hcont_P2 r))).add
        ((continuous_const.mul (((continuous_const.mul (continuous_coord_R2 r)).pow 2).sub
          continuous_const)).mul (hcont_P1 r))).add
        (((((continuous_const.mul (continuous_coord_R2 r)).pow 3).neg).add
          (continuous_const.mul (continuous_coord_R2 r))).mul hcont_P)).mul hcont_E))
  have hprops0 := poly_bound_integrable_and_tendsto (f := psi1 γ j) (C := c0r) (N := 5)
    hcont_psi (norm_nonneg _) (fun ξ => by
      rw [psi1_eq_P γ j ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le]
      have hp := (psi1_poly_bounds hγ3 hγ4 j 0 ξ).1
      calc c0r * (|psi1P γ j ξ| * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))
          ≤ c0r * ((1 + ‖ξ‖ ^ 2) ^ 5 * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by gcongr
        _ = c0r * (1 + ‖ξ‖ ^ 2) ^ 5 * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring)
  have hprops1 : ∀ r, Integrable (psi1H1 γ j r) volume ∧
      (∀ b, Tendsto (fun s => psi1H1 γ j r (eR2 (s, b))) atTop (𝓝 0) ∧
            Tendsto (fun s => psi1H1 γ j r (eR2 (s, b))) atBot (𝓝 0)) ∧
      (∀ a, Tendsto (fun s => psi1H1 γ j r (eR2 (a, s))) atTop (𝓝 0) ∧
            Tendsto (fun s => psi1H1 γ j r (eR2 (a, s))) atBot (𝓝 0)) := fun r => by
    refine poly_bound_integrable_and_tendsto (C := c0r * (9 + α)) (N := 6)
      (hcont_H1 r) (by positivity) (fun ξ => ?_)
    unfold psi1H1; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    obtain ⟨hP, hP1, _, _⟩ := psi1_poly_bounds hγ3 hγ4 j r ξ
    have h2 : |α * ξ r * psi1P γ j ξ| ≤ α * (1 + ‖ξ‖ ^ 2) ^ 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α)]
      calc α * |ξ r| * |psi1P γ j ξ| ≤ α * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 5 := by
            gcongr; exact hcoord r ξ
        _ = α * (1 + ‖ξ‖ ^ 2) ^ 6 := by ring
    have hsub : |psi1P1 γ j r ξ - α * ξ r * psi1P γ j ξ| ≤ (9 + α) * (1 + ‖ξ‖ ^ 2) ^ 6 :=
      (abs_sub _ _).trans (by linarith)
    calc c0r * (|psi1P1 γ j r ξ - α * ξ r * psi1P γ j ξ| * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))
        ≤ c0r * (((9 + α) * (1 + ‖ξ‖ ^ 2) ^ 6) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by
          gcongr
      _ = c0r * (9 + α) * (1 + ‖ξ‖ ^ 2) ^ 6 * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring
  have hprops2 : ∀ r, Integrable (psi1H2 γ j r) volume ∧
      (∀ b, Tendsto (fun s => psi1H2 γ j r (eR2 (s, b))) atTop (𝓝 0) ∧
            Tendsto (fun s => psi1H2 γ j r (eR2 (s, b))) atBot (𝓝 0)) ∧
      (∀ a, Tendsto (fun s => psi1H2 γ j r (eR2 (a, s))) atTop (𝓝 0) ∧
            Tendsto (fun s => psi1H2 γ j r (eR2 (a, s))) atBot (𝓝 0)) := fun r => by
    let C2 : ℝ := 72 + 18 * α + α ^ 2 + α
    refine poly_bound_integrable_and_tendsto (C := c0r * C2) (N := 7)
      (hcont_H2 r) (by positivity) (fun ξ => ?_)
    unfold psi1H2; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    obtain ⟨hP, hP1, hP2, _⟩ := psi1_poly_bounds hγ3 hγ4 j r ξ
    have h2 : |2 * α * ξ r * psi1P1 γ j r ξ| ≤ 18 * α * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
      calc 2 * α * |ξ r| * |psi1P1 γ j r ξ| ≤ 2 * α * (1 + ‖ξ‖ ^ 2) * (9 * (1 + ‖ξ‖ ^ 2) ^ 6) := by
            gcongr; exact hcoord r ξ
        _ = 18 * α * (1 + ‖ξ‖ ^ 2) ^ 7 := by ring
    have h3 : |((α * ξ r) ^ 2 - α) * psi1P γ j ξ| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      rw [abs_mul]
      have ha : |(α * ξ r) ^ 2 - α| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        calc |(α * ξ r) ^ 2 - α| ≤ |(α * ξ r) ^ 2| + |α| := abs_sub _ _
          _ = α ^ 2 * |ξ r| ^ 2 + α := by
              rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_abs, abs_of_nonneg (by positivity)]
          _ ≤ α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 + α * (1 + ‖ξ‖ ^ 2) ^ 2 := by
              have hs1 : |ξ r| ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 2
              have hs2 : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by nlinarith
              nlinarith [sq_nonneg α, show 0 ≤ α by positivity]
          _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
      calc |(α * ξ r) ^ 2 - α| * |psi1P γ j ξ|
          ≤ ((α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 5 := by gcongr
        _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 7 := by ring
    have htot : |psi1P2 γ j r ξ - 2 * α * ξ r * psi1P1 γ j r ξ +
        ((α * ξ r) ^ 2 - α) * psi1P γ j ξ| ≤ C2 * (1 + ‖ξ‖ ^ 2) ^ 7 := by
      have ha1 := abs_add_le (psi1P2 γ j r ξ - 2 * α * ξ r * psi1P1 γ j r ξ)
        (((α * ξ r) ^ 2 - α) * psi1P γ j ξ)
      have ha2 := abs_sub (psi1P2 γ j r ξ) (2 * α * ξ r * psi1P1 γ j r ξ)
      dsimp [C2]; linarith
    calc c0r * (|psi1P2 γ j r ξ - 2 * α * ξ r * psi1P1 γ j r ξ +
            ((α * ξ r) ^ 2 - α) * psi1P γ j ξ| * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))
        ≤ c0r * ((C2 * (1 + ‖ξ‖ ^ 2) ^ 7) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by gcongr
      _ = c0r * C2 * (1 + ‖ξ‖ ^ 2) ^ 7 * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring
  have hprops3 : ∀ r, Integrable (psi1H3 γ j r) volume := fun r => by
    let C3 : ℝ := 504 + 216 * α + 27 * (α ^ 2 + α) + (α ^ 3 + 3 * α ^ 2)
    refine (poly_bound_integrable_and_tendsto (C := c0r * C3) (N := 8)
      (hcont_H3 r) (by positivity) (fun ξ => ?_)).1
    unfold psi1H3; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    obtain ⟨hP, hP1, hP2, hP3⟩ := psi1_poly_bounds hγ3 hγ4 j r ξ
    have h2 : |3 * α * ξ r * psi1P2 γ j r ξ| ≤ 216 * α * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * α)]
      calc 3 * α * |ξ r| * |psi1P2 γ j r ξ| ≤ 3 * α * (1 + ‖ξ‖ ^ 2) * (72 * (1 + ‖ξ‖ ^ 2) ^ 7) := by
            gcongr; exact hcoord r ξ
        _ = 216 * α * (1 + ‖ξ‖ ^ 2) ^ 8 := by ring
    have h3 : |3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ| ≤ 27 * (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have ha : |(α * ξ r) ^ 2 - α| ≤ (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        calc |(α * ξ r) ^ 2 - α| ≤ |(α * ξ r) ^ 2| + |α| := abs_sub _ _
          _ = α ^ 2 * |ξ r| ^ 2 + α := by
              rw [abs_of_nonneg (sq_nonneg _), mul_pow, sq_abs, abs_of_nonneg (by positivity)]
          _ ≤ α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 + α * (1 + ‖ξ‖ ^ 2) ^ 2 := by
              have hs1 : |ξ r| ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 2
              have hs2 : 1 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by nlinarith
              nlinarith [sq_nonneg α, show 0 ≤ α by positivity]
          _ = (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
      calc 3 * |(α * ξ r) ^ 2 - α| * |psi1P1 γ j r ξ|
          ≤ 3 * ((α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 2) * (9 * (1 + ‖ξ‖ ^ 2) ^ 6) := by gcongr
        _ = 27 * (α ^ 2 + α) * (1 + ‖ξ‖ ^ 2) ^ 8 := by ring
    have h4 : |(-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * psi1P γ j ξ| ≤
        (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      rw [abs_mul]
      have ha : |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r| ≤ (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3 := by
        calc |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r|
            ≤ |-(α * ξ r) ^ 3| + |3 * α ^ 2 * ξ r| := abs_add_le _ _
          _ = α ^ 3 * |ξ r| ^ 3 + 3 * α ^ 2 * |ξ r| := by
              rw [abs_neg, abs_pow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α),
                abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * α ^ 2)]
              ring
          _ ≤ α ^ 3 * (1 + ‖ξ‖ ^ 2) ^ 3 + 3 * α ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 3 := by
              have hs1 : |ξ r| ^ 3 ≤ (1 + ‖ξ‖ ^ 2) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcoord r ξ) 3
              have hs2 : |ξ r| ≤ (1 + ‖ξ‖ ^ 2) ^ 3 :=
                (hcoord r ξ).trans (le_self_pow₀ hge1 (by norm_num))
              nlinarith [pow_nonneg (show 0 ≤ α by positivity) 3, sq_nonneg α]
          _ = (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3 := by ring
      calc |-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r| * |psi1P γ j ξ|
          ≤ ((α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3) * (1 + ‖ξ‖ ^ 2) ^ 5 := by gcongr
        _ = (α ^ 3 + 3 * α ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 8 := by ring
    have htot : |psi1P3 γ j r ξ - 3 * α * ξ r * psi1P2 γ j r ξ +
        3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ +
        (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * psi1P γ j ξ| ≤ C3 * (1 + ‖ξ‖ ^ 2) ^ 8 := by
      have ha1 := abs_add_le
        (psi1P3 γ j r ξ - 3 * α * ξ r * psi1P2 γ j r ξ + 3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ)
        ((-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * psi1P γ j ξ)
      have ha2 := abs_add_le (psi1P3 γ j r ξ - 3 * α * ξ r * psi1P2 γ j r ξ)
        (3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ)
      have ha3 := abs_sub (psi1P3 γ j r ξ) (3 * α * ξ r * psi1P2 γ j r ξ)
      dsimp [C3]; linarith
    calc c0r * (|psi1P3 γ j r ξ - 3 * α * ξ r * psi1P2 γ j r ξ +
            3 * ((α * ξ r) ^ 2 - α) * psi1P1 γ j r ξ +
            (-(α * ξ r) ^ 3 + 3 * α ^ 2 * ξ r) * psi1P γ j ξ| * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))
        ≤ c0r * ((C3 * (1 + ‖ξ‖ ^ 2) ^ 8) * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) := by gcongr
      _ = c0r * C3 * (1 + ‖ξ‖ ^ 2) ^ 8 * Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring
  obtain ⟨hd0_1, hd0_2, hd0_3, hd1_1, hd1_2, hd1_3⟩ := psi1_derivs hγ3 j
  have hk := kernel_decay_from_ibp hcont_psi hprops0.1
    (hprops1 0).1 (hprops2 0).1 (hprops3 0)
    (hprops1 1).1 (hprops2 1).1 (hprops3 1)
    hd0_1 hd0_2 hd0_3 hd1_1 hd1_2 hd1_3
    hprops0.2.1 (hprops1 0).2.1 (hprops2 0).2.1
    hprops0.2.2 (hprops1 1).2.2 (hprops2 1).2.2 hq'
  exact ⟨hprops0.1, hk.1, hk.2.1, hk.2.2⟩

/-! ### Section 4: Convolution-Fourier Identity, Scaling, and Hölder Bound -/

private lemma fourierInv_comp_sqrt_smul (H : R2 → ℂ) {s : ℝ} (hs : 0 < s) (z : R2) :
    𝓕⁻ (fun ξ : R2 => H (Real.sqrt s • ξ)) z =
      ((s⁻¹ : ℝ) : ℂ) * 𝓕⁻ H ((Real.sqrt s)⁻¹ • z) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let F : R2 → ℂ := fun η =>
    Complex.exp (↑(2 * Real.pi * inner ℝ η ((Real.sqrt s)⁻¹ • z)) * Complex.I) • H η
  have hre : (fun ξ : R2 =>
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • H (Real.sqrt s • ξ)) =
      fun ξ : R2 => F (Real.sqrt s • ξ) := by
    ext ξ
    dsimp only [F]
    congr 2
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hmul : Real.sqrt s * ((Real.sqrt s)⁻¹ * inner ℝ ξ z) = inner ℝ ξ z := by
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hmul]
  rw [hre]
  have hsc := Measure.integral_comp_smul (volume : Measure R2) F (Real.sqrt s)
  have hdim : Module.finrank ℝ R2 = 2 := by simp [R2]
  rw [hdim, Real.sq_sqrt hs.le, abs_of_pos (inv_pos.mpr hs), Complex.real_smul] at hsc
  exact hsc

private lemma eLpNorm_fourierInv_comp_sqrt_smul {H : R2 → ℂ} {s q q' : ℝ}
    (hs : 0 < s) (hq : q.HolderConjugate q') (hmeas : AEStronglyMeasurable (𝓕⁻ H) volume) :
    eLpNorm (𝓕⁻ (fun ξ : R2 => H (Real.sqrt s • ξ))) (ENNReal.ofReal q') volume =
      ENNReal.ofReal (s ^ (-(1 / q))) * eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume := by
  have hq'pos : 0 < q' := by linarith [hq.symm.lt]
  have hq'0 : ENNReal.ofReal q' ≠ 0 := by simp [hq'pos]
  have hq'top : ENNReal.ofReal q' ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'top, ENNReal.toReal_ofReal hq'pos.le]
  have hr : (Real.sqrt s)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
  have heq : (∫⁻ z : R2, ‖𝓕⁻ (fun ξ => H (Real.sqrt s • ξ)) z‖ₑ ^ q') =
      ENNReal.ofReal (s⁻¹) ^ q' *
        ∫⁻ z : R2, ‖𝓕⁻ H ((Real.sqrt s)⁻¹ • z)‖ₑ ^ q' := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq'pos.le ENNReal.ofReal_ne_top).ne]
    refine lintegral_congr fun z => ?_
    rw [fourierInv_comp_sqrt_smul H hs z, enorm_mul, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ENNReal.mul_rpow_of_nonneg _ _ hq'pos.le]
  have hmap : Measure.map (fun z : R2 => (Real.sqrt s)⁻¹ • z) volume =
      ENNReal.ofReal s • (volume : Measure R2) := by
    ext t ht
    rw [Measure.map_apply (continuous_const_smul _).measurable ht,
      Measure.addHaar_preimage_smul volume hr t]
    have hdim : Module.finrank ℝ R2 = 2 := by simp [R2]
    rw [hdim, inv_pow, Real.sq_sqrt hs.le, inv_inv, abs_of_pos hs]
    simp
  have hlint : (∫⁻ z : R2, ‖𝓕⁻ H ((Real.sqrt s)⁻¹ • z)‖ₑ ^ q') =
      ENNReal.ofReal s * ∫⁻ w : R2, ‖𝓕⁻ H w‖ₑ ^ q' := by
    have h1 := lintegral_map' (μ := (volume : Measure R2))
      (f := fun w : R2 => ‖𝓕⁻ H w‖ₑ ^ q') (g := fun z : R2 => (Real.sqrt s)⁻¹ • z)
      (by
        rw [hmap]
        exact (hmeas.enorm.pow_const q').smul_measure _)
      (continuous_const_smul _).measurable.aemeasurable
    rw [hmap, lintegral_smul_measure] at h1
    simpa [smul_eq_mul] using h1.symm
  rw [heq, hlint, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq'pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  have hexp : -1 + 1 / q' = -(1 / q) := by
    have := hq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  calc s⁻¹ * s ^ (1 / q') = s ^ (-1 : ℝ) * s ^ (1 / q') := by rw [Real.rpow_neg_one]
    _ = s ^ (-1 + 1 / q') := (Real.rpow_add hs _ _).symm
    _ = s ^ (-(1 / q)) := by rw [hexp]

private lemma conv_fourierInv_eq {H G : R2 → ℂ}
    (hK_int : Integrable (𝓕⁻ H) volume)
    (hH_inv : 𝓕 (𝓕⁻ H) = H) (hG_int : Integrable G volume) (x : R2) :
    ∫ y : R2, 𝓕⁻ H (x - y) * 𝓕⁻ G y =
      ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * (H ξ * G ξ) := by
  have hjoint : Integrable (fun p : R2 × R2 =>
      𝓕⁻ H (x - p.1) * (Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) * G p.2))
      (volume.prod volume) := by
    have hK_sub : Integrable (fun y : R2 => 𝓕⁻ H (x - y)) volume := hK_int.comp_sub_left x
    refine (hK_sub.norm.mul_prod hG_int.norm).mono' ?_ (Eventually.of_forall fun ⟨y, ξ⟩ => ?_)
    · exact (hK_sub.aestronglyMeasurable.comp_fst).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_int.aestronglyMeasurable.comp_snd)
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlhs : ∫ y : R2, 𝓕⁻ H (x - y) * 𝓕⁻ G y =
      ∫ y : R2, ∫ ξ : R2, 𝓕⁻ H (x - y) *
        (Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I) * G ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    conv_lhs => arg 2; rw [Real.fourierInv_eq']
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm]
  rw [hlhs, integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hinner : ∫ y : R2, 𝓕⁻ H (x - y) *
        (Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I) * G ξ) =
      (∫ y : R2, 𝓕⁻ H (x - y) * Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I)) * G ξ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
  rw [hinner]
  have hsub : ∫ y : R2, 𝓕⁻ H (x - y) * Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I) =
      Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * 𝓕 (𝓕⁻ H) ξ := by
    have h1 := integral_sub_left_eq_self
      (fun z : R2 => 𝓕⁻ H z * Complex.exp (↑(2 * Real.pi * inner ℝ (x - z) ξ) * Complex.I))
      volume x
    have hsimp : (fun y : R2 =>
        𝓕⁻ H (x - y) * Complex.exp (↑(2 * Real.pi * inner ℝ (x - (x - y)) ξ) * Complex.I)) =
        fun y : R2 =>
          𝓕⁻ H (x - y) * Complex.exp (↑(2 * Real.pi * inner ℝ y ξ) * Complex.I) := by
      ext y; simp
    rw [hsimp] at h1
    rw [h1, Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hexp : Complex.exp (↑(2 * Real.pi * inner ℝ (x - z) ξ) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [inner_sub_left]
      push_cast; ring
    rw [hexp, smul_eq_mul]
    ring
  rw [hsub, hH_inv]
  ring

private lemma norm_conv_le_eLpNorm {K g : R2 → ℂ} {q q' : ℝ} {x : R2}
    (hq : q.HolderConjugate q') (hK_meas : AEStronglyMeasurable K volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hKg_int : Integrable (fun y : R2 => K (x - y) * g y) volume) :
    ENNReal.ofReal ‖∫ y : R2, K (x - y) * g y‖ ≤
      eLpNorm K (ENNReal.ofReal q') volume * eLpNorm g (ENNReal.ofReal q) volume := by
  have hqpos : 0 < q := by linarith [hq.lt]
  have hq'pos : 0 < q' := by linarith [hq.symm.lt]
  have h1 : ‖∫ y : R2, K (x - y) * g y‖ ≤ ∫ y : R2, ‖K (x - y)‖ * ‖g y‖ := by
    simpa [norm_mul] using norm_integral_le_integral_norm (fun y : R2 => K (x - y) * g y)
  have hK_sub_meas : AEStronglyMeasurable (fun y : R2 => K (x - y)) volume :=
    hK_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  calc ENNReal.ofReal ‖∫ y : R2, K (x - y) * g y‖
      ≤ ENNReal.ofReal (∫ y : R2, ‖K (x - y)‖ * ‖g y‖) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ y : R2, ENNReal.ofReal (‖K (x - y)‖ * ‖g y‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal (by simpa [norm_mul] using hKg_int.norm)
          (Eventually.of_forall fun y => by positivity)]
    _ = ∫⁻ y : R2, (fun y => ‖K (x - y)‖ₑ) y * (fun y => ‖g y‖ₑ) y := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ (∫⁻ y : R2, ‖K (x - y)‖ₑ ^ q') ^ (1 / q') * (∫⁻ y : R2, ‖g y‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hq.symm hK_sub_meas.enorm hg_meas.enorm
    _ = (∫⁻ z : R2, ‖K z‖ₑ ^ q') ^ (1 / q') * (∫⁻ y : R2, ‖g y‖ₑ ^ q) ^ (1 / q) := by
        rw [lintegral_sub_left_eq_self (fun z : R2 => ‖K z‖ₑ ^ q') x]
    _ = eLpNorm K (ENNReal.ofReal q') volume * eLpNorm g (ENNReal.ofReal q) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq'pos]) ENNReal.ofReal_ne_top,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hqpos]) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hq'pos.le, ENNReal.toReal_ofReal hqpos.le]

private lemma scaled_kernel_conv_bound {H G : R2 → ℂ} {s q q' : ℝ} {x : R2}
    (hs : 0 < s) (hq : q.HolderConjugate q')
    (hH_cont : Continuous H) (hH_int : Integrable H volume)
    (hK_int : Integrable (𝓕⁻ H) volume) (hG_int : Integrable G volume)
    (hK_Lp : eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume < ⊤)
    (hB_lt : eLpNorm (𝓕⁻ G) (ENNReal.ofReal q) volume < ⊤) :
    ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        (H (Real.sqrt s • ξ) * G ξ)‖ ≤
      s ^ (-(1 / q)) * (eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume).toReal *
        (eLpNorm (𝓕⁻ G) (ENNReal.ofReal q) volume).toReal := by
  let Hs : R2 → ℂ := fun ξ => H (Real.sqrt s • ξ)
  have hHs_cont : Continuous Hs := hH_cont.comp (continuous_const_smul _)
  have hHs_int : Integrable Hs volume := hH_int.comp_smul (Real.sqrt_pos.mpr hs).ne'
  have hKs_int : Integrable (𝓕⁻ Hs) volume := by
    have heq : 𝓕⁻ Hs = fun z => ((s⁻¹ : ℝ) : ℂ) * 𝓕⁻ H ((Real.sqrt s)⁻¹ • z) :=
      funext (fourierInv_comp_sqrt_smul H hs)
    rw [heq]
    exact (hK_int.comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')).const_mul _
  have hFHs_int : Integrable (𝓕 Hs) volume := by
    have heq : 𝓕 Hs = fun z => 𝓕⁻ Hs (-z) := by
      ext z; rw [Real.fourier_eq', Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [inner_neg_right]
    rw [heq]; exact hKs_int.comp_neg
  have hKs_inv : 𝓕 (𝓕⁻ Hs) = Hs := hHs_cont.fourier_fourierInv_eq hHs_int hFHs_int
  have hconv := conv_fourierInv_eq hKs_int hKs_inv hG_int x
  rw [← hconv]
  have hB_meas : AEStronglyMeasurable (𝓕⁻ G) volume :=
    (continuous_fourierInv_of_integrable hG_int).aestronglyMeasurable
  have hKg_int : Integrable (fun y : R2 => 𝓕⁻ Hs (x - y) * 𝓕⁻ G y) volume := by
    let Bsup : ℝ := ∫ ξ : R2, ‖G ξ‖
    refine ((hKs_int.comp_sub_left x).norm.const_mul Bsup).mono'
      ((hKs_int.comp_sub_left x).aestronglyMeasurable.mul hB_meas)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    have hby : ‖𝓕⁻ G y‖ ≤ Bsup := by
      rw [Real.fourierInv_eq']
      calc ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) • G ξ‖
          ≤ ∫ ξ : R2, ‖Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) • G ξ‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ξ : R2, ‖G ξ‖ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ‖𝓕⁻ Hs (x - y)‖ * ‖𝓕⁻ G y‖ ≤ ‖𝓕⁻ Hs (x - y)‖ * Bsup := by gcongr
      _ = Bsup * ‖𝓕⁻ Hs (x - y)‖ := mul_comm _ _
  have hhold := norm_conv_le_eLpNorm hq hKs_int.aestronglyMeasurable hB_meas hKg_int
  rw [eLpNorm_fourierInv_comp_sqrt_smul hs hq hK_int.aestronglyMeasurable] at hhold
  have hfin : ENNReal.ofReal (s ^ (-(1 / q))) *
      eLpNorm (𝓕⁻ H) (ENNReal.ofReal q') volume *
      eLpNorm (𝓕⁻ G) (ENNReal.ofReal q) volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_Lp.ne) hB_lt.ne
  have hto := ENNReal.toReal_mono hfin hhold
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _)] at hto
  exact hto

/-! ### Section 5: Scalar Interpolation Inequality on `𝓢(ℝ², ℂ)` -/

private noncomputable def scalarFracDeriv (β : ℝ) (f : SchwartzMap R2 ℂ) : R2 → ℂ :=
  𝓕⁻ (fun ξ : R2 => (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (⇑f) ξ)

private lemma integrable_rpow_mul_fourier (β : ℝ) (hβ : 0 ≤ β) (f : SchwartzMap R2 ℂ) :
    Integrable (fun ξ : R2 => (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (⇑f) ξ) volume := by
  let N : ℕ := Nat.ceil β
  have hβN : β ≤ (N : ℝ) := Nat.le_ceil β
  let hF : SchwartzMap R2 ℂ := 𝓕 f
  have hdom : Integrable (fun ξ : R2 => (1 + ‖ξ‖) ^ N * ‖𝓕 (⇑f) ξ‖) volume := by
    have h1 : Integrable (fun ξ : R2 => (1 + ‖ξ‖) ^ N * ‖hF ξ‖) volume := by
      have hbd := hF.integrable_pow_mul volume N
      have h0 := hF.integrable (μ := volume)
      have hpow : ∀ ξ : R2, (1 + ‖ξ‖) ^ N ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
        intro ξ
        by_cases h : ‖ξ‖ ≤ 1
        · calc (1 + ‖ξ‖) ^ N ≤ (1 + 1) ^ N := by gcongr
            _ = 2 ^ N * 1 := by ring
            _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
              nlinarith [pow_nonneg (norm_nonneg ξ) N, pow_pos (by norm_num : (0 : ℝ) < 2) N]
        · push Not at h
          calc (1 + ‖ξ‖) ^ N ≤ (‖ξ‖ + ‖ξ‖) ^ N := by gcongr
            _ = 2 ^ N * ‖ξ‖ ^ N := by rw [← two_mul, mul_pow]
            _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      refine ((h0.norm.add hbd).const_mul (2 ^ N)).mono'
        (by fun_prop) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc (1 + ‖ξ‖) ^ N * ‖hF ξ‖ ≤ (2 ^ N * (1 + ‖ξ‖ ^ N)) * ‖hF ξ‖ := by gcongr; exact hpow ξ
        _ = 2 ^ N * (‖hF ξ‖ + ‖ξ‖ ^ N * ‖hF ξ‖) := by ring
    simpa [hF, SchwartzMap.fourier_coe] using h1
  refine (hdom.const_mul ((2 * Real.pi) ^ β)).mono'
    (AEStronglyMeasurable.smul
      (Continuous.aestronglyMeasurable
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_norm).rpow_const (fun _ => Or.inr hβ))))
      (continuous_fourier_of_integrable f.integrable).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  have hle : ‖ξ‖ ^ β ≤ (1 + ‖ξ‖) ^ N := by
    calc ‖ξ‖ ^ β ≤ (1 + ‖ξ‖) ^ β := Real.rpow_le_rpow (norm_nonneg _) (by linarith) hβ
      _ ≤ (1 + ‖ξ‖) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hβN
      _ = (1 + ‖ξ‖) ^ N := Real.rpow_natCast _ _
  calc (2 * Real.pi) ^ β * ‖ξ‖ ^ β * ‖𝓕 (⇑f) ξ‖
      ≤ (2 * Real.pi) ^ β * (1 + ‖ξ‖) ^ N * ‖𝓕 (⇑f) ξ‖ := by gcongr
    _ = (2 * Real.pi) ^ β * ((1 + ‖ξ‖) ^ N * ‖𝓕 (⇑f) ξ‖) := by ring

private lemma rem_factor_eq (k : ℕ) (hk : 1 ≤ k) (β γ t : ℝ) (ht : 0 < t)
    (hγ : 2 * γ + β = 2 * (k : ℝ)) (j : Fin 2) (ξ : R2) :
    ((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
      Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) *
      ((2 * Real.pi * Complex.I) * (ξ j : ℂ)) =
    ((t ^ (k - 1) : ℝ) : ℂ) *
      (((t ^ (β / 2 - (k : ℝ) - 1 / 2) : ℝ) : ℂ) *
        psi1 γ j (Real.sqrt t • ξ) * (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ)) := by
  by_cases hξ0 : ‖ξ‖ = 0
  · have hξ : ξ = 0 := norm_eq_zero.mp hξ0
    subst hξ; simp [psi1, zero_pow (by omega : k ≠ 0)]
  · have hξpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0)
    have hreal : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k =
        t ^ (β / 2 - (k : ℝ) - 1 / 2) * Real.sqrt t * (2 * Real.pi) ^ (2 * γ) *
          (t * ‖ξ‖ ^ 2) ^ γ * (2 * Real.pi * ‖ξ‖) ^ β := by
      have ht_exp : (β / 2 - (k : ℝ) - 1 / 2) + 1 / 2 + γ = 0 := by linarith
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) = (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k := by
        rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
        congr 1; ring
      rw [← h1, ← hγ, Real.rpow_add (mul_pos hpi_pos hξpos),
        Real.mul_rpow hpi_pos.le hξpos.le, Real.mul_rpow ht.le (sq_nonneg ‖ξ‖), Real.sqrt_eq_rpow]
      have hnorm_eq : (‖ξ‖ ^ 2) ^ γ = ‖ξ‖ ^ (2 * γ) := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξpos.le]; push_cast; rfl
      have ht_eq : t ^ (β / 2 - (k : ℝ) - 1 / 2) * t ^ (1 / 2 : ℝ) * t ^ γ = 1 := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht, ht_exp, Real.rpow_zero]
      rw [hnorm_eq]
      calc (2 * Real.pi) ^ (2 * γ) * ‖ξ‖ ^ (2 * γ) * (2 * Real.pi * ‖ξ‖) ^ β
          = 1 * (2 * Real.pi) ^ (2 * γ) * ‖ξ‖ ^ (2 * γ) * (2 * Real.pi * ‖ξ‖) ^ β := by ring
        _ = (t ^ (β / 2 - (k : ℝ) - 1 / 2) * t ^ (1 / 2 : ℝ) * t ^ γ) *
              (2 * Real.pi) ^ (2 * γ) * ‖ξ‖ ^ (2 * γ) * (2 * Real.pi * ‖ξ‖) ^ β := by rw [ht_eq]
        _ = _ := by ring
    have hnorm_smul : ‖Real.sqrt t • ξ‖ ^ 2 = t * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le]
    have hcast := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_mul] at hcast
    have hexp_eq : 4 * Real.pi ^ 2 * (t * ‖ξ‖ ^ 2) = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t := by ring
    rw [psi1, PiLp.smul_apply, smul_eq_mul, hnorm_smul, hexp_eq]
    simp only [Complex.ofReal_mul]
    rw [hcast]
    ring

private lemma fourier_lineDeriv_coord (f : SchwartzMap R2 ℂ) (j : Fin 2) (ξ : R2) :
    𝓕 (⇑(LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) f)) ξ =
      (2 * Real.pi * Complex.I) * (ξ j : ℂ) * 𝓕 (⇑f) ξ := by
  let ej : R2 := EuclideanSpace.single j (1 : ℝ)
  have h := SchwartzMap.fourier_lineDerivOp_eq f ej
  have hξ := congrFun (congrArg DFunLike.coe h) ξ
  have htmp : Function.HasTemperateGrowth (fun x : R2 => inner ℝ x ej) :=
    ((innerSL ℝ).flip ej).hasTemperateGrowth
  simp only [SchwartzMap.fourier_coe, smul_apply] at hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply htmp] at hξ
  rw [hξ, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, Complex.real_smul,
    smul_eq_mul, SchwartzMap.fourier_coe]
  ring

private lemma scalar_interpolation_bound {q β : ℝ} (hq : 2 < q) (hβ : 1 + 2 / q < β) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (f : SchwartzMap R2 ℂ) (j : Fin 2) (x : R2),
        let ej : R2 := EuclideanSpace.single j (1 : ℝ)
        let df : SchwartzMap R2 ℂ := LineDeriv.lineDerivOp ej f
        let α : ℝ := 2 / (q * (β - 1))
        ENNReal.ofReal ‖df x‖ ≤
          ENNReal.ofReal C₀ *
            (eLpNorm (⇑df) (ENNReal.ofReal q) volume) ^ (1 - α) *
            (eLpNorm (scalarFracDeriv β f) (ENNReal.ofReal q) volume) ^ α := by
  let q' : ℝ := q / (q - 1)
  have hq_conj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp [q']
    have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hq1]
    ring
  have hq'1 : 1 < q' := hq_conj.symm.lt
  let k : ℕ := Nat.floor (β / 2) + 4
  have hk1 : 1 ≤ k := by omega
  let γ : ℝ := (2 * (k : ℝ) - β) / 2
  have hγ3 : 3 < γ := by
    have hfl : β / 2 < (Nat.floor (β / 2) : ℝ) + 1 := Nat.lt_floor_add_one (β / 2)
    dsimp [γ, k]; push_cast; linarith
  have hγ4 : γ ≤ 4 := by
    have hfl : (Nat.floor (β / 2) : ℝ) ≤ β / 2 :=
      Nat.floor_le (by linarith [div_pos two_pos (by linarith : 0 < q)])
    dsimp [γ, k]; push_cast; linarith
  have hphi := fun m => phi1_kernel_props m hq'1
  have hpsi := fun j => psi1_kernel_props hγ3 hγ4 j hq'1
  let C₁ : ℝ := (∑ m ∈ Finset.range k, (eLpNorm (𝓕⁻ (phi1 m)) (ENNReal.ofReal q') volume).toReal) + 1
  let Mψ : ℝ := max (eLpNorm (𝓕⁻ (psi1 γ 0)) (ENNReal.ofReal q') volume).toReal
                     (eLpNorm (𝓕⁻ (psi1 γ 1)) (ENNReal.ofReal q') volume).toReal
  let p_exp : ℝ := (β - 1) / 2 - 1 / q
  have hp_pos : 0 < p_exp := by
    have h2 : 2 / q = 2 * (1 / q) := by ring
    dsimp [p_exp]; linarith
  let C₂ : ℝ := Mψ / (((k - 1).factorial : ℝ) * p_exp) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ ∑ m ∈ Finset.range k, (eLpNorm (𝓕⁻ (phi1 m)) (ENNReal.ofReal q') volume).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    dsimp [C₁]; linarith
  have hC₂_pos : 0 < C₂ := by
    have hMψ : 0 ≤ Mψ := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
    have hden : 0 < ((k - 1).factorial : ℝ) * p_exp := by
      have : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have : 0 ≤ Mψ / (((k - 1).factorial : ℝ) * p_exp) := div_nonneg hMψ hden.le
    dsimp [C₂]; linarith
  refine ⟨C₁ + C₂, by linarith, fun f j x => ?_⟩
  dsimp only
  let ej : R2 := EuclideanSpace.single j (1 : ℝ)
  let df : SchwartzMap R2 ℂ := LineDeriv.lineDerivOp ej f
  let α : ℝ := 2 / (q * (β - 1))
  let A_e := eLpNorm (⇑df) (ENNReal.ofReal q) volume
  let B_e := eLpNorm (scalarFracDeriv β f) (ENNReal.ofReal q) volume
  change ENNReal.ofReal ‖df x‖ ≤ ENNReal.ofReal (C₁ + C₂) * A_e ^ (1 - α) * B_e ^ α
  have hβ1 : 0 < β - 1 := by linarith [div_pos two_pos (by linarith : 0 < q)]
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    have h1 : 2 / q < β - 1 := by linarith
    rwa [div_lt_iff₀ (by linarith : 0 < q), mul_comm] at h1
  have hA_lt_top : A_e < ⊤ := (df.memLp (ENNReal.ofReal q) volume).eLpNorm_lt_top
  by_cases hBtop : B_e = ⊤
  · by_cases hA0 : A_e = 0
    · have hae : (⇑df : R2 → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff df.continuous.aestronglyMeasurable (by simp; linarith)).mp hA0
      have h0 : df x = 0 := congrFun (Measure.eq_of_ae_eq hae df.continuous continuous_const) x
      rw [h0, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
    · rw [hBtop, ENNReal.top_rpow_of_pos hα_pos]
      have h1 : ENNReal.ofReal (C₁ + C₂) * A_e ^ (1 - α) ≠ 0 := by
        refine mul_ne_zero (by simp; linarith) ?_
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_lt_top.ne).ne'
      rw [ENNReal.mul_top h1]
      exact le_top
  · have hB_lt_top : B_e < ⊤ := lt_top_iff_ne_top.mpr hBtop
    have htwo : ∀ T : ℝ, 0 < T →
        ‖df x‖ ≤ C₁ * T ^ (-(1 / q)) * A_e.toReal + C₂ * T ^ p_exp * B_e.toReal := by
      intro T hT
      let hFdf : SchwartzMap R2 ℂ := 𝓕 df
      have hFdf_int : Integrable (𝓕 (⇑df)) volume := by
        simpa [hFdf, SchwartzMap.fourier_coe] using hFdf.integrable (μ := volume)
      have hFdf_pow : Integrable (fun ξ : R2 => ‖ξ‖ ^ (2 * k) * ‖𝓕 (⇑df) ξ‖) volume := by
        simpa [hFdf, SchwartzMap.fourier_coe] using hFdf.integrable_pow_mul volume (2 * k)
      have hdf_inv : df x =
          ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * 𝓕 (⇑df) ξ := by
        have h := df.continuous.fourierInv_fourier_eq df.integrable hFdf_int
        have hx := congrFun h x
        rw [← hx, Real.fourierInv_eq']
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [real_inner_comm, smul_eq_mul]
      have hjoint_rem : Integrable (fun p : R2 × ℝ =>
          Complex.exp (↑(2 * Real.pi * inner ℝ x p.1) * Complex.I) *
            (((p.2 ^ (k - 1) * (4 * Real.pi ^ 2 * ‖p.1‖ ^ 2) ^ k *
              Real.exp (-(4 * Real.pi ^ 2 * ‖p.1‖ ^ 2 * p.2)) : ℝ) : ℂ) * 𝓕 (⇑df) p.1))
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
        let Cdom : ℝ := T ^ (k - 1) * (4 * Real.pi ^ 2) ^ k
        have hprod_dom := (hFdf_pow.const_mul Cdom).mul_prod
          (integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc (0 : ℝ) T)))
        refine hprod_dom.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              hFdf_int.aestronglyMeasurable.comp_fst)) ?_
        have hae : ∀ᵐ p : R2 × ℝ ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))),
            p.2 ∈ Set.Ioc (0 : ℝ) T := by
          rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
          exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc
        filter_upwards [hae] with ⟨ξ, t⟩ ht
        have ht0 : 0 ≤ t := ht.1.le
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_one]
        have ht1 : t ^ (k - 1) ≤ T ^ (k - 1) := pow_le_pow_left₀ ht0 ht.2 (k - 1)
        have hexp : Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have h0 : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t := by positivity
            linarith)
        have hpow_eq : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k = (4 * Real.pi ^ 2) ^ k * ‖ξ‖ ^ (2 * k) := by
          rw [mul_pow, ← pow_mul]
        rw [hpow_eq]; dsimp [Cdom]
        calc t ^ (k - 1) * ((4 * Real.pi ^ 2) ^ k * ‖ξ‖ ^ (2 * k)) *
              Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) * ‖𝓕 (⇑df) ξ‖
            ≤ T ^ (k - 1) * ((4 * Real.pi ^ 2) ^ k * ‖ξ‖ ^ (2 * k)) * 1 * ‖𝓕 (⇑df) ξ‖ := by gcongr
          _ = T ^ (k - 1) * (4 * Real.pi ^ 2) ^ k * (‖ξ‖ ^ (2 * k) * ‖𝓕 (⇑df) ξ‖) := by ring
      have hinner_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
          (∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
            (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
              Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)) =
          ((t ^ (k - 1) : ℝ) : ℂ) * ((t ^ (β / 2 - (k : ℝ) - 1 / 2) : ℝ) : ℂ) *
            ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (psi1 γ j (Real.sqrt t • ξ) *
                ((((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (⇑f) ξ)) := by
        intro t ht
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [fourier_lineDeriv_coord f j ξ, smul_eq_mul]
        have hfac := rem_factor_eq k hk1 β γ t ht.1 (by dsimp [γ]; ring) j ξ
        calc Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) *
                (2 * ↑Real.pi * Complex.I * ↑(ξ j) * 𝓕 (⇑f) ξ))
            = Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              ((((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) *
                (2 * ↑Real.pi * Complex.I * ↑(ξ j))) * 𝓕 (⇑f) ξ) := by ring
          _ = Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (((((t ^ (k - 1) : ℝ) : ℂ) * (((t ^ (β / 2 - ↑k - 1 / 2) : ℝ) : ℂ) *
                psi1 γ j (Real.sqrt t • ξ) * (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ))) *
                𝓕 (⇑f) ξ)) := by
              rw [hfac]
          _ = _ := by ring
      have hsplit : df x =
          (∑ m ∈ Finset.range k,
            ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)) +
          (1 / ((k - 1).factorial : ℝ) : ℂ) *
            ∫ t in Set.Ioc (0 : ℝ) T,
              ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                  Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ) := by
        have hpt : ∀ ξ : R2,
            Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * 𝓕 (⇑df) ξ =
            (∑ m ∈ Finset.range k,
              Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)) +
            (1 / ((k - 1).factorial : ℝ) : ℂ) *
              ∫ t in Set.Ioc (0 : ℝ) T,
                Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                  (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ) := by
          intro ξ
          have h1 := exp_taylor_integral_eq k hk1 (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) T
          have h1c : (1 : ℂ) =
              (∑ m ∈ Finset.range k, phi1 m (Real.sqrt T • ξ)) +
              (1 / ((k - 1).factorial : ℝ) : ℂ) *
                ∫ t in Set.Ioc (0 : ℝ) T,
                  ((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) := by
            rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_ofReal]
            have h1' : (1 : ℝ) =
                (∑ m ∈ Finset.range k,
                  (4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2) ^ m / (m.factorial : ℝ) *
                    Real.exp (-(4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2))) +
                1 / ((k - 1).factorial : ℝ) *
                  ∫ t in (0 : ℝ)..T,
                    t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                      Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) := by
              conv_lhs => rw [h1, Finset.sum_mul]
              congr 1
              · refine Finset.sum_congr rfl fun m _ => ?_
                have hns : ‖Real.sqrt T • ξ‖ ^ 2 = T * ‖ξ‖ ^ 2 := by
                  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg T), mul_pow,
                    Real.sq_sqrt hT.le]
                rw [hns]
                have he1 : -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * T = -(4 * Real.pi ^ 2 * (T * ‖ξ‖ ^ 2)) := by
                  ring
                rw [he1]
                congr 1
                have he2 : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * T = 4 * Real.pi ^ 2 * (T * ‖ξ‖ ^ 2) := by
                  ring
                rw [he2]
              · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun t _ => ?_
                have he1 : -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t = -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t) := by
                  ring
                rw [he1]; ring
            have hcast := congrArg Complex.ofReal h1'
            simp only [Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_sum,
              Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at hcast
            simpa [phi1] using hcast
          calc Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * 𝓕 (⇑df) ξ
              = Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * (1 * 𝓕 (⇑df) ξ) := by
                ring
            _ = Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                  (((∑ m ∈ Finset.range k, phi1 m (Real.sqrt T • ξ)) +
                    (1 / ((k - 1).factorial : ℝ) : ℂ) *
                      ∫ t in Set.Ioc (0 : ℝ) T,
                        ((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                          Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) *
                    𝓕 (⇑df) ξ) := by rw [← h1c]
            _ = (∑ m ∈ Finset.range k,
                  Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                    (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)) +
                (1 / ((k - 1).factorial : ℝ) : ℂ) *
                  ∫ t in Set.Ioc (0 : ℝ) T,
                    Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                      (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                        Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ) := by
                rw [add_mul, mul_add]
                congr 1
                · rw [Finset.sum_mul, Finset.mul_sum]
                · calc Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                        ((1 / ((k - 1).factorial : ℝ) : ℂ) *
                          (∫ t in Set.Ioc (0 : ℝ) T,
                            ((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                              Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) * 𝓕 (⇑df) ξ)
                      = (1 / ((k - 1).factorial : ℝ) : ℂ) *
                        ((Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * 𝓕 (⇑df) ξ) *
                          ∫ t in Set.Ioc (0 : ℝ) T,
                            ((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                              Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) := by ring
                    _ = (1 / ((k - 1).factorial : ℝ) : ℂ) *
                        ∫ t in Set.Ioc (0 : ℝ) T,
                          Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                            (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                              Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ) := by
                        rw [← integral_const_mul]
                        congr 1
                        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
        have hint_phi : ∀ m ∈ Finset.range k, Integrable (fun ξ : R2 =>
            Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)) volume := by
          intro m _
          refine hFdf_int.norm.mono'
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              ((Continuous.aestronglyMeasurable (by dsimp [phi1]; fun_prop)).mul
                hFdf_int.aestronglyMeasurable))
            (Eventually.of_forall fun ξ => ?_)
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
          have hbound_phi : ‖phi1 m (Real.sqrt T • ξ)‖ ≤ 1 := by
            rw [phi1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hle := Real.pow_div_factorial_le_exp (4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2)
              (by positivity) m
            calc (4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2) ^ m / (m.factorial : ℝ) *
                  Real.exp (-(4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2))
                ≤ Real.exp (4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2) *
                  Real.exp (-(4 * Real.pi ^ 2 * ‖Real.sqrt T • ξ‖ ^ 2)) := by gcongr
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc ‖phi1 m (Real.sqrt T • ξ)‖ * ‖𝓕 (⇑df) ξ‖ ≤ 1 * ‖𝓕 (⇑df) ξ‖ := by gcongr
            _ = ‖𝓕 (⇑df) ξ‖ := one_mul _
        have hint_rem : Integrable (fun ξ : R2 =>
            (1 / ((k - 1).factorial : ℝ) : ℂ) *
              ∫ t in Set.Ioc (0 : ℝ) T,
                Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                  (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)) volume :=
          hjoint_rem.integral_prod_left.const_mul _
        rw [hdf_inv, integral_congr_ae (Eventually.of_forall hpt),
          integral_add (integrable_finsetSum _ hint_phi) hint_rem,
          integral_finsetSum _ hint_phi, integral_const_mul, integral_integral_swap hjoint_rem]
      -- Bound Term 1
      have hterm1 : ‖∑ m ∈ Finset.range k,
          ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
            (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)‖ ≤
          C₁ * T ^ (-(1 / q)) * A_e.toReal := by
        have hdf_eq : 𝓕⁻ (𝓕 (⇑df)) = ⇑df :=
          df.continuous.fourierInv_fourier_eq df.integrable hFdf_int
        have hsum_le : ‖∑ m ∈ Finset.range k,
            ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (phi1 m (Real.sqrt T • ξ) * 𝓕 (⇑df) ξ)‖ ≤
            ∑ m ∈ Finset.range k,
              (eLpNorm (𝓕⁻ (phi1 m)) (ENNReal.ofReal q') volume).toReal *
                T ^ (-(1 / q)) * A_e.toReal := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          have hcont_m : Continuous (phi1 m) := by unfold phi1; fun_prop
          have hbd := scaled_kernel_conv_bound (x := x) hT hq_conj hcont_m (hphi m).1 (hphi m).2.1 hFdf_int
            (hphi m).2.2.2 (by rw [hdf_eq]; exact hA_lt_top)
          rw [hdf_eq] at hbd
          linarith
        refine hsum_le.trans ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hnn : 0 ≤ T ^ (-(1 / q)) * A_e.toReal :=
          mul_nonneg (Real.rpow_nonneg hT.le _) ENNReal.toReal_nonneg
        have hle : ∑ m ∈ Finset.range k, (eLpNorm (𝓕⁻ (phi1 m)) (ENNReal.ofReal q') volume).toReal ≤
            C₁ := by dsimp [C₁]; linarith
        nlinarith
      -- Bound Term 2
      have hterm2 : ‖(1 / ((k - 1).factorial : ℝ) : ℂ) *
          ∫ t in Set.Ioc (0 : ℝ) T,
            ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)‖ ≤
          C₂ * T ^ p_exp * B_e.toReal := by
        have hGβ_int := integrable_rpow_mul_fourier β (by linarith) f
        have hcont_ψ : Continuous (psi1 γ j) := by
          have h2 : Continuous (fun ξ : R2 => (‖ξ‖ ^ 2) ^ γ) :=
            Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
          unfold psi1
          exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_coord_R2 j))).mul
            (Complex.continuous_ofReal.comp ((continuous_const.mul h2).mul (by fun_prop)))
        have hinner_bound : ∀ t ∈ Set.Ioc (0 : ℝ) T,
            ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)‖ ≤
            (Mψ * B_e.toReal) * t ^ (p_exp - 1) := by
          intro t ht
          rw [hinner_eq t ht, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg ht.1.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          have hbd := scaled_kernel_conv_bound (x := x) ht.1 hq_conj hcont_ψ (hpsi j).1 (hpsi j).2.1
            hGβ_int (hpsi j).2.2.2 hB_lt_top
          have hMψ_ge : (eLpNorm (𝓕⁻ (psi1 γ j)) (ENNReal.ofReal q') volume).toReal ≤ Mψ := by
            fin_cases j
            · exact le_max_left _ _
            · exact le_max_right _ _
          have ht_comb : t ^ (k - 1) * t ^ (β / 2 - (k : ℝ) - 1 / 2) * t ^ (-(1 / q)) =
              t ^ (p_exp - 1) := by
            rw [← Real.rpow_natCast t (k - 1), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
            congr 1
            rw [Nat.cast_sub hk1, Nat.cast_one]
            dsimp [p_exp]; ring
          calc t ^ (k - 1) * t ^ (β / 2 - (k : ℝ) - 1 / 2) *
                ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                  (psi1 γ j (Real.sqrt t • ξ) *
                    ((((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (⇑f) ξ))‖
              ≤ t ^ (k - 1) * t ^ (β / 2 - (k : ℝ) - 1 / 2) *
                (t ^ (-(1 / q)) * (eLpNorm (𝓕⁻ (psi1 γ j)) (ENNReal.ofReal q') volume).toReal *
                  B_e.toReal) :=
                mul_le_mul_of_nonneg_left hbd
                  (mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _))
            _ = (t ^ (k - 1) * t ^ (β / 2 - (k : ℝ) - 1 / 2) * t ^ (-(1 / q))) *
                ((eLpNorm (𝓕⁻ (psi1 γ j)) (ENNReal.ofReal q') volume).toReal * B_e.toReal) := by
                ring
            _ = t ^ (p_exp - 1) *
                ((eLpNorm (𝓕⁻ (psi1 γ j)) (ENNReal.ofReal q') volume).toReal * B_e.toReal) := by
                rw [ht_comb]
            _ ≤ t ^ (p_exp - 1) * (Mψ * B_e.toReal) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hMψ_ge ENNReal.toReal_nonneg)
                  (Real.rpow_nonneg ht.1.le _)
            _ = (Mψ * B_e.toReal) * t ^ (p_exp - 1) := mul_comm _ _
        have hint_pow : IntegrableOn (fun t : ℝ => (Mψ * B_e.toReal) * t ^ (p_exp - 1))
            (Set.Ioc (0 : ℝ) T) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p_exp - 1)).const_mul _)
        have hval : ∫ t in Set.Ioc (0 : ℝ) T, (Mψ * B_e.toReal) * t ^ (p_exp - 1) =
            (Mψ * B_e.toReal) * (T ^ p_exp / p_exp) := by
          rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < p_exp - 1))]
          have hp1 : p_exp - 1 + 1 = p_exp := by ring
          rw [hp1, Real.zero_rpow hp_pos.ne', sub_zero]
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
        have hfac_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hint_le : ‖∫ t in Set.Ioc (0 : ℝ) T,
              ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                  Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)‖ ≤
            (Mψ * B_e.toReal) * (T ^ p_exp / p_exp) := by
          calc _ ≤ ∫ t in Set.Ioc (0 : ℝ) T,
                  ‖∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                    (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                      Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ t in Set.Ioc (0 : ℝ) T, (Mψ * B_e.toReal) * t ^ (p_exp - 1) :=
                setIntegral_mono_on hjoint_rem.integral_prod_right.norm hint_pow measurableSet_Ioc
                  hinner_bound
            _ = (Mψ * B_e.toReal) * (T ^ p_exp / p_exp) := hval
        calc 1 / ((k - 1).factorial : ℝ) *
              ‖∫ t in Set.Ioc (0 : ℝ) T,
                ∫ ξ : R2, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
                  (((t ^ (k - 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ k *
                    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * 𝓕 (⇑df) ξ)‖
            ≤ 1 / ((k - 1).factorial : ℝ) * ((Mψ * B_e.toReal) * (T ^ p_exp / p_exp)) := by gcongr
          _ = (Mψ / (((k - 1).factorial : ℝ) * p_exp)) * T ^ p_exp * B_e.toReal := by
                rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
          _ ≤ C₂ * T ^ p_exp * B_e.toReal := by
              have hnn : 0 ≤ T ^ p_exp * B_e.toReal :=
                mul_nonneg (Real.rpow_nonneg hT.le _) ENNReal.toReal_nonneg
              have hle : Mψ / (((k - 1).factorial : ℝ) * p_exp) ≤ C₂ := by dsimp [C₂]; linarith
              nlinarith
      calc ‖df x‖ ≤ _ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ C₁ * T ^ (-(1 / q)) * A_e.toReal + C₂ * T ^ p_exp * B_e.toReal :=
            add_le_add hterm1 hterm2
    have hopt := optimize_two_term_bound (by linarith) hβ hC₁_pos hC₂_pos
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (norm_nonneg _) htwo
    calc ENNReal.ofReal ‖df x‖
        ≤ ENNReal.ofReal ((C₁ + C₂) * A_e.toReal ^ (1 - α) * B_e.toReal ^ α) :=
          ENNReal.ofReal_le_ofReal hopt
      _ = ENNReal.ofReal (C₁ + C₂) *
            ENNReal.ofReal (A_e.toReal ^ (1 - α)) * ENNReal.ofReal (B_e.toReal ^ α) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith)]
      _ = ENNReal.ofReal (C₁ + C₂) * A_e ^ (1 - α) * B_e ^ α := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα_pos.le,
              ENNReal.ofReal_toReal hA_lt_top.ne, ENNReal.ofReal_toReal hB_lt_top.ne]

/-! ### Section 6: Lift to Vector-Valued Schwartz Functions `𝓢(ℝ², ℝᵈ)` -/

private noncomputable def coordCLM {d : ℕ} (r : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) r)

private lemma coord_fracDeriv_eq {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) (r : Fin d) (y : R2) :
    scalarFracDeriv β (SchwartzMap.postcompCLM (coordCLM r) u) y = (fracDeriv β u y) r := by
  let ur : SchwartzMap R2 ℂ := SchwartzMap.postcompCLM (coordCLM r) u
  let prC : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) r
  let toC_CLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := toComplex
        map_add' := fun a b => by ext i; simp [toComplex]
        map_smul' := fun c a => by ext i; simp [toComplex, Complex.real_smul] }
  let uC : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)) := SchwartzMap.postcompCLM toC_CLM u
  have huC_eq : (⇑uC : R2 → EuclideanSpace ℂ (Fin d)) = fun z => toComplex (u z) := by
    ext z i; rfl
  have hF_eq : ∀ ξ : R2, 𝓕 (⇑ur) ξ = prC (𝓕 (fun z => toComplex (u z)) ξ) := by
    intro ξ
    rw [Real.fourier_eq', Real.fourier_eq']
    have hcont_exp : Continuous (fun z : R2 =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
          continuous_const)
    have htu : Integrable (fun z : R2 => toComplex (u z)) volume := by
      rw [← huC_eq]; exact uC.integrable
    have hint_u : Integrable (fun z : R2 =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) • toComplex (u z)) volume := by
      refine htu.norm.mono' (hcont_exp.aestronglyMeasurable.smul htu.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← prC.integral_comp_comm hint_u]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [map_smul]
    rfl
  have hG_int : Integrable (fun ξ : R2 =>
      (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (fun z => toComplex (u z)) ξ) volume := by
    let N : ℕ := Nat.ceil β
    have hβN : β ≤ (N : ℝ) := Nat.le_ceil β
    let FuC : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)) := 𝓕 uC
    have hdom : Integrable (fun ξ : R2 => (1 + ‖ξ‖) ^ N * ‖𝓕 (⇑uC) ξ‖) volume := by
      have hbd := FuC.integrable_pow_mul volume N
      have h0 := FuC.integrable (μ := volume)
      have hpow : ∀ ξ : R2, (1 + ‖ξ‖) ^ N ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
        intro ξ
        by_cases h : ‖ξ‖ ≤ 1
        · calc (1 + ‖ξ‖) ^ N ≤ (1 + 1) ^ N := by gcongr
            _ = 2 ^ N * 1 := by ring
            _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
              nlinarith [pow_nonneg (norm_nonneg ξ) N, pow_pos (by norm_num : (0 : ℝ) < 2) N]
        · push Not at h
          calc (1 + ‖ξ‖) ^ N ≤ (‖ξ‖ + ‖ξ‖) ^ N := by gcongr
            _ = 2 ^ N * ‖ξ‖ ^ N := by rw [← two_mul, mul_pow]
            _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ N) := by
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have hcont_dom : Continuous (fun ξ : R2 => (1 + ‖ξ‖) ^ N * ‖𝓕 (⇑uC) ξ‖) :=
        ((continuous_const.add continuous_norm).pow N).mul
          (continuous_fourier_of_integrable uC.integrable).norm
      refine ((h0.norm.add hbd).const_mul (2 ^ N)).mono' hcont_dom.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖𝓕 (⇑uC) ξ‖ = ‖FuC ξ‖ := by simp [FuC, SchwartzMap.fourier_coe]
      rw [h1]
      calc (1 + ‖ξ‖) ^ N * ‖FuC ξ‖ ≤ (2 ^ N * (1 + ‖ξ‖ ^ N)) * ‖FuC ξ‖ := by
            gcongr; exact hpow ξ
        _ = 2 ^ N * (‖FuC ξ‖ + ‖ξ‖ ^ N * ‖FuC ξ‖) := by ring
    rw [← huC_eq]
    have hcont_w : Continuous (fun ξ : R2 => (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_norm).rpow_const (fun _ => Or.inr hβ))
    refine (hdom.const_mul ((2 * Real.pi) ^ β)).mono'
      (hcont_w.aestronglyMeasurable.smul
        (continuous_fourier_of_integrable uC.integrable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity) (norm_nonneg ξ)]
    have hle : ‖ξ‖ ^ β ≤ (1 + ‖ξ‖) ^ N := by
      calc ‖ξ‖ ^ β ≤ (1 + ‖ξ‖) ^ β :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith) hβ
        _ ≤ (1 + ‖ξ‖) ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hβN
        _ = (1 + ‖ξ‖) ^ N := Real.rpow_natCast _ _
    calc (2 * Real.pi) ^ β * ‖ξ‖ ^ β * ‖𝓕 (⇑uC) ξ‖
        ≤ (2 * Real.pi) ^ β * (1 + ‖ξ‖) ^ N * ‖𝓕 (⇑uC) ξ‖ := by gcongr
      _ = (2 * Real.pi) ^ β * ((1 + ‖ξ‖) ^ N * ‖𝓕 (⇑uC) ξ‖) := by ring
  unfold scalarFracDeriv fracDeriv
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hcont_exp2 : Continuous (fun ξ : R2 =>
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
        continuous_const)
  have hG_exp_int : Integrable (fun ξ : R2 =>
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) •
        ((((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (fun z => toComplex (u z)) ξ)) volume := by
    refine hG_int.norm.mono' (hcont_exp2.aestronglyMeasurable.smul hG_int.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  change _ = prC _
  rw [← prC.integral_comp_comm hG_exp_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [map_smul, map_smul, hF_eq ξ]

theorem solution : type_of% @OMA.S_mo_312724.main := by
  intro d q β hd hq hβ
  obtain ⟨C₀, hC₀_pos, hscalar⟩ := scalar_interpolation_bound hq hβ
  let C : ℝ := 2 * (d : ℝ) * C₀
  have hC_pos : 0 < C := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨C, hC_pos, fun u => ?_⟩
  dsimp only
  let α : ℝ := 2 / (q * (β - 1))
  let Au := eLpNorm (fun x => fderiv ℝ u x) (ENNReal.ofReal q) volume
  let Bu := eLpNorm (fracDeriv β u) (ENNReal.ofReal q) volume
  have hβ1 : 0 < β - 1 := by linarith [div_pos two_pos (by linarith : 0 < q)]
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    have h1 : 2 / q < β - 1 := by linarith
    rwa [div_lt_iff₀ (by linarith : 0 < q), mul_comm] at h1
  have hpoint : ∀ x : R2,
      ENNReal.ofReal ‖fderiv ℝ u x‖ ≤ ENNReal.ofReal C * Au ^ (1 - α) * Bu ^ α := by
    intro x
    let ur : Fin d → SchwartzMap R2 ℂ := fun r => SchwartzMap.postcompCLM (coordCLM r) u
    have hcoord_bound : ∀ (j : Fin 2) (r : Fin d),
        ENNReal.ofReal |(fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) r| ≤
          ENNReal.ofReal C₀ * Au ^ (1 - α) * Bu ^ α := by
      intro j r
      let ej : R2 := EuclideanSpace.single j (1 : ℝ)
      let df : SchwartzMap R2 ℂ := LineDeriv.lineDerivOp ej (ur r)
      have hdf_val : ∀ y : R2, df y = (((fderiv ℝ u y ej) r : ℝ) : ℂ) := by
        intro y
        change fderiv ℝ (fun z => (coordCLM r) (u z)) y ej = _
        have hcomp : fderiv ℝ (fun z => (coordCLM r) (u z)) y = (coordCLM r).comp (fderiv ℝ u y) :=
          (coordCLM r).hasFDerivAt.comp y (u.differentiableAt (x := y)).hasFDerivAt |>.fderiv
        rw [hcomp]
        simp [coordCLM]
      have hnorm_df : ∀ y : R2, ‖df y‖ ≤ ‖fderiv ℝ u y‖ := by
        intro y
        rw [hdf_val y, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(fderiv ℝ u y ej) r| ≤ ‖fderiv ℝ u y ej‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ u y ej) r
        have h2 : ‖fderiv ℝ u y ej‖ ≤ ‖fderiv ℝ u y‖ * ‖ej‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have hej : ‖ej‖ = 1 := by simp [ej]
        rw [hej, mul_one] at h2
        linarith
      have hA_le : eLpNorm (⇑df) (ENNReal.ofReal q) volume ≤ Au :=
        eLpNorm_mono (fun y => hnorm_df y)
      have hB_le : eLpNorm (scalarFracDeriv β (ur r)) (ENNReal.ofReal q) volume ≤ Bu := by
        refine eLpNorm_mono fun y => ?_
        rw [coord_fracDeriv_eq (by linarith) u r y]
        exact PiLp.norm_apply_le (fracDeriv β u y) r
      have hsc := hscalar (ur r) j x
      dsimp only at hsc
      have hval_x : ‖df x‖ = |(fderiv ℝ u x ej) r| := by
        rw [hdf_val x, Complex.norm_real, Real.norm_eq_abs]
      rw [hval_x] at hsc
      calc ENNReal.ofReal |(fderiv ℝ u x ej) r|
          ≤ ENNReal.ofReal C₀ *
              (eLpNorm (⇑df) (ENNReal.ofReal q) volume) ^ (1 - α) *
              (eLpNorm (scalarFracDeriv β (ur r)) (ENNReal.ofReal q) volume) ^ α := hsc
        _ ≤ ENNReal.ofReal C₀ * Au ^ (1 - α) * Bu ^ α := by
            gcongr
    have hop_le : ‖fderiv ℝ u x‖ ≤
        ∑ j : Fin 2, ∑ r : Fin d, |(fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) r| := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
      have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      have hnorm_vec : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ ∑ r : Fin d, |w r| := by
        intro w
        have hsq : ‖w‖ ^ 2 ≤ (∑ r : Fin d, |w r|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h1 : ∀ r : Fin d, |w r| ^ 2 ≤ |w r| * ∑ s : Fin d, |w s| := fun r => by
            rw [sq]
            gcongr
            exact Finset.single_le_sum (fun s _ => abs_nonneg (w s)) (Finset.mem_univ r)
          calc ∑ r : Fin d, ‖w r‖ ^ 2 = ∑ r : Fin d, |w r| ^ 2 := by simp [Real.norm_eq_abs]
            _ ≤ ∑ r : Fin d, |w r| * ∑ s : Fin d, |w s| := Finset.sum_le_sum fun r _ => h1 r
            _ = (∑ r : Fin d, |w r|) ^ 2 := by rw [← Finset.sum_mul, sq]
        nlinarith [norm_nonneg w, Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => abs_nonneg (w r)]
      have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
      calc ‖fderiv ℝ u x v‖
          = ‖v 0 • fderiv ℝ u x (EuclideanSpace.single 0 1) +
              v 1 • fderiv ℝ u x (EuclideanSpace.single 1 1)‖ := by
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul]
        _ ≤ ‖v 0 • fderiv ℝ u x (EuclideanSpace.single 0 1)‖ +
              ‖v 1 • fderiv ℝ u x (EuclideanSpace.single 1 1)‖ := norm_add_le _ _
        _ = |v 0| * ‖fderiv ℝ u x (EuclideanSpace.single 0 1)‖ +
              |v 1| * ‖fderiv ℝ u x (EuclideanSpace.single 1 1)‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ * (∑ r : Fin d, |(fderiv ℝ u x (EuclideanSpace.single 0 1)) r|) +
              ‖v‖ * (∑ r : Fin d, |(fderiv ℝ u x (EuclideanSpace.single 1 1)) r|) := by
            gcongr
            · exact hnorm_vec _
            · exact hnorm_vec _
        _ = (∑ j : Fin 2, ∑ r : Fin d, |(fderiv ℝ u x (EuclideanSpace.single j 1)) r|) * ‖v‖ := by
            rw [Fin.sum_univ_two]; ring
    calc ENNReal.ofReal ‖fderiv ℝ u x‖
        ≤ ENNReal.ofReal (∑ j : Fin 2, ∑ r : Fin d,
            |(fderiv ℝ u x (EuclideanSpace.single j 1)) r|) := ENNReal.ofReal_le_ofReal hop_le
      _ = ∑ j : Fin 2, ∑ r : Fin d,
            ENNReal.ofReal |(fderiv ℝ u x (EuclideanSpace.single j 1)) r| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          refine Finset.sum_congr rfl fun j _ =>
            ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ ∑ _j : Fin 2, ∑ _r : Fin d, (ENNReal.ofReal C₀ * Au ^ (1 - α) * Bu ^ α) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hcoord_bound j r
      _ = (2 : ℝ≥0∞) * (d : ℝ≥0∞) * (ENNReal.ofReal C₀ * Au ^ (1 - α) * Bu ^ α) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal C * Au ^ (1 - α) * Bu ^ α := by
          dsimp [C]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          ring
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
  rw [← ofReal_norm]
  exact hpoint x

end OMA.P_mo_312724

theorem OMA.solution : type_of% @OMA.S_mo_312724.main :=
  OMA.P_mo_312724.solution
