import OMAStatements.S_mo_356872

open MeasureTheory FourierTransform OMA.S_mo_356872
open scoped ContDiff

namespace OMA.P_mo_356872

/-! ### Step 1: Coordinate basis vectors and phase map -/

private noncomputable def eVec (j : Fin 2) : R2 :=
  EuclideanSpace.single j (1 : ℝ)

private lemma eVec_zero_ne_zero : eVec 0 ≠ 0 := by
  intro h
  have h0 : (eVec 0) 0 = (0 : R2) 0 := congrArg (fun v => v 0) h
  simp [eVec] at h0

private lemma inner_eVec_zero (ξ : R2) : inner ℝ (eVec 0) ξ = ξ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, eVec]

private lemma inner_smul_eVec_zero (t : ℝ) (ξ : R2) :
    inner ℝ (t • eVec 0) ξ = t * ξ 0 := by
  rw [inner_smul_left, RCLike.conj_to_real, inner_eVec_zero]

private noncomputable def phaseCLM (t : ℝ) : R2 →L[ℝ] ℂ :=
  ((↑(2 * Real.pi * t) * Complex.I) : ℂ) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))

private lemma phaseCLM_apply (t : ℝ) (ξ : R2) :
    phaseCLM t ξ = ↑(2 * Real.pi * t * ξ 0) * Complex.I := by
  change (↑(2 * Real.pi * t) * Complex.I) * (ξ 0 : ℂ) = ↑(2 * Real.pi * t * ξ 0) * Complex.I
  push_cast
  ring

private noncomputable def expPhase (t : ℝ) : R2 → ℂ :=
  Complex.exp ∘ ⇑(phaseCLM t)

private lemma expPhase_eq (t : ℝ) (ξ : R2) :
    expPhase t ξ = Complex.exp (↑(2 * Real.pi * t * ξ 0) * Complex.I) := by
  simp only [expPhase, Function.comp_apply, phaseCLM_apply]

private lemma hasFDerivAt_expPhase (t : ℝ) (ξ : R2) :
    HasFDerivAt (expPhase t) (expPhase t ξ • phaseCLM t) ξ :=
  (Complex.hasDerivAt_exp (phaseCLM t ξ)).comp_hasFDerivAt ξ (phaseCLM t).hasFDerivAt

private lemma contDiff_expPhase (t : ℝ) : ContDiff ℝ ∞ (expPhase t) :=
  Complex.contDiff_exp.comp (phaseCLM t).contDiff

/-! ### Step 2: Smoothness, compact support, and Leibniz rules for `iterPartialDeriv` -/

private lemma contDiff_partialDeriv {f : R2 → ℂ} (j : Fin 2) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialDeriv j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_iter_partialDeriv {f : R2 → ℂ} (j : Fin 2) (hf : ContDiff ℝ ∞ f) :
    ∀ n : ℕ, ContDiff ℝ ∞ ((partialDeriv j)^[n] f)
  | 0 => hf
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact contDiff_partialDeriv j (contDiff_iter_partialDeriv j hf n)

private lemma contDiff_iterPartialDeriv {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    ContDiff ℝ ∞ (iterPartialDeriv a b f) :=
  contDiff_iter_partialDeriv 0 (contDiff_iter_partialDeriv 1 hf b) a

private lemma hasCompactSupport_partialDeriv {f : R2 → ℂ} (j : Fin 2)
    (hf : HasCompactSupport f) : HasCompactSupport (partialDeriv j f) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.fderiv ℝ) ?_
  intro ξ hξ
  refine subset_tsupport _ ?_
  intro h0
  exact hξ (by simp [partialDeriv, h0])

private lemma hasCompactSupport_iter_partialDeriv {f : R2 → ℂ} (j : Fin 2)
    (hf : HasCompactSupport f) : ∀ n : ℕ, HasCompactSupport ((partialDeriv j)^[n] f)
  | 0 => hf
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact hasCompactSupport_partialDeriv j (hasCompactSupport_iter_partialDeriv j hf n)

private lemma hasCompactSupport_iterPartialDeriv {f : R2 → ℂ} (hf : HasCompactSupport f)
    (a b : ℕ) : HasCompactSupport (iterPartialDeriv a b f) :=
  hasCompactSupport_iter_partialDeriv 0 (hasCompactSupport_iter_partialDeriv 1 hf b) a

private lemma partialDeriv_mul_expPhase_one (t : ℝ) {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f) :
    partialDeriv 1 (fun ξ => expPhase t ξ * f ξ) =
      fun ξ => expPhase t ξ * partialDeriv 1 f ξ := by
  ext ξ
  have h1 := hasFDerivAt_expPhase t ξ
  have h2 := (hf.differentiable (by simp) ξ).hasFDerivAt
  have hmul := h1.fun_mul h2
  have hfderiv : fderiv ℝ (fun y => expPhase t y * f y) ξ =
      expPhase t ξ • fderiv ℝ f ξ + f ξ • (expPhase t ξ • phaseCLM t) :=
    hmul.fderiv
  have hphase1 : phaseCLM t (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    rw [phaseCLM_apply]
    simp
  simp [partialDeriv, hfderiv, hphase1, smul_eq_mul]

private lemma iter_partialDeriv_one_mul_expPhase (t : ℝ) :
    ∀ (b : ℕ) {f : R2 → ℂ}, ContDiff ℝ ∞ f →
      (partialDeriv 1)^[b] (fun ξ => expPhase t ξ * f ξ) =
        fun ξ => expPhase t ξ * (partialDeriv 1)^[b] f ξ
  | 0, _, _ => rfl
  | b + 1, f, hf => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iter_partialDeriv_one_mul_expPhase t b hf]
      exact partialDeriv_mul_expPhase_one t (contDiff_iter_partialDeriv 1 hf b)

private lemma partialDeriv_zero_mul_expPhase (t : ℝ) {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f) :
    partialDeriv 0 (fun ξ => expPhase t ξ * f ξ) =
      fun ξ => expPhase t ξ *
        ((↑(2 * Real.pi * t) * Complex.I) * f ξ + partialDeriv 0 f ξ) := by
  ext ξ
  have h1 := hasFDerivAt_expPhase t ξ
  have h2 := (hf.differentiable (by simp) ξ).hasFDerivAt
  have hmul := h1.fun_mul h2
  have hfderiv : fderiv ℝ (fun y => expPhase t y * f y) ξ =
      expPhase t ξ • fderiv ℝ f ξ + f ξ • (expPhase t ξ • phaseCLM t) :=
    hmul.fderiv
  have hphase0 : phaseCLM t (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      ↑(2 * Real.pi * t) * Complex.I := by
    rw [phaseCLM_apply]
    simp
  simp only [partialDeriv, hfderiv, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, hphase0, smul_eq_mul]
  ring

private lemma partialDeriv_zero_sum {ι : Type*} (s : Finset ι) (F : ι → R2 → ℂ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (ξ : R2) :
    partialDeriv 0 (fun y => ∑ i ∈ s, F i y) ξ =
      ∑ i ∈ s, partialDeriv 0 (F i) ξ := by
  have hsum : HasFDerivAt (fun y => ∑ i ∈ s, F i y)
      (∑ i ∈ s, fderiv ℝ (F i) ξ) ξ :=
    HasFDerivAt.fun_sum fun i hi => ((hF i hi).differentiable (by simp) ξ).hasFDerivAt
  simp [partialDeriv, hsum.fderiv]

private lemma partialDeriv_zero_const_mul (c : ℂ) {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f) (ξ : R2) :
    partialDeriv 0 (fun y => c * f y) ξ = c * partialDeriv 0 f ξ := by
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f ξ + f ξ • (0 : R2 →L[ℝ] ℂ)) ξ :=
    (hasFDerivAt_const c ξ).fun_mul ((hf.differentiable (by simp) ξ).hasFDerivAt)
  simp [partialDeriv, h.fderiv, smul_eq_mul]

private lemma iter_partialDeriv_zero_mul_expPhase (t : ℝ) :
    ∀ (a : ℕ) {f : R2 → ℂ}, ContDiff ℝ ∞ f →
      (partialDeriv 0)^[a] (fun ξ => expPhase t ξ * f ξ) =
        fun ξ => expPhase t ξ *
          ∑ k ∈ Finset.range (a + 1),
            (a.choose k : ℂ) * (↑(2 * Real.pi * t) * Complex.I) ^ k *
              (partialDeriv 0)^[a - k] f ξ
  | 0, f, _ => by
      ext ξ
      simp
  | a + 1, f, hf => by
      set c : ℂ := ↑(2 * Real.pi * t) * Complex.I
      have hsum_smooth : ContDiff ℝ ∞ (fun ξ : R2 =>
          ∑ k ∈ Finset.range (a + 1),
            (a.choose k : ℂ) * c ^ k * (partialDeriv 0)^[a - k] f ξ) :=
        ContDiff.sum fun k _ =>
          contDiff_const.mul (contDiff_iter_partialDeriv 0 hf (a - k))
      rw [Function.iterate_succ_apply', iter_partialDeriv_zero_mul_expPhase t a hf,
        partialDeriv_zero_mul_expPhase t hsum_smooth]
      ext ξ
      congr 1
      rw [partialDeriv_zero_sum _ _ (fun k _ =>
        contDiff_const.mul (contDiff_iter_partialDeriv 0 hf (a - k))) ξ]
      have hterm : ∀ k ∈ Finset.range (a + 1),
          partialDeriv 0 (fun y => (a.choose k : ℂ) * c ^ k * (partialDeriv 0)^[a - k] f y) ξ =
            (a.choose k : ℂ) * c ^ k * (partialDeriv 0)^[a + 1 - k] f ξ := by
        intro k hk
        rw [partialDeriv_zero_const_mul _ (contDiff_iter_partialDeriv 0 hf (a - k)) ξ]
        have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : a + 1 - k = (a - k) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      rw [Finset.sum_range_succ' _ (a + 1), Nat.choose_zero_right, Nat.cast_one, pow_zero,
        one_mul, one_mul, Nat.sub_zero]
      rw [Finset.sum_range_succ' (fun k => (a.choose k : ℂ) * c ^ k *
        (partialDeriv 0)^[a + 1 - k] f ξ) a, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        one_mul, one_mul, Nat.sub_zero]
      rw [Finset.sum_range_succ (fun k => c * ((a.choose k : ℂ) * c ^ k *
        (partialDeriv 0)^[a - k] f ξ)) a]
      rw [Finset.sum_range_succ (fun k => ((a + 1).choose (k + 1) : ℂ) * c ^ (k + 1) *
        (partialDeriv 0)^[a + 1 - (k + 1)] f ξ) a]
      have hmid :
          ∑ k ∈ Finset.range a, c * ((a.choose k : ℂ) * c ^ k * (partialDeriv 0)^[a - k] f ξ) +
          ∑ k ∈ Finset.range a, (a.choose (k + 1) : ℂ) * c ^ (k + 1) *
            (partialDeriv 0)^[a + 1 - (k + 1)] f ξ =
          ∑ k ∈ Finset.range a, ((a + 1).choose (k + 1) : ℂ) * c ^ (k + 1) *
            (partialDeriv 0)^[a + 1 - (k + 1)] f ξ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : a + 1 - (k + 1) = a - k := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      have hlast1 : a - a = 0 := Nat.sub_self a
      have hlast2 : a + 1 - (a + 1) = 0 := Nat.sub_self (a + 1)
      have htop : c * ((a.choose a : ℂ) * c ^ a * (partialDeriv 0)^[a - a] f ξ) =
          ((a + 1).choose (a + 1) : ℂ) * c ^ (a + 1) * (partialDeriv 0)^[a + 1 - (a + 1)] f ξ := by
        rw [Nat.choose_self, Nat.choose_self, Nat.cast_one, hlast1, hlast2, pow_succ]
        simp only [Function.iterate_zero_apply]
        ring
      linear_combination hmid + htop

private lemma exp_neg_mul_iterPartialDeriv (t : ℝ) {f : R2 → ℂ} (hf : ContDiff ℝ ∞ f)
    (a b : ℕ) (ξ : R2) :
    Complex.exp (↑(-2 * Real.pi * t * ξ 0) * Complex.I) *
        iterPartialDeriv a b (fun y => expPhase t y * f y) ξ =
      ∑ k ∈ Finset.range (a + 1),
        (t : ℂ) ^ k *
          ((a.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
            iterPartialDeriv (a - k) b f ξ) := by
  unfold iterPartialDeriv
  rw [iter_partialDeriv_one_mul_expPhase t b hf,
    iter_partialDeriv_zero_mul_expPhase t a (contDiff_iter_partialDeriv 1 hf b)]
  rw [← mul_assoc, expPhase_eq, ← Complex.exp_add]
  have hzero : (↑(-2 * Real.pi * t * ξ 0) : ℂ) * Complex.I +
      ↑(2 * Real.pi * t * ξ 0) * Complex.I = 0 := by
    push_cast; ring
  rw [hzero, Complex.exp_zero, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : (↑(2 * Real.pi * t) * Complex.I) ^ k =
      (t : ℂ) ^ k * (↑(2 * Real.pi) * Complex.I) ^ k := by
    have h1 : (↑(2 * Real.pi * t) : ℂ) * Complex.I =
        (t : ℂ) * (↑(2 * Real.pi) * Complex.I) := by
      push_cast; ring
    rw [h1, mul_pow]
  rw [hpow]
  ring

/-! ### Step 3: Even compactly supported bump family and Fourier vanishing at `t • e₀` -/

private noncomputable def stdBump : ContDiffBump (0 : R2) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def evenBump (ε : ℝ) (ξ : R2) : ℝ :=
  stdBump (ε⁻¹ • ξ) + stdBump (-(ε⁻¹ • ξ))

private lemma evenBump_even (ε : ℝ) (ξ : R2) : evenBump ε (-ξ) = evenBump ε ξ := by
  simp only [evenBump, smul_neg, neg_neg, add_comm]

private lemma evenBump_nonneg (ε : ℝ) (ξ : R2) : 0 ≤ evenBump ε ξ :=
  add_nonneg (stdBump.nonneg' _) (stdBump.nonneg' _)

private lemma evenBump_zero (ε : ℝ) : evenBump ε 0 = 2 := by
  have h0 : (0 : R2) ∈ Metric.closedBall (0 : R2) (1 / 2) := by
    simp [Metric.mem_closedBall]
  have h1 : stdBump (0 : R2) = 1 := stdBump.one_of_mem_closedBall h0
  simp only [evenBump, smul_zero, neg_zero, h1]
  norm_num

private lemma evenBump_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {ξ : R2} (hξ : ε ≤ ‖ξ‖) :
    evenBump ε ξ = 0 := by
  have h1 : 1 ≤ ‖ε⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← inv_mul_cancel₀ hε.ne']
    exact mul_le_mul_of_nonneg_left hξ (inv_nonneg.mpr hε.le)
  have hnot1 : ε⁻¹ • ξ ∉ Metric.ball (0 : R2) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    exact h1
  have hnot2 : -(ε⁻¹ • ξ) ∉ Metric.ball (0 : R2) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_neg, not_lt]
    exact h1
  have hz1 : stdBump (ε⁻¹ • ξ) = 0 := by
    by_contra hne
    have hmem : ε⁻¹ • ξ ∈ Function.support stdBump := hne
    rw [stdBump.support_eq] at hmem
    exact hnot1 hmem
  have hz2 : stdBump (-(ε⁻¹ • ξ)) = 0 := by
    by_contra hne
    have hmem : -(ε⁻¹ • ξ) ∈ Function.support stdBump := hne
    rw [stdBump.support_eq] at hmem
    exact hnot2 hmem
  simp [evenBump, hz1, hz2]

private lemma contDiff_evenBump (ε : ℝ) : ContDiff ℝ ∞ (evenBump ε) := by
  have hlin : ContDiff ℝ ∞ (fun ξ : R2 => ε⁻¹ • ξ) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ R2).contDiff
  exact (stdBump.contDiff.comp hlin).add (stdBump.contDiff.comp hlin.neg)

private lemma hasCompactSupport_evenBump {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (evenBump ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ε) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  exact hξ (evenBump_eq_zero_of_norm_ge hε (le_of_not_ge hgt))

private lemma integral_evenBump_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ ξ : R2, evenBump ε ξ := by
  have hcont : Continuous (evenBump ε) := (contDiff_evenBump ε).continuous
  have hint : Integrable (evenBump ε) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_evenBump hε)
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hcont hint
    (evenBump_nonneg ε) (by rw [evenBump_zero]; norm_num)

private noncomputable def testSchwartz (ε : ℝ) (hε : 0 < ε) (t : ℝ) : SchwartzMap R2 ℂ :=
  have hcs : HasCompactSupport (fun ξ : R2 => expPhase t ξ * (evenBump ε ξ : ℂ)) :=
    ((hasCompactSupport_evenBump hε).comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ ∞ (fun ξ : R2 => expPhase t ξ * (evenBump ε ξ : ℂ)) :=
    (contDiff_expPhase t).mul (Complex.ofRealCLM.contDiff.comp (contDiff_evenBump ε))
  hcs.toSchwartzMap hcd

private lemma testSchwartz_apply (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ξ : R2) :
    testSchwartz ε hε t ξ = expPhase t ξ * (evenBump ε ξ : ℂ) := by
  unfold testSchwartz
  exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma dirDeriv_fourier_testSchwartz_zero (X : R2 → R2)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    dirDeriv X (𝓕 (testSchwartz ε hε t : R2 → ℂ)) (t • eVec 0) = 0 := by
  set g := testSchwartz ε hε t
  set F : SchwartzMap R2 ℂ := 𝓕 g
  have hF_coe : (F : R2 → ℂ) = 𝓕 (g : R2 → ℂ) := SchwartzMap.fourier_coe g
  -- Show `F (t • eVec 0 + y) = 𝓕 (evenBump ε) y`
  have hshift : ∀ y : R2, F (t • eVec 0 + y) =
      ∫ ξ : R2, Complex.exp (↑(-2 * Real.pi * inner ℝ y ξ) * Complex.I) * (evenBump ε ξ : ℂ) := by
    intro y
    rw [show F (t • eVec 0 + y) = 𝓕 (g : R2 → ℂ) (t • eVec 0 + y) from
      congrFun hF_coe (t • eVec 0 + y)]
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, testSchwartz_apply, expPhase_eq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [real_inner_comm (t • eVec 0 + y) ξ, inner_add_left, inner_smul_eVec_zero]
    push_cast
    ring
  -- Show `F (t • eVec 0 - y) = F (t • eVec 0 + y)` by evenness of `evenBump ε`
  have heven : ∀ y : R2, F (t • eVec 0 + (-y)) = F (t • eVec 0 + y) := by
    intro y
    rw [hshift (-y), hshift y]
    rw [← MeasureTheory.integral_neg_eq_self
      (fun ξ : R2 => Complex.exp (↑(-2 * Real.pi * inner ℝ y ξ) * Complex.I) *
        (evenBump ε ξ : ℂ)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [inner_neg_left, inner_neg_right, evenBump_even]
  -- Differentiate `s ↦ F (t • eVec 0 + s • v)` at `s = 0`
  set v : R2 := X (t • eVec 0)
  set φ : ℝ → ℂ := fun s => F (t • eVec 0 + s • v)
  have hF_diff : HasFDerivAt (F : R2 → ℂ) (fderiv ℝ (F : R2 → ℂ) (t • eVec 0))
      (t • eVec 0 + (0 : ℝ) • v) := by
    simpa using F.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => t • eVec 0 + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (t • eVec 0)
  have hφ : HasDerivAt φ (fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v) 0 :=
    hF_diff.comp_hasDerivAt 0 hline
  have hφ0 : HasDerivAt φ (fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v) (-(0 : ℝ)) := by
    simpa using hφ
  have hφ_neg : HasDerivAt (φ ∘ Neg.neg) (-(fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v)) 0 := by
    simpa using hφ0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hφ_even : (φ ∘ Neg.neg) = φ := by
    funext s
    simp only [Function.comp_apply, φ, neg_smul]
    exact heven (s • v)
  rw [hφ_even] at hφ_neg
  have huniq : -(fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v) = fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v :=
    hφ_neg.unique hφ
  have hzero : fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v = 0 := by
    have h2 : (2 : ℂ) * fderiv ℝ (F : R2 → ℂ) (t • eVec 0) v = 0 := by
      linear_combination -huniq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simpa [dirDeriv, hF_coe, v] using hzero

/-! ### Step 4: Leading-order extraction and contradiction -/

private lemma multiIndicesLe_top_iff (m : ℕ) {α : ℕ × ℕ} (hα : α ∈ multiIndicesLe m)
    {k : ℕ} (hk : k ∈ Finset.range (α.1 + 1)) :
    k = m ↔ α = (m, 0) ∧ k = m := by
  have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.mp hα).2
  have hk_le : k ≤ α.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  constructor
  · intro hkm
    refine ⟨?_, hkm⟩
    ext <;> dsimp <;> omega
  · exact And.right

private lemma mem_multiIndicesLe_top (m : ℕ) : (m, 0) ∈ multiIndicesLe m := by
  simp [multiIndicesLe]

private lemma principalSymbol_eVec_zero (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ : R2) :
    principalSymbol m a ξ (eVec 0) = a (m, 0) ξ := by
  unfold principalSymbol
  have hmem : (m, 0) ∈ multiIndicesEq m := by simp [multiIndicesEq]
  rw [Finset.sum_eq_single (m, 0)]
  · simp [eVec]
  · intro α hα hne
    have hsum : α.1 + α.2 = m := (Finset.mem_filter.mp hα).2
    have hα2 : α.2 ≠ 0 := by
      intro h0
      apply hne
      ext <;> dsimp <;> omega
    simp [eVec, zero_pow hα2]
  · intro hnot
    exact absurd hmem hnot

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  rintro ⟨X, _hX_smooth, _hX_ne, hS, m, a, ha_smooth, hellip, hEq⟩
  -- It suffices to prove `a (m, 0) 0 = 0`, contradicting `hellip 0 (eVec 0)`
  have ha_zero : a (m, 0) 0 = 0 := by
    have hcont : ContinuousAt (a (m, 0)) 0 :=
      (ha_smooth (m, 0) (mem_multiIndicesLe_top m)).continuous.continuousAt
    -- For every `δ > 0`, show `‖a (m, 0) 0‖ ≤ δ`
    have hnorm_le : ∀ δ : ℝ, 0 < δ → ‖a (m, 0) 0‖ ≤ δ := by
      intro δ hδ
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨ε, hε, hε_ball⟩ := hcont δ hδ
      set hC : R2 → ℂ := fun ξ => (evenBump ε ξ : ℂ)
      have hhC_smooth : ContDiff ℝ ∞ hC :=
        Complex.ofRealCLM.contDiff.comp (contDiff_evenBump ε)
      have hhC_cs : HasCompactSupport hC :=
        (hasCompactSupport_evenBump hε).comp_left Complex.ofReal_zero
      -- Define the t-independent integral coefficients `I α k`
      let I : (ℕ × ℕ) → ℕ → ℂ := fun α k =>
        ∫ ξ : R2, a α ξ *
          ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
            iterPartialDeriv (α.1 - k) α.2 hC ξ)
      have hterm_int : ∀ α ∈ multiIndicesLe m, ∀ k : ℕ,
          Integrable (fun ξ : R2 => a α ξ *
            ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
              iterPartialDeriv (α.1 - k) α.2 hC ξ)) volume := by
        intro α hα k
        have hcont_t : Continuous (fun ξ : R2 => a α ξ *
            ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
              iterPartialDeriv (α.1 - k) α.2 hC ξ)) :=
          (ha_smooth α hα).continuous.mul
            (continuous_const.mul (contDiff_iterPartialDeriv hhC_smooth (α.1 - k) α.2).continuous)
        have hcs_t : HasCompactSupport (fun ξ : R2 => a α ξ *
            ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
              iterPartialDeriv (α.1 - k) α.2 hC ξ)) :=
          ((hasCompactSupport_iterPartialDeriv hhC_cs (α.1 - k) α.2).mul_left).mul_left
        exact hcont_t.integrable_of_hasCompactSupport hcs_t
      -- For every `t : ℝ`, the polynomial `∑_{α, k} t^k * I α k` vanishes!
      have hpoly_zero : ∀ t : ℝ,
          ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1), (t : ℂ) ^ k * I α k = 0 := by
        intro t
        set g := testSchwartz ε hε t
        set Fg : SchwartzMap R2 ℂ := 𝓕 g
        obtain ⟨DFg, hDFg⟩ := hS Fg
        have hDFg_eq : (DFg : R2 → ℂ) = dirDeriv X (𝓕 (g : R2 → ℂ)) := by
          ext x
          rw [hDFg x, SchwartzMap.fourier_coe]
        set invDFg : SchwartzMap R2 ℂ := 𝓕⁻ DFg
        have hinv_eq : (invDFg : R2 → ℂ) = diffOp m a g := by
          ext ξ
          change (𝓕⁻ DFg : SchwartzMap R2 ℂ) ξ = diffOp m a g ξ
          rw [SchwartzMap.fourierInv_coe, hDFg_eq, hEq g ξ]
        have hfourier_eq : 𝓕 (diffOp m a g) (t • eVec 0) = 0 := by
          have h1 : 𝓕 (invDFg : R2 → ℂ) (t • eVec 0) = DFg (t • eVec 0) := by
            rw [← SchwartzMap.fourier_coe]
            change (𝓕 (𝓕⁻ DFg) : SchwartzMap R2 ℂ) (t • eVec 0) = DFg (t • eVec 0)
            rw [FourierInvPair.fourier_fourierInv_eq]
          rw [← hinv_eq, h1, hDFg_eq]
          exact dirDeriv_fourier_testSchwartz_zero X ε hε t
        -- Expand `𝓕 (diffOp m a g) (t • eVec 0)` using our Leibniz formula
        rw [Real.fourier_eq'] at hfourier_eq
        have hintegrand : ∀ ξ : R2,
            Complex.exp (↑(-2 * Real.pi * inner ℝ ξ (t • eVec 0)) * Complex.I) •
              diffOp m a g ξ =
            ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
              (t : ℂ) ^ k * (a α ξ *
                ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
                  iterPartialDeriv (α.1 - k) α.2 hC ξ)) := by
          intro ξ
          rw [smul_eq_mul, real_inner_comm (t • eVec 0) ξ, inner_smul_eVec_zero, diffOp,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hg_fun : (g : R2 → ℂ) = fun y => expPhase t y * hC y := by
            ext y; exact testSchwartz_apply ε hε t y
          rw [hg_fun]
          calc Complex.exp (↑(-2 * Real.pi * (t * ξ 0)) * Complex.I) *
                (a α ξ * iterPartialDeriv α.1 α.2 (fun y => expPhase t y * hC y) ξ)
              = a α ξ * (Complex.exp (↑(-2 * Real.pi * t * ξ 0) * Complex.I) *
                  iterPartialDeriv α.1 α.2 (fun y => expPhase t y * hC y) ξ) := by
                have harg : -2 * Real.pi * (t * ξ 0) = -2 * Real.pi * t * ξ 0 := by ring
                rw [harg]; ring
            _ = a α ξ * ∑ k ∈ Finset.range (α.1 + 1),
                  (t : ℂ) ^ k * ((α.1.choose k : ℂ) * (↑(2 * Real.pi) * Complex.I) ^ k *
                    iterPartialDeriv (α.1 - k) α.2 hC ξ) := by
                rw [exp_neg_mul_iterPartialDeriv t hhC_smooth α.1 α.2 ξ]
            _ = ∑ k ∈ Finset.range (α.1 + 1),
                  (t : ℂ) ^ k * (a α ξ * ((α.1.choose k : ℂ) *
                    (↑(2 * Real.pi) * Complex.I) ^ k *
                    iterPartialDeriv (α.1 - k) α.2 hC ξ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hintegrand)] at hfourier_eq
        rw [integral_finsetSum _ (fun α hα =>
          integrable_finsetSum _ (fun k _ => (hterm_int α hα k).const_mul _))] at hfourier_eq
        have hswap : ∀ α ∈ multiIndicesLe m,
            ∫ ξ : R2, ∑ k ∈ Finset.range (α.1 + 1),
              (t : ℂ) ^ k * (a α ξ * ((α.1.choose k : ℂ) *
                (↑(2 * Real.pi) * Complex.I) ^ k *
                iterPartialDeriv (α.1 - k) α.2 hC ξ)) =
            ∑ k ∈ Finset.range (α.1 + 1), (t : ℂ) ^ k * I α k := by
          intro α hα
          rw [integral_finsetSum _ (fun k _ => (hterm_int α hα k).const_mul _)]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        rw [Finset.sum_congr rfl hswap] at hfourier_eq
        exact hfourier_eq
      -- Extract the top-degree term `I (m, 0) m = 0` by dividing by `t^m` as `t → ∞`
      have hIm_zero : I (m, 0) m = 0 := by
        let M : ℝ := ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1), ‖I α k‖
        have hbound : ∀ t : ℝ, 1 ≤ t → ‖I (m, 0) m‖ ≤ M / t := by
          intro t ht1
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          have htm_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m htC_ne
          -- Split off the single `((m, 0), m)` term from `hpoly_zero t`
          have hsplit : (t : ℂ) ^ m * I (m, 0) m +
              ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k) = 0 := by
            have hadd : (t : ℂ) ^ m * I (m, 0) m +
                ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                  (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k) =
                ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1), (t : ℂ) ^ k * I α k := by
              have hinner : ∀ α ∈ multiIndicesLe m,
                  ∑ k ∈ Finset.range (α.1 + 1), (t : ℂ) ^ k * I α k =
                    (if α = (m, 0) then (t : ℂ) ^ m * I (m, 0) m else 0) +
                    ∑ k ∈ Finset.range (α.1 + 1),
                      (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k) := by
                intro α _
                by_cases hαm : α = (m, 0)
                · subst hαm
                  simp only [↓reduceIte, true_and]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self m))]
                  congr 1
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self m))]
                  simp only [↓reduceIte, zero_add]
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hne : k ≠ m := (Finset.mem_erase.mp hk).1
                  simp [hne]
                · simp [hαm]
              rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_ite_eq']
              simp [mem_multiIndicesLe_top m]
            rw [hadd]
            exact hpoly_zero t
          have hIm_eq : I (m, 0) m =
              -(((t : ℂ) ^ m)⁻¹ * ∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k)) := by
            have hneg : (t : ℂ) ^ m * I (m, 0) m =
                -(∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                  (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k)) :=
              eq_neg_of_add_eq_zero_left hsplit
            calc I (m, 0) m = ((t : ℂ) ^ m)⁻¹ * ((t : ℂ) ^ m * I (m, 0) m) := by
                  rw [inv_mul_cancel_left₀ htm_ne]
              _ = -(((t : ℂ) ^ m)⁻¹ * _) := by rw [hneg, mul_neg]
          rw [hIm_eq, norm_neg, norm_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]
          have hsum_le :
              ‖∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k)‖ ≤
              t ^ m / t * M := by
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun α hα => ?_
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            by_cases htop : α = (m, 0) ∧ k = m
            · simp only [htop, and_self, ↓reduceIte, norm_zero]
              exact mul_nonneg (div_nonneg (pow_nonneg ht_pos.le _) ht_pos.le) (norm_nonneg _)
            · simp only [htop, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg ht_pos.le]
              have hk_lt : k < m := by
                have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.mp hα).2
                have hk_le : k ≤ α.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hkne : k ≠ m := fun hkm => htop ((multiIndicesLe_top_iff m hα hk).mp hkm)
                omega
              have hpow_le : t ^ k ≤ t ^ m / t := by
                rw [le_div_iff₀ ht_pos, ← pow_succ]
                exact pow_le_pow_right₀ ht1 (Nat.succ_le_of_lt hk_lt)
              exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
          calc (t ^ m)⁻¹ * ‖∑ α ∈ multiIndicesLe m, ∑ k ∈ Finset.range (α.1 + 1),
                  (if α = (m, 0) ∧ k = m then (0 : ℂ) else (t : ℂ) ^ k * I α k)‖
              ≤ (t ^ m)⁻¹ * (t ^ m / t * M) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (pow_nonneg ht_pos.le _))
            _ = M / t := by
                have htm_pos : (0 : ℝ) < t ^ m := pow_pos ht_pos m
                field_simp [htm_pos.ne', ht_pos.ne']
        by_contra hne
        have hpos : 0 < ‖I (m, 0) m‖ := norm_pos_iff.mpr hne
        set T : ℝ := max 1 ((|M| + 1) / ‖I (m, 0) m‖)
        have hT1 : 1 ≤ T := le_max_left _ _
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
        have hle := hbound T hT1
        have hT_ge : (|M| + 1) / ‖I (m, 0) m‖ ≤ T := le_max_right _ _
        have hmul : |M| + 1 ≤ T * ‖I (m, 0) m‖ := (div_le_iff₀ hpos).mp hT_ge
        have hmul2 : T * ‖I (m, 0) m‖ ≤ M := by
          have := (le_div_iff₀ hT_pos).mp hle
          linarith
        have hM_le : M ≤ |M| := le_abs_self M
        linarith
      -- Since `I (m, 0) m = (2πi)^m * ∫ a (m, 0) ξ * hC ξ = 0`, the integral vanishes
      have hfactor_ne : (↑(2 * Real.pi) * Complex.I) ^ m ≠ 0 := by
        refine pow_ne_zero m (mul_ne_zero ?_ Complex.I_ne_zero)
        exact Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
      have hint_zero : ∫ ξ : R2, a (m, 0) ξ * hC ξ = 0 := by
        have hIm_simp : I (m, 0) m =
            (↑(2 * Real.pi) * Complex.I) ^ m * ∫ ξ : R2, a (m, 0) ξ * hC ξ := by
          simp only [I, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iterPartialDeriv,
            Function.iterate_zero_apply]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
        rw [hIm_simp] at hIm_zero
        exact (mul_eq_zero.mp hIm_zero).resolve_left hfactor_ne
      -- Compare `a (m, 0) 0` against `a (m, 0) ξ` weighted by `evenBump ε ξ`
      have hcont_a : Continuous (a (m, 0)) := (ha_smooth (m, 0) (mem_multiIndicesLe_top m)).continuous
      have hint_h : Integrable (evenBump ε) volume :=
        (contDiff_evenBump ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_evenBump hε)
      have hint_hC : Integrable hC volume := Complex.ofRealCLM.integrable_comp hint_h
      have hint_ah : Integrable (fun ξ : R2 => a (m, 0) ξ * hC ξ) volume :=
        (hcont_a.mul (Complex.continuous_ofReal.comp (contDiff_evenBump ε).continuous)).integrable_of_hasCompactSupport
          hhC_cs.mul_left
      have hdiff_int : ∫ ξ : R2, (a (m, 0) 0 - a (m, 0) ξ) * hC ξ =
          a (m, 0) 0 * ∫ ξ : R2, hC ξ := by
        have hsub : (fun ξ : R2 => (a (m, 0) 0 - a (m, 0) ξ) * hC ξ) =
            fun ξ : R2 => a (m, 0) 0 * hC ξ - a (m, 0) ξ * hC ξ := by
          ext ξ; ring
        rw [hsub, integral_sub (hint_hC.const_mul _) hint_ah, integral_const_mul, hint_zero,
          sub_zero]
      have hint_hC_eq : ∫ ξ : R2, hC ξ = ((∫ ξ : R2, evenBump ε ξ : ℝ) : ℂ) :=
        integral_ofReal
      have hIpos : 0 < ∫ ξ : R2, evenBump ε ξ := integral_evenBump_pos hε
      have hnorm_lhs : ‖∫ ξ : R2, (a (m, 0) 0 - a (m, 0) ξ) * hC ξ‖ =
          ‖a (m, 0) 0‖ * ∫ ξ : R2, evenBump ε ξ := by
        rw [hdiff_int, hint_hC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hIpos.le]
      have hpt : ∀ ξ : R2, ‖(a (m, 0) 0 - a (m, 0) ξ) * hC ξ‖ ≤ δ * evenBump ε ξ := by
        intro ξ
        by_cases hlt : ‖ξ‖ < ε
        · have hdist : ‖a (m, 0) 0 - a (m, 0) ξ‖ ≤ δ := by
            have := hε_ball (by simpa [dist_zero_right] using hlt)
            rw [dist_eq_norm, norm_sub_rev] at this
            exact this.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (evenBump_nonneg ε ξ)]
          exact mul_le_mul_of_nonneg_right hdist (evenBump_nonneg ε ξ)
        · have hz : evenBump ε ξ = 0 := evenBump_eq_zero_of_norm_ge hε (le_of_not_gt hlt)
          simp [hC, hz]
      have hint_diff : Integrable (fun ξ : R2 => (a (m, 0) 0 - a (m, 0) ξ) * hC ξ) volume :=
        ((hint_hC.const_mul (a (m, 0) 0)).sub hint_ah).congr
          (Filter.Eventually.of_forall fun ξ => by dsimp only [Pi.sub_apply]; ring)
      have hnorm_rhs : ‖∫ ξ : R2, (a (m, 0) 0 - a (m, 0) ξ) * hC ξ‖ ≤
          δ * ∫ ξ : R2, evenBump ε ξ := by
        calc ‖∫ ξ : R2, (a (m, 0) 0 - a (m, 0) ξ) * hC ξ‖
            ≤ ∫ ξ : R2, ‖(a (m, 0) 0 - a (m, 0) ξ) * hC ξ‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ξ : R2, δ * evenBump ε ξ :=
              integral_mono hint_diff.norm (hint_h.const_mul δ) hpt
          _ = δ * ∫ ξ : R2, evenBump ε ξ := integral_const_mul _ _
      rw [hnorm_lhs] at hnorm_rhs
      exact le_of_mul_le_mul_right hnorm_rhs hIpos
    have hnorm_zero : ‖a (m, 0) 0‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      have hle := hnorm_le (‖a (m, 0) 0‖ / 2) (half_pos hpos)
      linarith
    exact norm_eq_zero.mp hnorm_zero
  have hsym := hellip 0 (eVec 0) eVec_zero_ne_zero
  rw [principalSymbol_eVec_zero] at hsym
  exact hsym ha_zero

end OMA.P_mo_356872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) :=
  OMA.P_mo_356872.main_disproof
