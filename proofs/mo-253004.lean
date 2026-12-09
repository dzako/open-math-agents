import OMAStatements.S_mo_253004

open MeasureTheory

namespace OMA.S_mo_253004

private noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def R0 : Rep where
  n := 1
  pos k := if k = 1 then Measure.dirac 0 else 0
  neg _ := 0
  pos_lf k := by split_ifs <;> infer_instance
  neg_lf _ := inferInstance

private noncomputable def R1 : Rep where
  n := 1
  pos k := if k = 1 then Measure.dirac 0 + volume else 0
  neg _ := 0
  pos_lf k := by
    split_ifs
    · refine ⟨fun x => ?_⟩
      rcases (inferInstance : IsLocallyFiniteMeasure (Measure.dirac (0 : ℝ))).1 x with ⟨U, hUx, hU⟩
      rcases (inferInstance : IsLocallyFiniteMeasure (volume : Measure ℝ)).1 x with ⟨V, hVx, hV⟩
      refine ⟨U ∩ V, Filter.inter_mem hUx hVx, ?_⟩
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU,
         lt_of_le_of_lt (measure_mono Set.inter_subset_right) hV⟩
    · infer_instance
  neg_lf _ := inferInstance

private lemma not_dirac_deriv_eq_measure (p q : Measure ℝ)
    [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q] :
    ¬ ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (Measure.dirac 0) 0 (iteratedDeriv 1 φ) =
      (-1 : ℝ) ^ 0 * pair p q (iteratedDeriv 0 φ) := by
  intro h
  have hM : ∃ C : ℝ, 1 ≤ C ∧
      ((p (Set.Icc (-1 : ℝ) 1)).toReal + (q (Set.Icc (-1 : ℝ) 1)).toReal) < C := by
    refine ⟨max 1 ((p (Set.Icc (-1 : ℝ) 1)).toReal + (q (Set.Icc (-1 : ℝ) 1)).toReal + 1),
      le_max_left _ _, ?_⟩
    linarith [le_max_right 1 ((p (Set.Icc (-1 : ℝ) 1)).toReal + (q (Set.Icc (-1 : ℝ) 1)).toReal + 1)]
  rcases hM with ⟨C, hC1, hC⟩
  let φ : ℝ → ℝ := fun x => x * bump (C * x)
  have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x) := contDiff_id
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => bump (C * x)) :=
      (bump.contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump).comp (contDiff_const.mul contDiff_id)
    exact h1.mul h2
  have hφ_supp : Function.support φ ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    by_contra hnot
    apply hx
    have hgt : 1 < |C * x| := by
      have : 1 < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le h2 (le_abs_self x)
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith
    have hzero : bump (C * x) = 0 := by
      apply bump.zero_of_le_dist
      simpa [bump, Real.dist_eq] using hgt.le
    simp [φ, hzero]
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp
  have hφ_test : IsTest φ := ⟨hφ_cd, hφ_cs⟩
  have hderiv : deriv φ 0 = 1 := by
    have hev : φ =ᶠ[nhds 0] (fun x : ℝ => x) := by
      have hball : Metric.ball (0 : ℝ) (1 / (2 * C)) ∈ nhds (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      filter_upwards [hball] with x hx
      have hdist : dist (C * x) 0 ≤ bump.rIn := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by linarith)]
        change C * |x| ≤ 1 / 2
        have : C * |x| < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left hx (by linarith)
        have hEq : C * (1 / (2 * C)) = 1 / 2 := by field_simp
        linarith
      have hb : bump (C * x) = 1 := bump.one_of_mem_closedBall hdist
      simp [φ, hb]
    rw [hev.deriv_eq, deriv_id'']
  have hφ_bd : ∀ x, |φ x| ≤ 1 / C := by
    intro x
    by_cases hx : |C * x| ≤ 1
    · have hxle : |x| ≤ 1 / C := by
        rw [abs_mul, abs_of_pos (by linarith)] at hx
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hble : |bump (C * x)| ≤ 1 := by
        rw [abs_of_nonneg bump.nonneg]
        exact bump.le_one
      calc |φ x| = |x| * |bump (C * x)| := abs_mul x _
        _ ≤ (1 / C) * 1 := mul_le_mul hxle hble (abs_nonneg _) (by positivity)
        _ = 1 / C := mul_one _
    · have hgt : 1 < |C * x| := lt_of_not_ge hx
      have hzero : bump (C * x) = 0 := by
        apply bump.zero_of_le_dist
        simpa [bump, Real.dist_eq] using hgt.le
      simp [φ, hzero]
      positivity
  have hact := h φ hφ_test
  have hLHS : (-1 : ℝ) ^ 1 * pair (Measure.dirac 0) 0 (iteratedDeriv 1 φ) = -1 := by
    rw [iteratedDeriv_one, pair, integral_dirac, integral_zero_measure, sub_zero, hderiv]
    ring
  have hp_int : Integrable φ p :=
    hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs
  have hq_int : Integrable φ q :=
    hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs
  have hRHS_bound : |(-1 : ℝ) ^ 0 * pair p q (iteratedDeriv 0 φ)| ≤
      (1 / C) * ((p (Set.Icc (-1 : ℝ) 1)).toReal + (q (Set.Icc (-1 : ℝ) 1)).toReal) := by
    rw [pow_zero, one_mul, iteratedDeriv_zero, pair]
    have hp_bnd : |∫ x, φ x ∂p| ≤ (1 / C) * (p (Set.Icc (-1 : ℝ) 1)).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)
        (fun x hx => by by_contra hne; exact hx (hφ_supp hne))]
      calc |∫ x in Set.Icc (-1 : ℝ) 1, φ x ∂p|
          ≤ ∫ x in Set.Icc (-1 : ℝ) 1, |φ x| ∂p := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (1 / C) ∂p := by
            apply setIntegral_mono_on
            · exact hp_int.abs.integrableOn
            · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
            · exact measurableSet_Icc
            · intro x _; exact hφ_bd x
        _ = (p.real (Set.Icc (-1 : ℝ) 1)) * (1 / C) := by simp [setIntegral_const]
        _ = (1 / C) * (p (Set.Icc (-1 : ℝ) 1)).toReal := by rw [Measure.real_def]; ring
    have hq_bnd : |∫ x, φ x ∂q| ≤ (1 / C) * (q (Set.Icc (-1 : ℝ) 1)).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)
        (fun x hx => by by_contra hne; exact hx (hφ_supp hne))]
      calc |∫ x in Set.Icc (-1 : ℝ) 1, φ x ∂q|
          ≤ ∫ x in Set.Icc (-1 : ℝ) 1, |φ x| ∂q := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (1 / C) ∂q := by
            apply setIntegral_mono_on
            · exact hq_int.abs.integrableOn
            · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
            · exact measurableSet_Icc
            · intro x _; exact hφ_bd x
        _ = (q.real (Set.Icc (-1 : ℝ) 1)) * (1 / C) := by simp [setIntegral_const]
        _ = (1 / C) * (q (Set.Icc (-1 : ℝ) 1)).toReal := by rw [Measure.real_def]; ring
    calc |∫ x, φ x ∂p - ∫ x, φ x ∂q|
        ≤ |∫ x, φ x ∂p| + |∫ x, φ x ∂q| := abs_sub _ _
      _ ≤ _ := add_le_add hp_bnd hq_bnd
      _ = _ := by ring
  rw [hLHS] at hact
  have h1 : (1 : ℝ) ≤ |(-1 : ℝ) ^ 0 * pair p q (iteratedDeriv 0 φ)| := by
    rw [← hact]
    norm_num
  have h2 : (1 / C) * ((p (Set.Icc (-1 : ℝ) 1)).toReal + (q (Set.Icc (-1 : ℝ) 1)).toReal) < 1 := by
    rw [one_div, inv_mul_lt_one₀ (by linarith)]
    exact hC
  exact absurd (lt_of_le_of_lt (le_trans h1 hRHS_bound) h2) (lt_irrefl 1)

private lemma integral_deriv_eq_zero_of_isTest {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∫ x, deriv φ x ∂volume = 0 := by
  rcases hφ.2.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  let M : ℝ := |R| + 1
  have hMpos : 0 < M := by positivity
  have h_outside : ∀ x, M ≤ |x| → x ∉ tsupport φ := by
    intro x hx hmem
    have hle := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hle
    have : |R| + 1 ≤ R := le_trans hx hle
    linarith [le_abs_self R]
  have h_eq_zero : ∀ x, M ≤ |x| → φ x = 0 := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.mp (h_outside x hx)).eq_of_nhds
  have h_deriv_zero : ∀ x ∉ Set.Ioc (-M) M, deriv φ x = 0 := by
    intro x hx
    have hMle : M ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h2.le (le_abs_self x)
    have h_not : x ∉ tsupport φ := h_outside x hMle
    have h_ev : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp h_not
    simpa using h_ev.deriv_eq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_deriv_zero]
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hdiff : ∀ x ∈ Set.uIcc (-M) M, DifferentiableAt ℝ φ x :=
    fun x _ => (hφ.1.differentiable (by simp)).differentiableAt
  have hcont : IntervalIntegrable (deriv φ) volume (-M) M :=
    (hφ.1.continuous_deriv (by simp)).intervalIntegrable (-M) M
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hcont]
  rw [h_eq_zero M (by simp [abs_of_pos hMpos]), h_eq_zero (-M) (by simp [abs_of_pos hMpos])]
  ring

private lemma R0_act (φ : ℝ → ℝ) :
    R0.act φ = (-1 : ℝ) ^ 1 * pair (Measure.dirac 0) 0 (iteratedDeriv 1 φ) := by
  simp [Rep.act, R0, Finset.sum_range_succ, pair]

private lemma sameDist_R0_R1 : SameDist R0 R1 := by
  intro φ hφ
  rw [R0_act]
  have hR1 : R1.act φ = (-1 : ℝ) ^ 1 * pair (Measure.dirac 0 + volume) 0 (iteratedDeriv 1 φ) := by
    simp [Rep.act, R1, Finset.sum_range_succ, pair]
  rw [hR1]
  congr 1
  simp only [pair, integral_zero_measure, sub_zero, iteratedDeriv_one]
  have hcont : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hcs : HasCompactSupport (deriv φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ.2 (fun x hx => by
      by_contra hnot
      exact hx (by simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq))
  have hint1 : Integrable (deriv φ) (Measure.dirac 0) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (deriv φ) volume :=
    hcont.integrable_of_hasCompactSupport hcs
  rw [integral_add_measure hint1 hint2, integral_deriv_eq_zero_of_isTest hφ, add_zero]

private lemma minimalOrder_R0 : MinimalOrder R0 := by
  intro R' hsame
  by_contra hlt
  change ¬ (1 ≤ R'.n) at hlt
  have hzero : R'.n = 0 := by omega
  haveI := R'.pos_lf 0
  haveI := R'.neg_lf 0
  refine not_dirac_deriv_eq_measure (R'.pos 0) (R'.neg 0) (fun φ hφ => ?_)
  have h := hsame φ hφ
  rw [R0_act] at h
  have hR' : R'.act φ = (-1 : ℝ) ^ 0 * pair (R'.pos 0) (R'.neg 0) (iteratedDeriv 0 φ) := by
    simp [Rep.act, hzero]
  rw [← hR', h]

private lemma summandsMinimal_R0 : SummandsMinimal R0 := by
  intro k hk1 hk2 hEx
  have hk : k = 1 := by change k ≤ 1 at hk2; omega
  subst hk
  rcases hEx with ⟨j, p, q, hj, hp, hq, hEq⟩
  have hj0 : j = 0 := by omega
  subst hj0
  apply not_dirac_deriv_eq_measure p q
  intro φ hφ
  simpa [R0] using hEq φ hφ

private lemma minimalOrder_R1 : MinimalOrder R1 := by
  intro R' hsame
  apply minimalOrder_R0 R'
  intro φ hφ
  rw [hsame φ hφ, sameDist_R0_R1 φ hφ]

private lemma summandsMinimal_R1 : SummandsMinimal R1 := by
  intro k hk1 hk2 hEx
  have hk : k = 1 := by change k ≤ 1 at hk2; omega
  subst hk
  rcases hEx with ⟨j, p, q, hj, hp, hq, hEq⟩
  have hj0 : j = 0 := by omega
  subst hj0
  apply not_dirac_deriv_eq_measure p q
  intro φ hφ
  have h1 := hEq φ hφ
  have h2 : pair (Measure.dirac 0 + volume) 0 (iteratedDeriv 1 φ) =
      pair (Measure.dirac 0) 0 (iteratedDeriv 1 φ) := by
    have h := sameDist_R0_R1 φ hφ
    rw [R0_act] at h
    have hR1 : R1.act φ = (-1 : ℝ) ^ 1 * pair (Measure.dirac 0 + volume) 0 (iteratedDeriv 1 φ) := by
      simp [Rep.act, R1, Finset.sum_range_succ, pair]
    rw [hR1] at h
    linarith
  simp only [R1, ↓reduceIte] at h1
  rw [h2] at h1
  exact h1

end OMA.S_mo_253004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro hmain
  have hsame := hmain OMA.S_mo_253004.R0 OMA.S_mo_253004.R1
    OMA.S_mo_253004.minimalOrder_R0 OMA.S_mo_253004.summandsMinimal_R0
    OMA.S_mo_253004.minimalOrder_R1 OMA.S_mo_253004.summandsMinimal_R1
    OMA.S_mo_253004.sameDist_R0_R1 1 (by simp [OMA.S_mo_253004.R0])
  let η : ℝ → ℝ := fun x => OMA.S_mo_253004.bump x
  have hη_test : OMA.S_mo_253004.IsTest η :=
    ⟨(OMA.S_mo_253004.bump.contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OMA.S_mo_253004.bump),
     OMA.S_mo_253004.bump.hasCompactSupport⟩
  have hEq := hsame η hη_test
  simp only [OMA.S_mo_253004.R0, OMA.S_mo_253004.R1, ↓reduceIte,
    OMA.S_mo_253004.pair, MeasureTheory.integral_zero_measure, sub_zero] at hEq
  have hint1 : MeasureTheory.Integrable η (MeasureTheory.Measure.dirac 0) :=
    hη_test.1.continuous.integrable_of_hasCompactSupport hη_test.2
  have hint2 : MeasureTheory.Integrable η MeasureTheory.volume :=
    hη_test.1.continuous.integrable_of_hasCompactSupport hη_test.2
  rw [MeasureTheory.integral_add_measure hint1 hint2] at hEq
  have hvol_zero : ∫ x, η x ∂MeasureTheory.volume = 0 := by linarith
  have hpos : 0 < ∫ x, η x ∂MeasureTheory.volume := by
    have hnonneg : 0 ≤ η := fun x => OMA.S_mo_253004.bump.nonneg
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint2]
    have hsub : Metric.ball (0 : ℝ) (1 / 2) ⊆ Function.support η := by
      intro x hx
      have h1 : η x = 1 :=
        OMA.S_mo_253004.bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [h1]
    have hball_pos : (0 : ENNReal) < MeasureTheory.volume (Metric.ball (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_ball]
      simp
    exact lt_of_lt_of_le hball_pos (MeasureTheory.measure_mono hsub)
  linarith
