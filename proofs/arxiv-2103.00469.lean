import OMAStatements.S_arxiv_2103_00469

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ hκ0 hκ1 hint hmin
  have hformula : ∀ p : M,
      OMA.S_arxiv_2103_00469.frechet (OMA.S_arxiv_2103_00469.mixAt μ m κ) p =
        κ * dist p m ^ 2 + (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p := by
    intro p
    let f : M → ℝ := fun x ↦ dist x p ^ 2
    have hcont : Continuous f := (continuous_id.dist continuous_const).pow 2
    have hdir0 : MeasureTheory.Integrable f (MeasureTheory.Measure.dirac m) :=
      MeasureTheory.integrable_dirac (by simp)
    have hdir : MeasureTheory.Integrable f
        (ENNReal.ofReal κ • MeasureTheory.Measure.dirac m) :=
      hdir0.smul_measure ENNReal.ofReal_ne_top
    have hmu : MeasureTheory.Integrable f (ENNReal.ofReal (1 - κ) • μ) :=
      (hint p).smul_measure ENNReal.ofReal_ne_top
    unfold OMA.S_arxiv_2103_00469.frechet OMA.S_arxiv_2103_00469.mixAt
    rw [MeasureTheory.integral_add_measure hdir hmu]
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure]
    rw [MeasureTheory.integral_dirac' f m hcont.stronglyMeasurable]
    rw [ENNReal.toReal_ofReal (le_of_lt hκ0), ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt hκ1))]
    dsimp [f]
    rw [dist_comm m p]
  refine ⟨hformula, ?_, ?_⟩
  · intro p hp
    rw [hformula m, hformula p, dist_self, zero_pow two_ne_zero, mul_zero, zero_add]
    have h1 : 0 < κ * dist p m ^ 2 :=
      mul_pos hκ0 (sq_pos_of_pos (dist_pos.mpr hp))
    have h2 : (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ m <
        (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p :=
      mul_lt_mul_of_pos_left (hmin p hp) (sub_pos.mpr hκ1)
    linarith
  · rw [hformula m, dist_self, zero_pow two_ne_zero, mul_zero, zero_add]
