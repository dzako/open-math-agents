import OMAStatements.S_mo_90464

namespace OMA.P_mo_90464

open OMA.S_mo_90464 Set MeasureTheory
open scoped ENNReal

private noncomputable def thresholdGe (x : ℝ) : Bool :=
  if 1 / 2 ≤ x then true else false

private lemma measurable_closer : Measurable closer := by
  unfold closer
  exact Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    (measurable_fst.max measurable_snd) (measurable_fst.min measurable_snd)

private lemma closer_swap (p : ℝ × ℝ) : closer p.swap = closer p := by
  simp [closer, add_comm, max_comm, min_comm]

private lemma validSelector_closer : ValidSelector closer := by
  refine ⟨measurable_closer, ?_, closer_swap⟩
  intro p
  dsimp [closer]
  split_ifs
  · exact max_choice p.1 p.2
  · exact min_choice p.1 p.2

private lemma measurable_thresholdGe : Measurable thresholdGe := by
  unfold thresholdGe
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

private lemma isFiniteMeasure_draw : IsFiniteMeasure draw := by
  refine ⟨?_⟩
  rw [draw, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma opp_subset_win (a' : ℝ × ℝ → ℝ) (ha' : ∀ p, a' p = p.1 ∨ a' p = p.2) :
    (Ico (0 : ℝ) (1 / 2) ×ˢ Ioc (1 / 2 : ℝ) 1) ∪ (Ioc (1 / 2 : ℝ) 1 ×ˢ Ico (0 : ℝ) (1 / 2)) ⊆
      {p | (a' p = p.1 ∧ CorrectGuess thresholdGe p.1 p.2) ∨
        (a' p = p.2 ∧ CorrectGuess thresholdGe p.2 p.1)} := by
  intro p hp
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hlt : p.1 < p.2 := lt_trans hp1.2 hp2.1
    have hb1 : thresholdGe p.1 = false := by
      dsimp [thresholdGe]
      rw [if_neg (not_le.mpr hp1.2)]
    have hb2 : thresholdGe p.2 = true := by
      dsimp [thresholdGe]
      rw [if_pos hp2.1.le]
    rcases ha' p with h | h
    · left
      exact ⟨h, Or.inr ⟨hb1, hlt⟩⟩
    · right
      exact ⟨h, Or.inl ⟨hb2, hlt⟩⟩
  · have hlt : p.2 < p.1 := lt_trans hp2.2 hp1.1
    have hb1 : thresholdGe p.1 = true := by
      dsimp [thresholdGe]
      rw [if_pos hp1.1.le]
    have hb2 : thresholdGe p.2 = false := by
      dsimp [thresholdGe]
      rw [if_neg (not_le.mpr hp2.2)]
    rcases ha' p with h | h
    · left
      exact ⟨h, Or.inl ⟨hb1, hlt⟩⟩
    · right
      exact ⟨h, Or.inr ⟨hb2, hlt⟩⟩

private lemma opp_measure :
    (draw.prod draw)
        ((Ico (0 : ℝ) (1 / 2) ×ˢ Ioc (1 / 2 : ℝ) 1) ∪
          (Ioc (1 / 2 : ℝ) 1 ×ˢ Ico (0 : ℝ) (1 / 2))) =
      ENNReal.ofReal (1 / 2) := by
  have : IsFiniteMeasure draw := isFiniteMeasure_draw
  have hdisj : Disjoint
      (Ico (0 : ℝ) (1 / 2) ×ˢ Ioc (1 / 2 : ℝ) 1)
      (Ioc (1 / 2 : ℝ) 1 ×ˢ Ico (0 : ℝ) (1 / 2)) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    linarith [hp1.1.2, hp2.1.1]
  have hm1 : draw (Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [draw, Measure.restrict_apply measurableSet_Ico]
    have hinter : Ico (0 : ℝ) (1 / 2) ∩ Icc 0 1 = Ico (0 : ℝ) (1 / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Ico, mem_Icc]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1, by linarith [h.2]⟩⟩
    rw [hinter, Real.volume_Ico]
    norm_num
  have hm2 : draw (Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [draw, Measure.restrict_apply measurableSet_Ioc]
    have hinter : Ioc (1 / 2 : ℝ) 1 ∩ Icc 0 1 = Ioc (1 / 2 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.1], h.2⟩⟩
    rw [hinter, Real.volume_Ioc]
    norm_num
  rw [measure_union hdisj (measurableSet_Ioc.prod measurableSet_Ico),
    Measure.prod_prod, Measure.prod_prod, hm1, hm2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma half_le_win (a' : ℝ × ℝ → ℝ) (ha' : ValidSelector a') :
    ENNReal.ofReal (1 / 2) ≤ winningProbability a' thresholdGe := by
  rw [← opp_measure]
  exact measure_mono (opp_subset_win a' ha'.2.1)

private lemma measurableSet_correctGuess (b' : ℝ → Bool) (hb' : Measurable b') :
    MeasurableSet {p : ℝ × ℝ | CorrectGuess b' p.1 p.2} := by
  have htrue : MeasurableSet {p : ℝ × ℝ | b' p.1 = true} :=
    (hb'.comp measurable_fst) (MeasurableSet.singleton true)
  have hfalse : MeasurableSet {p : ℝ × ℝ | b' p.1 = false} :=
    (hb'.comp measurable_fst) (MeasurableSet.singleton false)
  have hlt1 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hlt2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  exact (htrue.inter hlt1).union (hfalse.inter hlt2)

private lemma win_closer_le_half (b' : ℝ → Bool) (hb' : Measurable b') :
    winningProbability closer b' ≤ ENNReal.ofReal (1 / 2) := by
  have : IsFiniteMeasure draw := isFiniteMeasure_draw
  let S1 : Set (ℝ × ℝ) := {p | closer p = p.1 ∧ CorrectGuess b' p.1 p.2}
  let S2 : Set (ℝ × ℝ) := {p | closer p = p.2 ∧ CorrectGuess b' p.2 p.1}
  have hS1_meas : MeasurableSet S1 := by
    have h1 : MeasurableSet {p : ℝ × ℝ | closer p = p.1} := by
      have hsub : {p : ℝ × ℝ | closer p = p.1} = (fun p : ℝ × ℝ => closer p - p.1) ⁻¹' {0} := by
        ext p; simp [sub_eq_zero]
      rw [hsub]
      exact (measurable_closer.sub measurable_fst) (MeasurableSet.singleton 0)
    exact h1.inter (measurableSet_correctGuess b' hb')
  have hS2_eq : S2 = Prod.swap ⁻¹' S1 := by
    ext p
    simp [S1, S2, closer_swap]
  have hS2_meas : (draw.prod draw) S2 = (draw.prod draw) S1 := by
    rw [hS2_eq]
    exact (Measure.measurePreserving_swap (μ := draw) (ν := draw)).measure_preimage
      hS1_meas.nullMeasurableSet
  have hwin_le : winningProbability closer b' ≤ (draw.prod draw) S1 + (draw.prod draw) S2 := by
    exact measure_union_le S1 S2
  have hS1_prod : (draw.prod draw) S1 = ∫⁻ x, draw (Prod.mk x ⁻¹' S1) ∂draw :=
    Measure.prod_apply hS1_meas
  let f : ℝ → ℝ := fun x => min x (1 - x)
  have hf_cont : Continuous f := continuous_id.min (continuous_const.sub continuous_id)
  have hf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx => le_min hx.1 (sub_nonneg.mpr hx.2)
  have hfiber : ∀ x ∈ Icc (0 : ℝ) 1, draw (Prod.mk x ⁻¹' S1) ≤ ENNReal.ofReal (f x) := by
    intro x hx
    rw [draw, Measure.restrict_apply ((hS1_meas.preimage measurable_prodMk_left))]
    cases hbx : b' x
    · have hsub : (Prod.mk x ⁻¹' S1) ∩ Icc 0 1 ⊆
          if x ≤ 1 / 2 then Icc (1 - x) 1 else Icc x 1 := by
        intro y hy
        rcases hy with ⟨⟨hc, hcg⟩, hy0, hy1⟩
        have hlt : x < y := by
          rcases hcg with ⟨h1, _⟩ | ⟨_, hlt⟩
          · simp [hbx] at h1
          · exact hlt
        split_ifs with hx12
        · refine ⟨?_, hy1⟩
          by_contra hnot
          have hsum : x + y ≤ 1 := by linarith
          dsimp [closer] at hc
          rw [if_pos hsum, max_eq_right hlt.le] at hc
          linarith
        · exact ⟨hlt.le, hy1⟩
      refine (measure_mono hsub).trans ?_
      split_ifs with hx12
      · rw [Real.volume_Icc]
        have hf_eq : f x = x := min_eq_left (by linarith)
        rw [hf_eq, show 1 - (1 - x) = x by ring]
      · rw [Real.volume_Icc]
        have hf_eq : f x = 1 - x := min_eq_right (by linarith)
        rw [hf_eq]
    · have hsub : (Prod.mk x ⁻¹' S1) ∩ Icc 0 1 ⊆
          if x ≤ 1 / 2 then Icc 0 x else Icc 0 (1 - x) := by
        intro y hy
        rcases hy with ⟨⟨hc, hcg⟩, hy0, hy1⟩
        have hlt : y < x := by
          rcases hcg with ⟨_, hlt⟩ | ⟨h1, _⟩
          · exact hlt
          · simp [hbx] at h1
        split_ifs with hx12
        · exact ⟨hy0, hlt.le⟩
        · refine ⟨hy0, ?_⟩
          by_contra hnot
          have hsum : ¬ x + y ≤ 1 := by linarith
          dsimp [closer] at hc
          rw [if_neg hsum, min_eq_right hlt.le] at hc
          linarith
      refine (measure_mono hsub).trans ?_
      split_ifs with hx12
      · rw [Real.volume_Icc, sub_zero]
        have hf_eq : f x = x := min_eq_left (by linarith)
        rw [hf_eq]
      · rw [Real.volume_Icc, sub_zero]
        have hf_eq : f x = 1 - x := min_eq_right (by linarith)
        rw [hf_eq]
  have hlint_le : (draw.prod draw) S1 ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂draw := by
    rw [hS1_prod]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hfiber x hx
  have hf_int : Integrable f draw :=
    hf_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hf_ae_nn : 0 ≤ᵐ[draw] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hf_nn x hx
  have hofReal_int : ∫⁻ x, ENNReal.ofReal (f x) ∂draw = ENNReal.ofReal (∫ x, f x ∂draw) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int hf_ae_nn).symm
  have hf_val : ∫ x, f x ∂draw = 1 / 4 := by
    rw [draw, ← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (1 / 2)) (hf_cont.intervalIntegrable (1 / 2) 1)]
    have hp1 : ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ x in (0 : ℝ)..(1 / 2), x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      exact min_eq_left (by linarith [hx.2])
    have hp2 : ∫ x in (1 / 2 : ℝ)..1, f x = ∫ x in (1 / 2 : ℝ)..1, (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      exact min_eq_right (by linarith [hx.1])
    have hi1 : ∫ x in (0 : ℝ)..(1 / 2), x = 1 / 8 := by
      rw [integral_id]
      norm_num
    have hi2 : ∫ x in (1 / 2 : ℝ)..1, (1 - x) = 1 / 8 := by
      have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)) (a := (1 / 2 : ℝ)) (b := 1))
        (continuous_id.intervalIntegrable (1 / 2) 1)
      simp only [id_eq, intervalIntegral.integral_const, integral_id, smul_eq_mul] at hsub
      norm_num at hsub
      exact hsub
    rw [hp1, hp2, hi1, hi2]
    norm_num
  have hS1_le : (draw.prod draw) S1 ≤ ENNReal.ofReal (1 / 4) := by
    calc
      (draw.prod draw) S1 ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂draw := hlint_le
      _ = ENNReal.ofReal (1 / 4) := by rw [hofReal_int, hf_val]
  calc
    winningProbability closer b' ≤ (draw.prod draw) S1 + (draw.prod draw) S2 := hwin_le
    _ = (draw.prod draw) S1 + (draw.prod draw) S1 := by rw [hS2_meas]
    _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hS1_le hS1_le
    _ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

theorem solution_main : type_of% @OMA.S_mo_90464.main := by
  refine ⟨closer, thresholdGe, ?_, Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · refine ⟨validSelector_closer, measurable_thresholdGe, ?_, ?_⟩
    · intro a' ha'
      exact (win_closer_le_half thresholdGe measurable_thresholdGe).trans (half_le_win a' ha')
    · intro b' hb'
      exact (win_closer_le_half b' hb').trans (half_le_win closer validSelector_closer)
  · simp [thresholdGe, threshold]

end OMA.P_mo_90464

theorem OMA.solution : type_of% @OMA.S_mo_90464.main :=
  OMA.P_mo_90464.solution_main
