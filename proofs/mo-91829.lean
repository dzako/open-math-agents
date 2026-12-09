import OMAStatements.S_mo_91829

namespace OMA.P_mo_91829

open MeasureTheory Set

theorem key (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Icc a b) ∧
      g a = sInf (f '' Icc a b) ∧ g b = sSup (f '' Icc a b) ∧
      ∀ s t : ℝ,
        ∫ x in Icc a b, {x | s ≤ g x ∧ g x ≤ t}.indicator g x =
          ∫ x in Icc a b, {x | s ≤ f x ∧ f x ≤ t}.indicator f x := by
  set μ : Measure ℝ := volume.restrict (Icc a b) with hμ
  have hcpt : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hne : (f '' Icc a b).Nonempty := (nonempty_Icc.2 hab.le).image f
  have hbdd : BddBelow (f '' Icc a b) := hcpt.bddBelow
  have hbdda : BddAbove (f '' Icc a b) := hcpt.bddAbove
  set m := sInf (f '' Icc a b) with hm
  set M := sSup (f '' Icc a b) with hM
  have hmle : ∀ x ∈ Icc a b, m ≤ f x := fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hleM : ∀ x ∈ Icc a b, f x ≤ M := fun x hx => le_csSup hbdda ⟨x, hx, rfl⟩
  have hmM : m ≤ M := (hmle a ⟨le_rfl, hab.le⟩).trans (hleM a ⟨le_rfl, hab.le⟩)
  have hμI : μ univ = ENNReal.ofReal (b - a) := by simp [hμ, Real.volume_Icc]
  -- distribution function (in `ℝ≥0∞`)
  set F : ℝ → ENNReal := fun y => μ (f ⁻¹' Iic y) with hF
  have hFmono : Monotone F := fun y y' h => measure_mono (preimage_mono (Iic_subset_Iic.2 h))
  have hfae : AEMeasurable f μ := hf.aemeasurable measurableSet_Icc
  have hFle : ∀ y, F y ≤ ENNReal.ofReal (b - a) := fun y => hμI ▸ measure_mono (subset_univ _)
  have hFM : F M = ENNReal.ofReal (b - a) := by
    rw [← hμI]
    simp only [hF, hμ]
    rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc,
      univ_inter]
    congr 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨hleM x h, h⟩⟩
  have hFlt : ∀ y < m, F y = 0 := by
    intro y hy
    simp only [hF, hμ]
    rw [Measure.restrict_apply' measurableSet_Icc]
    convert measure_empty (μ := volume)
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro h hx
    exact absurd (hmle x hx) (not_le.2 (h.trans_lt hy))
  -- right continuity of `F`
  have hFrc : ∀ y (c : ENNReal), (∀ n : ℕ, c ≤ F (y + 1 / ((n : ℝ) + 1))) → c ≤ F y := by
    intro y c hc
    have hanti : Antitone (fun n : ℕ => f ⁻¹' Iic (y + 1 / ((n : ℝ) + 1))) := by
      intro i j hij
      apply preimage_mono
      apply Iic_subset_Iic.2
      gcongr
    have hinter : (⋂ n : ℕ, f ⁻¹' Iic (y + 1 / ((n : ℝ) + 1))) = f ⁻¹' Iic y := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_Iic]
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        have := h n
        linarith
      · intro h n
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (hfae.nullMeasurableSet_preimage measurableSet_Iic)) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter] at ht
    exact ge_of_tendsto' ht hc
  -- the rearrangement
  set S : ℝ → Set ℝ := fun x => {y | m ≤ y ∧ ENNReal.ofReal (min x b - a) ≤ F y} with hS
  set g : ℝ → ℝ := fun x => sInf (S x) with hg
  have hSne : ∀ x, (S x).Nonempty := fun x =>
    ⟨M, hmM, hFM ▸ ENNReal.ofReal_le_ofReal (by linarith [min_le_right x b])⟩
  have hSbdd : ∀ x, BddBelow (S x) := fun x => ⟨m, fun y hy => hy.1⟩
  have hgm : ∀ x, m ≤ g x := fun x => le_csInf (hSne x) fun y hy => hy.1
  have hgle : ∀ x ∈ Icc a b, ∀ y, g x ≤ y ↔ m ≤ y ∧ ENNReal.ofReal (x - a) ≤ F y := by
    intro x hx y
    have hmin : min x b = x := min_eq_left hx.2
    constructor
    · intro h
      refine ⟨(hgm x).trans h, ?_⟩
      apply hFrc
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y', hy', hy'lt⟩ := exists_lt_of_csInf_lt (hSne x)
        (show g x < y + 1 / ((n : ℝ) + 1) by linarith)
      have := hy'.2
      rw [hmin] at this
      exact this.trans (hFmono hy'lt.le)
    · rintro ⟨h1, h2⟩
      apply csInf_le (hSbdd x)
      refine ⟨h1, ?_⟩
      rw [hmin]
      exact h2
  have hgmono : Monotone g := by
    intro x x' h
    apply csInf_le_csInf (hSbdd x) (hSne x')
    rintro y ⟨h1, h2⟩
    refine ⟨h1, le_trans (ENNReal.ofReal_le_ofReal ?_) h2⟩
    have := min_le_min_right b h
    linarith
  have hgmeas : Measurable g := hgmono.measurable
  -- `g` and `f` have the same distribution
  have hdist : μ.map g = μ.map f := by
    have : IsFiniteMeasure μ := by
      rw [hμ]; infer_instance
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply hgmeas measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hfae measurableSet_Iic]
    change μ (g ⁻¹' Iic y) = F y
    by_cases hy : y < m
    · rw [hFlt y hy]
      simp only [hμ]
      rw [Measure.restrict_apply' measurableSet_Icc]
      convert measure_empty (μ := volume)
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd ((hgm x).trans h) (not_le.2 hy)
    · push Not at hy
      have hFfin : F y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFle y)
      have hFr : (F y).toReal ≤ b - a := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFle y)
        rwa [ENNReal.toReal_ofReal (by linarith)] at this
      have hset : g ⁻¹' Iic y ∩ Icc a b = Icc a (a + (F y).toReal) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨h, hx⟩
          have h2 := ((hgle x hx y).1 h).2
          refine ⟨hx.1, ?_⟩
          have := (ENNReal.ofReal_le_iff_le_toReal hFfin).1 h2
          linarith
        · rintro ⟨h1, h2⟩
          have hx : x ∈ Icc a b := ⟨h1, by linarith⟩
          refine ⟨(hgle x hx y).2 ⟨hy, ?_⟩, hx⟩
          rw [ENNReal.ofReal_le_iff_le_toReal hFfin]
          linarith
      simp only [hμ]
      rw [Measure.restrict_apply' measurableSet_Icc, hset, Real.volume_Icc,
        show a + (F y).toReal - a = (F y).toReal by ring, ENNReal.ofReal_toReal hFfin]
  refine ⟨g, hgmono.monotoneOn _, ?_, ?_, ?_⟩
  · -- `g a = m`
    show sInf (S a) = m
    have : S a = Ici m := by
      ext y
      simp only [hS, mem_ofPred_eq, mem_Ici, min_eq_left hab.le, sub_self, ENNReal.ofReal_zero,
        zero_le, and_true]
    rw [this, csInf_Ici]
  · -- `g b = M`
    apply le_antisymm
    · exact (hgle b ⟨hab.le, le_rfl⟩ M).2 ⟨hmM, hFM ▸ le_rfl⟩
    · by_contra hlt
      push Not at hlt
      set y := g b with hy
      have hb := ((hgle b ⟨hab.le, le_rfl⟩ y).1 le_rfl).2
      -- there is a point where `f > y`
      obtain ⟨_, ⟨x0, hx0, rfl⟩, hx0y⟩ := exists_lt_of_lt_csSup hne hlt
      have hcw := hf x0 hx0
      have hev : ∀ᶠ x in nhdsWithin x0 (Icc a b), y < f x :=
        hcw.eventually (lt_mem_nhds hx0y)
      obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      -- an interval of positive length inside `[a,b] ∩ ball x0 δ`
      set l := max a (x0 - δ / 2) with hl
      set r := min b (x0 + δ / 2) with hr
      have hlr : l < r := by
        simp only [hl, hr, max_lt_iff, lt_min_iff]
        refine ⟨⟨hab, by linarith [hx0.2]⟩, ⟨by linarith [hx0.1], by linarith⟩⟩
      have hsub : Icc l r ⊆ Icc a b ∩ (f ⁻¹' Iic y)ᶜ := by
        intro x hx
        have hxI : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
        refine ⟨hxI, ?_⟩
        have hxb : x ∈ Metric.ball x0 δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 := (le_max_right a (x0 - δ / 2)).trans hx.1
          have h2 := hx.2.trans (min_le_right b (x0 + δ / 2))
          constructor <;> linarith
        have := hδs ⟨hxb, hxI⟩
        simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le]
        exact this
      have hpos : 0 < volume (Icc l r) := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith)
      have hsplit : F y + volume (Icc l r) ≤ ENNReal.ofReal (b - a) := by
        rw [← hμI, ← measure_add_measure_compl₀ (hfae.nullMeasurableSet_preimage measurableSet_Iic)]
        refine add_le_add le_rfl ?_
        change volume (Icc l r) ≤ volume.restrict (Icc a b) (f ⁻¹' Iic y)ᶜ
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono (fun x hx => ⟨(hsub hx).2, (hsub hx).1⟩)
      have hFfin : F y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFle y)
      have h3 : F y + volume (Icc l r) ≤ F y + 0 := by
        rw [add_zero]; exact hsplit.trans hb
      have := (ENNReal.add_le_add_iff_left hFfin).1 h3
      exact absurd this (not_le.2 hpos)
  · intro s t
    set h : ℝ → ℝ := (Icc s t).indicator id with hh
    have hhm : Measurable h := measurable_id.indicator measurableSet_Icc
    have e1 : ∀ φ : ℝ → ℝ, (fun x => {x | s ≤ φ x ∧ φ x ≤ t}.indicator φ x) = fun x => h (φ x) := by
      intro φ
      funext x
      simp only [hh, indicator, mem_ofPred_eq, mem_Icc, id]
      split_ifs <;> rfl
    rw [e1 g, e1 f, ← integral_map hgmeas.aemeasurable hhm.aestronglyMeasurable,
      ← integral_map hfae hhm.aestronglyMeasurable, hdist]

end OMA.P_mo_91829

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hf _
  exact OMA.P_mo_91829.key a b hab f hf
