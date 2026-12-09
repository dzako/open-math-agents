import OMAStatements.S_mo_140594

open MeasureTheory Set Metric Bornology OMA.S_mo_140594
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have := μ.pos_finite; have := ν.pos_finite
  have := μ.neg_finite; have := ν.neg_finite
  let σ : RadonDifference n :=
    { pos := μ.pos + ν.pos, neg := μ.neg + ν.neg
      pos_finite := ⟨fun K hK => ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
      neg_finite := ⟨fun K hK => ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩ }
  have hadd : ∀ (B : Set (Space n)) (hB : IsBounded B),
      σ.localize hB = μ.localize hB + ν.localize hB := by
    intro B hB
    ext s hs
    have := finiteRestriction μ.pos hB; have := finiteRestriction ν.pos hB
    have := finiteRestriction μ.neg hB; have := finiteRestriction ν.neg hB
    simp only [RadonDifference.localize, σ, VectorMeasure.coe_add, VectorMeasure.coe_sub,
      Pi.add_apply, Pi.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
      Measure.restrict_add, Measure.add_apply, measureReal_def]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hres : ∀ (A B : Set (Space n)) (hA : IsBounded A) (hB : IsBounded B),
      MeasurableSet A → A ⊆ B → (σ.localize hB).restrict A = σ.localize hA := by
    intro A B hA hB hAm hAB
    ext s hs
    have := σ.pos_finite; have := σ.neg_finite
    have := finiteRestriction σ.pos hB; have := finiteRestriction σ.neg hB
    have := finiteRestriction σ.pos hA; have := finiteRestriction σ.neg hA
    rw [VectorMeasure.restrict_apply _ hAm hs]
    simp only [RadonDifference.localize, VectorMeasure.coe_sub, Pi.sub_apply,
      Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable (hs.inter hAm),
      measureReal_def, Measure.restrict_apply hs, Measure.restrict_apply (hs.inter hAm),
      inter_assoc, inter_eq_left.2 hAB]
  have hle : morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν := by
    unfold morreyNorm
    refine iSup₂_le fun x r => ?_
    rw [hadd]
    calc morreyWeight n p r * (μ.localize _ + ν.localize _).variation (ball x r)
        ≤ morreyWeight n p r * ((μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
            + (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) := by
          gcongr
          exact Measure.le_iff'.1 VectorMeasure.variation_add_le _
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) =>
              morreyWeight n p r * (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
            (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) =>
              morreyWeight n p r * (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
  exact ⟨σ, hadd, hres, hle, hle.trans_lt (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)⟩
