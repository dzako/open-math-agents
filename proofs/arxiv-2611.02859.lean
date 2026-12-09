import OMAStatements.S_arxiv_2611_02859
import Mathlib

open Real Set Filter Topology

namespace P2611

theorem hasDeriv (g S : ℝ → ℝ) (hg : ContinuousOn g (Ici 0)) (hS : ContinuousOn S (Ici 0))
    (hS0 : ∀ t, 0 ≤ t → 0 ≤ S t) (hSi : ∀ t, 0 ≤ t → S t = ∫ r in (0:ℝ)..t, g (S r))
    (t : ℝ) (ht : 0 < t) : HasDerivAt S (g (S t)) t := by
  have hgS : ContinuousOn (fun r => g (S r)) (Ici 0) :=
    hg.comp hS (fun r hr => hS0 r hr)
  have hcont : ContinuousAt (fun r => g (S r)) t := hgS.continuousAt (Ici_mem_nhds ht)
  have hint : IntervalIntegrable (fun r => g (S r)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    apply hgS.mono
    intro x hx
    rw [uIcc_of_le ht.le] at hx
    exact hx.1
  have hmeas : StronglyMeasurableAtFilter (fun r => g (S r)) (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hgS.mono Ioi_subset_Ici_self) t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact hSi u (le_of_lt hu)

end P2611

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hbound hS hS0 hSi
  obtain ⟨C, v1, hC, hv1, hv1e, hb⟩ : ∃ C v1 : ℝ, 0 ≤ C ∧ 0 < v1 ∧ v1 < 1 ∧
      ∀ v, 0 < v → v ≤ v1 → g v ≤ C * v * Real.log (1 / v) := by
    rcases hbound with ⟨M, hM⟩ | ⟨C, v0, hv0, hC⟩
    · refine ⟨max M 0, Real.exp (-1), le_max_right _ _, Real.exp_pos _,
        (by have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this),
        fun v hv hvle => ?_⟩
      have hlog : 1 ≤ Real.log (1 / v) := by
        rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hv]
        have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      calc g v ≤ M * v := hM v hv.le
        _ ≤ max M 0 * v := mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le
        _ ≤ max M 0 * v * Real.log (1 / v) :=
            le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) hv.le) hlog
    · refine ⟨max C 0, min v0 (1 / 2), le_max_right _ _, lt_min hv0 (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun v hv hvle => ?_⟩
      have hv2 : v ≤ 1 / 2 := le_trans hvle (min_le_right _ _)
      have hlog : 0 ≤ Real.log (1 / v) :=
        Real.log_nonneg (by rw [le_div_iff₀ hv]; linarith)
      calc g v ≤ C * v * Real.log (1 / v) := hC v hv (le_trans hvle (min_le_left _ _))
        _ ≤ max C 0 * v * Real.log (1 / v) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le) hlog
  by_contra hne
  push Not at hne
  obtain ⟨t1, ht1, hS1⟩ := hne
  have hS1p : 0 < S t1 := lt_of_le_of_ne (hS0 t1 ht1) (Ne.symm hS1)
  have hS00 : S 0 = 0 := by rw [hSi 0 le_rfl]; simp
  set Z := Icc 0 t1 ∩ S ⁻¹' {0} with hZ
  have hZc : IsClosed Z :=
    (hS.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := ⟨0, ⟨le_rfl, ht1⟩, hS00⟩
  have hZb : BddAbove Z := ⟨t1, fun t ht => ht.1.2⟩
  set t0 := sSup Z with ht0def
  have ht0Z : t0 ∈ Z := hZc.csSup_mem hZne hZb
  have ht00 : 0 ≤ t0 := ht0Z.1.1
  have hSt0 : S t0 = 0 := ht0Z.2
  have ht0lt : t0 < t1 := by
    rcases lt_or_eq_of_le ht0Z.1.2 with h | h
    · exact h
    · exfalso; rw [h] at hSt0; exact hS1 hSt0
  have hpos : ∀ t, t0 < t → t ≤ t1 → 0 < S t := by
    intro t h1 h2
    rcases lt_or_eq_of_le (hS0 t (by linarith)) with h | h
    · exact h
    · exfalso
      have hm : t ∈ Z := ⟨⟨by linarith, h2⟩, h.symm⟩
      have := le_csSup hZb hm
      linarith
  have hct : ContinuousWithinAt S (Ici 0) t0 := hS t0 ht00
  obtain ⟨δ, hδ, hδS⟩ := Metric.continuousWithinAt_iff.1 hct v1 hv1
  set t2 := min t1 (t0 + δ / 2) with ht2def
  have ht02 : t0 < t2 := lt_min ht0lt (by linarith)
  have ht21 : t2 ≤ t1 := min_le_left _ _
  have hsmall : ∀ t, t0 < t → t ≤ t2 → 0 < S t ∧ S t < v1 := by
    intro t h1 h2
    refine ⟨hpos t h1 (le_trans h2 ht21), ?_⟩
    have hd : dist t t0 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right t1 (t0 + δ / 2)]
    have := hδS (show t ∈ Ici 0 by simp only [mem_Ici]; linarith) hd
    rw [Real.dist_eq, hSt0, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  -- the function H
  have hderiv : ∀ t, t0 < t → t ≤ t2 →
      HasDerivAt (fun t => Real.log (-Real.log (S t)) + C * t)
        ((-(g (S t) / S t)) / (-Real.log (S t)) + C * 1) t := by
    intro t h1 h2
    obtain ⟨hp, hl⟩ := hsmall t h1 h2
    have hSd := P2611.hasDeriv g S hg hS hS0 hSi t (by linarith)
    have hlogneg : Real.log (S t) < 0 := Real.log_neg hp (by linarith)
    have h1' := (hSd.log hp.ne').neg
    have h2' := h1'.log (by show -Real.log (S t) ≠ 0; exact ne_of_gt (by linarith))
    exact h2'.add ((hasDerivAt_id t).const_mul C)
  have hderiv_nonneg : ∀ t, t0 < t → t ≤ t2 →
      0 ≤ (-(g (S t) / S t)) / (-Real.log (S t)) + C * 1 := by
    intro t h1 h2
    obtain ⟨hp, hl⟩ := hsmall t h1 h2
    have hlogneg : Real.log (S t) < 0 := Real.log_neg hp (by linarith)
    have hgb := hb (S t) hp hl.le
    rw [one_div, Real.log_inv] at hgb
    have hL : 0 < -Real.log (S t) := by linarith
    rw [div_add' _ _ _ hL.ne', le_div_iff₀ hL, zero_mul]
    have : g (S t) / S t ≤ C * -Real.log (S t) := by
      rw [div_le_iff₀ hp]; linarith
    nlinarith
  have hmono : ∀ a, t0 < a → a ≤ t2 →
      Real.log (-Real.log (S a)) + C * a ≤ Real.log (-Real.log (S t2)) + C * t2 := by
    intro a ha1 ha2
    have hmon : MonotoneOn (fun t => Real.log (-Real.log (S t)) + C * t) (Icc a t2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a t2)
      · intro x hx
        exact (hderiv x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1]) hx.2.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x (by linarith [hx.1]) hx.2.le).deriv]
        exact hderiv_nonneg x (by linarith [hx.1]) hx.2.le
    exact hmon ⟨le_rfl, ha2⟩ ⟨ha2, le_rfl⟩ ha2
  set B := Real.log (-Real.log (S t2)) + C * t2 with hB
  have hε : 0 < Real.exp (-Real.exp (B + 1)) := Real.exp_pos _
  obtain ⟨δ', hδ', hδS'⟩ := Metric.continuousWithinAt_iff.1 hct _ hε
  set a := t0 + min δ' (t2 - t0) / 2 with hadef
  have hm : 0 < min δ' (t2 - t0) := lt_min hδ' (by linarith)
  have ha1 : t0 < a := by linarith
  have ha2 : a ≤ t2 := by linarith [min_le_right δ' (t2 - t0)]
  obtain ⟨hap, hal⟩ := hsmall a ha1 ha2
  have hda : dist a t0 < δ' := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left δ' (t2 - t0)]
  have hSa := hδS' (show a ∈ Ici 0 by simp only [mem_Ici]; linarith) hda
  rw [Real.dist_eq, hSt0, sub_zero, abs_of_pos hap] at hSa
  have hlog1 : Real.log (S a) < -Real.exp (B + 1) := by
    have := Real.log_lt_log hap hSa
    rwa [Real.log_exp] at this
  have hlog2 : B + 1 < Real.log (-Real.log (S a)) := by
    have := Real.log_lt_log (Real.exp_pos (B + 1)) (by linarith : Real.exp (B + 1) < -Real.log (S a))
    rwa [Real.log_exp] at this
  have := hmono a ha1 ha2
  have hCa : 0 ≤ C * a := mul_nonneg hC (by linarith)
  linarith
