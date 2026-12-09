import OMAStatements.S_arxiv_2609_31617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hIo hIc hH hH' hlam hσ hτ hστ hφ hode hφσ hφ'σ hφτ hpos s hs
  have hsub : Set.Icc σ τ ⊆ I := hIc.out hσ hτ
  have hφ2 : ContDiffOn ℝ (1 + 1) φ I := by
    have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [← this]; exact hφ
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hIo).1 hφ2).2.2
  have hdφ : ∀ t ∈ I, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφ.differentiableOn (by norm_num)) t ht).differentiableAt (hIo.mem_nhds ht) |>.hasDerivAt
  have hdφ' : ∀ t ∈ I, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t ht =>
    ((hφ1.differentiableOn one_ne_zero) t ht).differentiableAt (hIo.mem_nhds ht) |>.hasDerivAt
  have hdH : ∀ t ∈ I, HasDerivAt H (deriv H t) t := fun t ht =>
    ((hH.differentiableOn one_ne_zero) t ht).differentiableAt (hIo.mem_nhds ht) |>.hasDerivAt
  have hHc : ContinuousOn H I := hH.continuousOn
  have hφ'c : ContinuousOn (deriv φ) I := hφ1.continuousOn
  have hφc : ContinuousOn φ I := hφ.continuousOn
  set G : ℝ → ℝ := fun t => ∫ x in σ..t, H x with hGdef
  have hG : ∀ t ∈ I, HasDerivAt G (H t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hHc.mono (hIc.uIcc_subset hσ ht)).intervalIntegrable)
      (hHc.stronglyMeasurableAtFilter hIo t ht) (hHc.continuousAt (hIo.mem_nhds ht))
  set W : ℝ → ℝ := fun t =>
    deriv φ t * deriv φ t - H t * φ t * deriv φ t + lam * (φ t * φ t) with hWdef
  set D : ℝ → ℝ := fun t => Real.exp (-G t) * W t with hDdef
  have hD : ∀ t ∈ I, HasDerivAt D (-(Real.exp (-G t) * deriv H t * φ t * deriv φ t)) t := by
    intro t ht
    have hW := (((hdφ' t ht).mul (hdφ' t ht)).sub (((hdH t ht).mul (hdφ t ht)).mul
      (hdφ' t ht))).add (((hdφ t ht).mul (hdφ t ht)).const_mul lam)
    have := ((hG t ht).neg.exp).mul hW
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    linear_combination (Real.exp (-G t) * (2 * deriv φ t - H t * φ t)) * hode t ht
  have hWgoal : ∀ t ∈ I, deriv φ t ^ 2 - φ t * deriv (deriv φ) t = W t := by
    intro t ht
    simp only [hWdef]
    linear_combination (-(φ t)) * hode t ht
  have hZ : ∀ c ∈ Set.Ioo σ τ, deriv φ c = 0 → 0 < D c := by
    intro c hc h0
    have : W c = lam * (φ c * φ c) := by simp only [hWdef, h0]; ring
    simp only [hDdef]
    rw [this]
    exact mul_pos (Real.exp_pos _) (mul_pos hlam (mul_pos (hpos c hc) (hpos c hc)))
  have hsI : s ∈ I := hsub ⟨hs.1.le, hs.2.le⟩
  rw [hWgoal s hsI]
  by_contra hneg
  push Not at hneg
  have hDs : D s ≤ 0 := by
    simp only [hDdef]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
  rcases lt_trichotomy (deriv φ s) 0 with hn | hz | hp
  · -- going backwards to the last zero of φ' before s
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hs.1
      (hφc.mono fun x hx => hsub ⟨hx.1, hx.2.trans hs.2.le⟩)
      (fun x hx => hdφ x (hsub ⟨hx.1.le, hx.2.le.trans hs.2.le⟩))
    have hξpos : 0 < deriv φ ξ := by
      rw [hξe, hφσ]
      exact div_pos (by linarith [hpos s hs]) (by linarith [hs.1])
    set Z := Set.Icc ξ s ∩ deriv φ ⁻¹' Set.Ici 0 with hZdef
    have hZsub : Set.Icc ξ s ⊆ I := fun x hx => hsub ⟨hξ.1.le.trans hx.1, hx.2.trans hs.2.le⟩
    have hZc : IsClosed Z :=
      (hφ'c.mono hZsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hZne : ξ ∈ Z := ⟨⟨le_rfl, hξ.2.le⟩, hξpos.le⟩
    have hZbdd : BddAbove Z := ⟨s, fun t ht => ht.1.2⟩
    set c := sSup Z with hcdef
    have hc : c ∈ Z := hZc.csSup_mem ⟨ξ, hZne⟩ hZbdd
    have hξc : ξ ≤ c := le_csSup hZbdd hZne
    have hcs : c < s := by
      refine lt_of_le_of_ne hc.1.2 fun h => ?_
      have := hc.2
      rw [h] at this
      simp only [Set.mem_preimage, Set.mem_Ici] at this
      linarith
    have hafter : ∀ t ∈ Set.Ioc c s, deriv φ t < 0 := by
      intro t ht
      by_contra h
      push Not at h
      have : t ≤ c := le_csSup hZbdd ⟨⟨hξc.trans ht.1.le, ht.2⟩, h⟩
      linarith [ht.1]
    have hc0 : deriv φ c = 0 := by
      by_contra hne
      have hlt : 0 < deriv φ c := lt_of_le_of_ne hc.2 (Ne.symm hne)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo' hcs.le
        (hφ'c.mono fun x hx => hZsub ⟨hξc.trans hx.1, hx.2⟩) ⟨hn, hlt⟩
      have := hafter t ⟨ht.1, ht.2.le⟩
      linarith
    have hcI : c ∈ Set.Ioo σ τ := ⟨hξ.1.trans_le hξc, hcs.trans hs.2⟩
    have hmono : MonotoneOn D (Set.Icc c s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c s) ?_ ?_ ?_
      · intro x hx
        exact (hD x (hZsub ⟨hξc.trans hx.1, hx.2⟩)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hD x (hZsub ⟨hξc.trans hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Ioo σ τ := ⟨hcI.1.trans hx.1, hx.2.trans hs.2⟩
        rw [(hD x (hsub ⟨hxI.1.le, hxI.2.le⟩)).deriv]
        have h1 := mul_pos (mul_pos (mul_pos (Real.exp_pos (-G x)) (hH' x (hsub ⟨hxI.1.le, hxI.2.le⟩)))
          (hpos x hxI)) (neg_pos.2 (hafter x ⟨hx.1, hx.2.le⟩))
        linarith
    have := hmono ⟨le_rfl, hcs.le⟩ ⟨hcs.le, le_rfl⟩ hcs.le
    linarith [hZ c hcI hc0]
  · have : W s = lam * (φ s * φ s) := by simp only [hWdef, hz]; ring
    have h2 : 0 < W s := by
      rw [this]; exact mul_pos hlam (mul_pos (hpos s hs) (hpos s hs))
    linarith
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hs.2
      (hφc.mono fun x hx => hsub ⟨hs.1.le.trans hx.1, hx.2⟩)
      (fun x hx => hdφ x (hsub ⟨hs.1.le.trans hx.1.le, hx.2.le⟩))
    have hξneg : deriv φ ξ < 0 := by
      rw [hξe, hφτ]
      exact div_neg_of_neg_of_pos (by linarith [hpos s hs]) (by linarith [hs.2])
    set Z := Set.Icc s ξ ∩ deriv φ ⁻¹' Set.Iic 0 with hZdef
    have hZsub : Set.Icc s ξ ⊆ I := fun x hx => hsub ⟨hs.1.le.trans hx.1, hx.2.trans hξ.2.le⟩
    have hZc : IsClosed Z :=
      (hφ'c.mono hZsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZne : ξ ∈ Z := ⟨⟨hξ.1.le, le_rfl⟩, hξneg.le⟩
    have hZbdd : BddBelow Z := ⟨s, fun t ht => ht.1.1⟩
    set c := sInf Z with hcdef
    have hc : c ∈ Z := hZc.csInf_mem ⟨ξ, hZne⟩ hZbdd
    have hcξ : c ≤ ξ := csInf_le hZbdd hZne
    have hsc : s < c := by
      refine lt_of_le_of_ne hc.1.1 fun h => ?_
      have := hc.2
      rw [← h] at this
      simp only [Set.mem_preimage, Set.mem_Iic] at this
      linarith
    have hbefore : ∀ t ∈ Set.Ico s c, 0 < deriv φ t := by
      intro t ht
      by_contra h
      push Not at h
      have : c ≤ t := csInf_le hZbdd ⟨⟨ht.1, ht.2.le.trans hcξ⟩, h⟩
      linarith [ht.2]
    have hc0 : deriv φ c = 0 := by
      by_contra hne
      have hlt : deriv φ c < 0 := lt_of_le_of_ne hc.2 hne
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo' hsc.le
        (hφ'c.mono fun x hx => hZsub ⟨hx.1, hx.2.trans hcξ⟩) ⟨hlt, hp⟩
      have := hbefore t ⟨ht.1.le, ht.2⟩
      linarith
    have hcI : c ∈ Set.Ioo σ τ := ⟨hs.1.trans hsc, hcξ.trans_lt hξ.2⟩
    have hanti : AntitoneOn D (Set.Icc s c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s c) ?_ ?_ ?_
      · intro x hx
        exact (hD x (hZsub ⟨hx.1, hx.2.trans hcξ⟩)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hD x (hZsub ⟨hx.1.le, hx.2.le.trans hcξ⟩)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Ioo σ τ := ⟨hs.1.trans hx.1, hx.2.trans hcI.2⟩
        rw [(hD x (hsub ⟨hxI.1.le, hxI.2.le⟩)).deriv]
        have h1 := mul_pos (mul_pos (mul_pos (Real.exp_pos (-G x)) (hH' x (hsub ⟨hxI.1.le, hxI.2.le⟩)))
          (hpos x hxI)) (hbefore x ⟨hx.1.le, hx.2⟩)
        linarith
    have := hanti ⟨le_rfl, hsc.le⟩ ⟨hsc.le, le_rfl⟩ hsc.le
    linarith [hZ c hcI hc0]
