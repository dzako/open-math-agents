import OMAStatements.S_mo_263757

open scoped BigOperators
open OMA.S_mo_263757

namespace OMA

section Helpers

private noncomputable def psi (α R x : ℝ) : ℝ :=
  Real.exp (-2 * α * x) * (1 - x / R) ^ 2

private noncomputable def psiDeriv (α R x : ℝ) : ℝ :=
  -2 * α * psi α R x - (2 / R) * Real.exp (-2 * α * x) * (1 - x / R)

private lemma hasDerivAt_psi (α : ℝ) {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (psi α R) (psiDeriv α R x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-2 * α * y))
      (Real.exp (-2 * α * x) * (-2 * α)) x := by
    have hlin : HasDerivAt (fun y : ℝ => -2 * α * y) (-2 * α) x := by
      simpa using (hasDerivAt_id' x).const_mul (-2 * α)
    exact hlin.exp
  have h2 : HasDerivAt (fun y : ℝ => (1 - y / R) ^ 2)
      (2 * (1 - x / R) * (-(1 / R))) x := by
    have hlin : HasDerivAt (fun y : ℝ => 1 - y / R) (-(1 / R)) x := by
      have hdiv : HasDerivAt (fun y : ℝ => y / R) (1 / R) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' x).div_const R
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hdiv
    have hpow := hlin.fun_pow 2
    have hval : (2 : ℕ) * (1 - x / R) ^ (2 - 1) * -(1 / R) = 2 * (1 - x / R) * -(1 / R) := by ring
    rwa [hval] at hpow
  have hmul := h1.fun_mul h2
  have heq : Real.exp (-2 * α * x) * (-2 * α) * (1 - x / R) ^ 2 +
      Real.exp (-2 * α * x) * (2 * (1 - x / R) * -(1 / R)) = psiDeriv α R x := by
    dsimp only [psiDeriv, psi]; field_simp [hR]; ring
  rwa [heq] at hmul

private lemma psi_zero (α R : ℝ) : psi α R 0 = 1 := by
  simp [psi]

private lemma psi_self (α : ℝ) {R : ℝ} (hR : R ≠ 0) : psi α R R = 0 := by
  simp [psi, div_self hR]

private lemma psi_nonneg (α R x : ℝ) : 0 ≤ psi α R x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma psi_le_exp {α R x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc 0 R) :
    psi α R x ≤ Real.exp (-2 * α * x) := by
  dsimp only [psi]
  have h1 : 0 ≤ 1 - x / R := by rw [sub_nonneg, div_le_one hR]; exact hx.2
  have h2 : 1 - x / R ≤ 1 := by linarith [div_nonneg hx.1 hR.le]
  have hsq : (1 - x / R) ^ 2 ≤ 1 := by nlinarith
  nlinarith [Real.exp_pos (-2 * α * x)]

private lemma integral_exp_neg_two_le {R : ℝ} (_hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, Real.exp (-2 * x) ≤ 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * Real.exp (-2 * y)) (Real.exp (-2 * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2 : ℝ) x := by
      simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
    have h := hlin.exp.const_mul (-(1 / 2 : ℝ))
    have heq : -(1 / 2 : ℝ) * (Real.exp (-2 * x) * -2) = Real.exp (-2 * x) := by ring
    rwa [heq] at h
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-2 * x)) MeasureTheory.volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, Real.exp_zero]
  linarith [Real.exp_pos (-2 * R)]

private lemma continuousOn_intervalIntegral_rect {T R : ℝ} (_hT : 0 < T) (hR : 0 < R)
    {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..R, F t x) (Set.Icc 0 T) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) R) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hF_cont
  have h_eq : (fun t => ∫ x in (0 : ℝ)..R, F t x) =
      fun t => ∫ x in Set.Ioc (0 : ℝ) R, F t x :=
    funext fun t => intervalIntegral.integral_of_le hR.le
  rw [h_eq]
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ => max B 0) ?_ ?_ ?_ ?_
  · intro t ht
    have hc : ContinuousOn (F t) (Set.Icc 0 R) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro t ht
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hB (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩).trans (le_max_left B 0)
  · exact MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    exact hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hx⟩)

private lemma hasDerivAt_intervalIntegral_rect {T R : ℝ} (_hT : 0 < T) (hR : 0 < R)
    {F Ft : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R))
    (hFt_cont : ContinuousOn (fun p : ℝ × ℝ => Ft p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R))
    (hF_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 R, HasDerivAt (fun s => F s x) (Ft t x) t)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..R, F s x) (∫ x in (0 : ℝ)..R, Ft t x) t := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) R) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hFt_cont
  have hs_nhds : Set.Ioo (0 : ℝ) T ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (s := Set.Ioo (0 : ℝ) T) (bound := fun _ => max B 0)
    (F := F) (F' := Ft) (x₀ := t) (a := 0) (b := R) hs_nhds
    (by
      filter_upwards [hs_nhds] with s hs
      have hc : ContinuousOn (F s) (Set.Icc 0 R) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨Set.Ioo_subset_Icc_self hs, hx⟩)
      rw [Set.uIoc_of_le hR.le]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      have hc : ContinuousOn (F t) (Set.Icc 0 R) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨Set.Ioo_subset_Icc_self ht, hx⟩)
      exact hc.intervalIntegrable_of_Icc hR.le)
    (by
      have hc : ContinuousOn (Ft t) (Set.Icc 0 R) :=
        hFt_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨Set.Ioo_subset_Icc_self ht, hx⟩)
      rw [Set.uIoc_of_le hR.le]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards with x hx s hs
      rw [Set.uIoc_of_le hR.le] at hx
      exact (hB (s, x) ⟨Set.Ioo_subset_Icc_self hs, Set.Ioc_subset_Icc_self hx⟩).trans
        (le_max_left B 0))
    intervalIntegrable_const
    (by
      filter_upwards with x hx s hs
      rw [Set.uIoc_of_le hR.le] at hx
      exact hF_deriv s hs x (Set.Ioc_subset_Icc_self hx))
  exact hmain.2

private lemma gronwall_Icc {T C K : ℝ} (hT : 0 < T) (hC : 0 < C) (hK : 0 ≤ K)
    {E E' : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (E' t) t)
    (hE_ineq : ∀ t ∈ Set.Ioo 0 T, E' t ≤ C * E t + K)
    (hE0 : E 0 = 0) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ (K / C) * (Real.exp (C * T) - 1) := by
  let G : ℝ → ℝ := fun t => Real.exp (-C * t) * (E t + K / C)
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hE_cont.add continuousOn_const)
  have hG_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt G (Real.exp (-C * t) * (E' t - C * E t - K)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -C * s) (-C) t := by
        simpa using (hasDerivAt_id' t).const_mul (-C)
      exact hlin.exp
    have hfac : HasDerivAt (fun s : ℝ => E s + K / C) (E' t) t :=
      (hE_deriv t ht).add_const (K / C)
    have hmul := hexp.fun_mul hfac
    have heq : Real.exp (-C * t) * (-C) * (E t + K / C) + Real.exp (-C * t) * E' t =
        Real.exp (-C * t) * (E' t - C * E t - K) := by
      field_simp [hC.ne']; ring
    rwa [heq] at hmul
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hG_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hG_deriv t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hE_ineq t ht])
  intro t ht
  have hle : G t ≤ G 0 := hG_anti ⟨le_rfl, hT.le⟩ ht ht.1
  dsimp only [G] at hle
  rw [mul_zero, Real.exp_zero, one_mul, hE0, zero_add] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (C * t)).le
  have hexp_cancel : Real.exp (C * t) * Real.exp (-C * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hstep : E t + K / C ≤ Real.exp (C * t) * (K / C) := by
    calc E t + K / C
        = (Real.exp (C * t) * Real.exp (-C * t)) * (E t + K / C) := by rw [hexp_cancel, one_mul]
      _ = Real.exp (C * t) * (Real.exp (-C * t) * (E t + K / C)) := by ring
      _ ≤ Real.exp (C * t) * (K / C) := hmul
  have hexp_le : Real.exp (C * t) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC.le)
  have hKC_nn : 0 ≤ K / C := div_nonneg hK hC.le
  nlinarith

private lemma eq_zero_of_integral_nonneg_eq_zero {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hf_int : ∫ x in (0 : ℝ)..b, f x = 0) :
    ∀ x ∈ Set.Icc 0 b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x₀ hx₀) (f x₀ / 2) (by linarith)
  let c := max 0 (x₀ - δ / 2)
  let d := min b (x₀ + δ / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    refine max_lt (lt_min hb (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hdb : d ≤ b := min_le_left b _
  have hsub_ge : ∀ x ∈ Set.Icc c d, f x₀ / 2 ≤ f x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc 0 b := ⟨hc0.trans hx.1, hx.2.trans hdb⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ x := (le_max_right 0 _).trans hx.1
      have h2 : x ≤ x₀ + δ / 2 := hx.2.trans (min_le_right b _)
      constructor <;> linarith
    have hfd := hδ hx_mem hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith
  have hint_sub : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have h1 : ∫ x in c..d, (f x₀ / 2 : ℝ) ≤ ∫ x in c..d, f x :=
      intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
        ((hf_cont.mono (fun x hx => ⟨hc0.trans hx.1, hx.2.trans hdb⟩)).intervalIntegrable_of_Icc hcd.le)
        hsub_ge
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h1
  have hint_0c : 0 ≤ ∫ x in (0 : ℝ)..c, f x :=
    intervalIntegral.integral_nonneg hc0 fun x hx => hf_nn x ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩
  have hint_db : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx => hf_nn x ⟨(hc0.trans hcd.le).trans hx.1, hx.2⟩
  have hsplit1 : (∫ x in (0 : ℝ)..c, f x) + (∫ x in c..d, f x) = ∫ x in (0 : ℝ)..d, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Set.Icc_subset_Icc_right (hcd.le.trans hdb))).intervalIntegrable_of_Icc hc0)
      ((hf_cont.mono (fun x hx => ⟨hc0.trans hx.1, hx.2.trans hdb⟩)).intervalIntegrable_of_Icc hcd.le)
  have hsplit2 : (∫ x in (0 : ℝ)..d, f x) + (∫ x in d..b, f x) = ∫ x in (0 : ℝ)..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Set.Icc_subset_Icc_right hdb)).intervalIntegrable_of_Icc (hc0.trans hcd.le))
      ((hf_cont.mono (Set.Icc_subset_Icc_left (hc0.trans hcd.le))).intervalIntegrable_of_Icc hdb)
  have hpos_prod : 0 < (d - c) * (f x₀ / 2) := mul_pos (sub_pos.mpr hcd) (by linarith)
  linarith

private lemma zero_of_le_const_div_all {a B R₀ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hle : ∀ R : ℝ, R₀ ≤ R → a ≤ B / R) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let R := max (max 1 R₀) (2 * B / a + 1)
  have hR_ge : R₀ ≤ R := (le_max_right 1 R₀).trans (le_max_left _ _)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₀).trans (le_max_left _ _))
  have hbound := hle R hR_ge
  have hmul : a * R ≤ B := (le_div_iff₀ hRpos).mp hbound
  have hRbig : 2 * B / a + 1 ≤ R := le_max_right _ _
  have h1 : 2 * B + a ≤ a * R := by
    have := mul_le_mul_of_nonneg_left hRbig hpos.le
    have hsimp : a * (2 * B / a + 1) = 2 * B + a := by field_simp [hpos.ne']
    linarith
  linarith

end Helpers

/-! ### Part 1: Uniqueness of classical solutions -/

section Uniqueness

private lemma uniqueness_trace_bound
    {R M A eps : ℝ} (hR : 0 < R) (_hM_nn : 0 ≤ M) (heps_pos : 0 < eps)
    {w wx : ℝ → ℝ}
    (hw_x : ContinuousOn w (Set.Icc 0 R)) (hwx_x : ContinuousOn wx (Set.Icc 0 R))
    (hdw : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt w (wx x) x)
    (hbd_w : ∀ x ∈ Set.Icc (0 : ℝ) R, |w x| ≤ 2 * M * Real.exp (A * x)) :
    w 0 ^ 2 ≤
      eps * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
      (1 / eps + 2 * (A + 1)) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
      4 * M ^ 2 / R := by
  let α : ℝ := A + 1
  have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
  have hpsiD_c : Continuous (psiDeriv α R) := by unfold psiDeriv psi; fun_prop
  have hi_w2 : IntervalIntegrable (fun x => psi α R x * w x ^ 2) MeasureTheory.volume 0 R :=
    (hpsi_c.continuousOn.mul (hw_x.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_wx2 : IntervalIntegrable (fun x => psi α R x * wx x ^ 2) MeasureTheory.volume 0 R :=
    (hpsi_c.continuousOn.mul (hwx_x.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_exp2 : IntervalIntegrable (fun x => Real.exp (-2 * x)) MeasureTheory.volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) 0 R
  have hG_c : ContinuousOn (fun x => psi α R x * w x ^ 2) (Set.Icc 0 R) :=
    hpsi_c.continuousOn.mul (hw_x.pow 2)
  have hG_d : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun y => psi α R y * w y ^ 2)
        (psiDeriv α R x * w x ^ 2 + 2 * psi α R x * w x * wx x) x := by
    intro x hx
    have h := (hasDerivAt_psi α hR.ne' x).fun_mul ((hdw x hx).fun_pow 2)
    have heq : psiDeriv α R x * w x ^ 2 +
        psi α R x * ((2 : ℕ) * w x ^ (2 - 1) * wx x) =
        psiDeriv α R x * w x ^ 2 + 2 * psi α R x * w x * wx x := by ring
    rwa [heq] at h
  have hi_t1 : IntervalIntegrable (fun x => psiDeriv α R x * w x ^ 2) MeasureTheory.volume 0 R :=
    (hpsiD_c.continuousOn.mul (hw_x.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_t2 : IntervalIntegrable (fun x => 2 * psi α R x * w x * wx x) MeasureTheory.volume 0 R :=
    (((continuousOn_const.mul hpsi_c.continuousOn).mul hw_x).mul hwx_x).intervalIntegrable_of_Icc hR.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_c hG_d (hi_t1.add hi_t2)
  rw [psi_self α hR.ne', psi_zero α R, zero_mul, one_mul, zero_sub] at hftc
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
      -(psiDeriv α R x * w x ^ 2 + 2 * psi α R x * w x * wx x) ≤
        eps * (psi α R x * wx x ^ 2) + (1 / eps + 2 * α) * (psi α R x * w x ^ 2) +
        (8 * M ^ 2 / R) * Real.exp (-2 * x) := by
    intro x hx
    have hpsi_nn := psi_nonneg α R x
    have hyoung : -(2 * psi α R x * w x * wx x) ≤
        eps * (psi α R x * wx x ^ 2) + (1 / eps) * (psi α R x * w x ^ 2) := by
      have hsq : 0 ≤ psi α R x * (Real.sqrt eps * wx x + (1 / Real.sqrt eps) * w x) ^ 2 :=
        mul_nonneg hpsi_nn (sq_nonneg _)
      have hs1 : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps_pos.le
      have hs2 : Real.sqrt eps * (1 / Real.sqrt eps) = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.mpr heps_pos).ne'
      have hexp : (Real.sqrt eps * wx x + (1 / Real.sqrt eps) * w x) ^ 2 =
          eps * wx x ^ 2 + 2 * w x * wx x + (1 / eps) * w x ^ 2 := by
        have hinv : (1 / Real.sqrt eps) ^ 2 = 1 / eps := by rw [div_pow, one_pow, hs1]
        calc (Real.sqrt eps * wx x + (1 / Real.sqrt eps) * w x) ^ 2
            = Real.sqrt eps ^ 2 * wx x ^ 2 +
                2 * (Real.sqrt eps * (1 / Real.sqrt eps)) * w x * wx x +
                (1 / Real.sqrt eps) ^ 2 * w x ^ 2 := by ring
          _ = eps * wx x ^ 2 + 2 * w x * wx x + (1 / eps) * w x ^ 2 := by
              rw [hs1, hs2, hinv]; ring
      rw [hexp] at hsq
      nlinarith
    have hw_b := hbd_w x hx
    have hw2_b : w x ^ 2 ≤ 4 * M ^ 2 * Real.exp (2 * A * x) := by
      have h1 : w x ^ 2 = |w x| ^ 2 := (sq_abs _).symm
      rw [h1]
      calc |w x| ^ 2 ≤ (2 * M * Real.exp (A * x)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hw_b 2
        _ = 4 * M ^ 2 * (Real.exp (A * x) * Real.exp (A * x)) := by ring
        _ = 4 * M ^ 2 * Real.exp (2 * A * x) := by rw [← Real.exp_add]; ring_nf
    have hfac1 : 0 ≤ 1 - x / R := by rw [sub_nonneg, div_le_one hR]; exact hx.2
    have hfac2 : 1 - x / R ≤ 1 := by linarith [div_nonneg hx.1 hR.le]
    have hexp_comb : Real.exp (-2 * α * x) * Real.exp (2 * A * x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    have herr : (2 / R) * Real.exp (-2 * α * x) * (1 - x / R) * w x ^ 2 ≤
        (8 * M ^ 2 / R) * Real.exp (-2 * x) := by
      calc (2 / R) * Real.exp (-2 * α * x) * (1 - x / R) * w x ^ 2
          ≤ (2 / R) * Real.exp (-2 * α * x) * 1 * (4 * M ^ 2 * Real.exp (2 * A * x)) := by
            gcongr
        _ = (8 * M ^ 2 / R) * (Real.exp (-2 * α * x) * Real.exp (2 * A * x)) := by ring
        _ = (8 * M ^ 2 / R) * Real.exp (-2 * x) := by rw [hexp_comb]
    dsimp only [psiDeriv]
    linarith
  have hint_le := intervalIntegral.integral_mono_on hR.le (hi_t1.add hi_t2).neg
    (((hi_wx2.const_mul eps).add (hi_w2.const_mul (1 / eps + 2 * α))).add
      (hi_exp2.const_mul (8 * M ^ 2 / R)))
    hpt
  dsimp only [Pi.neg_apply] at hint_le
  rw [intervalIntegral.integral_neg, hftc, neg_neg,
    intervalIntegral.integral_add ((hi_wx2.const_mul eps).add (hi_w2.const_mul _)) (hi_exp2.const_mul _),
    intervalIntegral.integral_add (hi_wx2.const_mul eps) (hi_w2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_le
  have hexp_int := integral_exp_neg_two_le hR
  have hconst_nn : 0 ≤ 8 * M ^ 2 / R := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hexp_int hconst_nn
  have hhalf : 8 * M ^ 2 / R * (1 / 2 : ℝ) = 4 * M ^ 2 / R := by ring
  dsimp only [α] at hint_le
  linarith

private lemma uniqueness_energy_step
    {R M A Mv Mu v₁t zt u₂0 : ℝ}
    (hR : 0 < R) (hM_nn : 0 ≤ M) (hMv_nn : 0 ≤ Mv)
    (hv₁_bd : |v₁t| ≤ Mv) (hu₂0_bd : |u₂0| ≤ Mu)
    {w wt wx wxx ux₂ : ℝ → ℝ}
    (hw_x : ContinuousOn w (Set.Icc 0 R)) (hwx_x : ContinuousOn wx (Set.Icc 0 R))
    (hwxx_x : ContinuousOn wxx (Set.Icc 0 R)) (hux₂_x : ContinuousOn ux₂ (Set.Icc 0 R))
    (hdw : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt w (wx x) x)
    (hdwx : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt wx (wxx x) x)
    (hpde : ∀ x ∈ Set.Ioi (0 : ℝ), wt x = (1 / 2 : ℝ) * wxx x + v₁t * wx x + zt * ux₂ x)
    (hbc : wx 0 = 2 * v₁t * w 0 + 2 * zt * u₂0)
    (hbd_w : ∀ x ∈ Set.Icc (0 : ℝ) R,
      |w x| ≤ 2 * M * Real.exp (A * x) ∧ |wx x| ≤ 2 * M * Real.exp (A * x))
    (hbd_ux₂ : ∀ x ∈ Set.Icc (0 : ℝ) R, |ux₂ x| ≤ M * Real.exp (A * x)) :
    (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x * wt x) + (1 / 2 : ℝ) * zt * w 0 ≤
      (2 * (A + 1) ^ 2 + 2 * Mv ^ 2 + 1 / 2 +
        (Mv + 1) * (1 / (1 / (4 * (Mv + 1))) + 2 * (A + 1))) *
        (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
      (M ^ 2 / 4 + Mu ^ 2 / 2 + 1 / 8) * zt ^ 2 +
      (2 * M ^ 2 + 4 * (Mv + 1) * M ^ 2) / R := by
  let α : ℝ := A + 1
  let eps : ℝ := 1 / (4 * (Mv + 1))
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
  have hpsiD_c : Continuous (psiDeriv α R) := by unfold psiDeriv psi; fun_prop
  let Iw2 := ∫ x in (0 : ℝ)..R, psi α R x * w x ^ 2
  let Iwx2 := ∫ x in (0 : ℝ)..R, psi α R x * wx x ^ 2
  have hi_w2 : IntervalIntegrable (fun x => psi α R x * w x ^ 2) MeasureTheory.volume 0 R :=
    (hpsi_c.continuousOn.mul (hw_x.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_wx2 : IntervalIntegrable (fun x => psi α R x * wx x ^ 2) MeasureTheory.volume 0 R :=
    (hpsi_c.continuousOn.mul (hwx_x.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_wwx : IntervalIntegrable (fun x => psi α R x * w x * wx x) MeasureTheory.volume 0 R :=
    ((hpsi_c.continuousOn.mul hw_x).mul hwx_x).intervalIntegrable_of_Icc hR.le
  have hi_exp2 : IntervalIntegrable (fun x => Real.exp (-2 * x)) MeasureTheory.volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) 0 R
  have hpde_int : ∫ x in (0 : ℝ)..R, psi α R x * w x * wt x =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi α R x * w x * wxx x) +
      v₁t * (∫ x in (0 : ℝ)..R, psi α R x * w x * wx x) +
      zt * (∫ x in (0 : ℝ)..R, psi α R x * w x * ux₂ x) := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) R →
        psi α R x * w x * wt x =
          ((1 / 2 : ℝ) * (psi α R x * w x * wxx x) +
           v₁t * (psi α R x * w x * wx x)) +
          zt * (psi α R x * w x * ux₂ x) := by
      filter_upwards with x hx
      rw [Set.uIoc_of_le hR.le] at hx
      rw [hpde x hx.1]; ring
    rw [intervalIntegral.integral_congr_ae hae]
    have hi1 : IntervalIntegrable (fun x => psi α R x * w x * wxx x) MeasureTheory.volume 0 R :=
      ((hpsi_c.continuousOn.mul hw_x).mul hwxx_x).intervalIntegrable_of_Icc hR.le
    have hi3 : IntervalIntegrable (fun x => psi α R x * w x * ux₂ x) MeasureTheory.volume 0 R :=
      ((hpsi_c.continuousOn.mul hw_x).mul hux₂_x).intervalIntegrable_of_Icc hR.le
    rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi_wwx.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_add (hi1.const_mul _) (hi_wwx.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hibp : ∫ x in (0 : ℝ)..R, psi α R x * w x * wxx x =
      -(w 0 * wx 0) - Iwx2 - (∫ x in (0 : ℝ)..R, psiDeriv α R x * w x * wx x) := by
    have hF_ibp_c : ContinuousOn (fun x => psi α R x * w x * wx x) (Set.Icc 0 R) :=
      (hpsi_c.continuousOn.mul hw_x).mul hwx_x
    have hF_ibp_d : ∀ x ∈ Set.Ioo (0 : ℝ) R,
        HasDerivAt (fun y => psi α R y * w y * wx y)
          (psiDeriv α R x * w x * wx x + psi α R x * wx x ^ 2 +
            psi α R x * w x * wxx x) x := by
      intro x hx
      have h := ((hasDerivAt_psi α hR.ne' x).fun_mul (hdw x hx)).fun_mul (hdwx x hx)
      have heq : (psiDeriv α R x * w x + psi α R x * wx x) * wx x +
          psi α R x * w x * wxx x =
          psiDeriv α R x * w x * wx x + psi α R x * wx x ^ 2 +
            psi α R x * w x * wxx x := by ring
      rwa [heq] at h
    have hi_a : IntervalIntegrable (fun x => psiDeriv α R x * w x * wx x) MeasureTheory.volume 0 R :=
      ((hpsiD_c.continuousOn.mul hw_x).mul hwx_x).intervalIntegrable_of_Icc hR.le
    have hi_c : IntervalIntegrable (fun x => psi α R x * w x * wxx x) MeasureTheory.volume 0 R :=
      ((hpsi_c.continuousOn.mul hw_x).mul hwxx_x).intervalIntegrable_of_Icc hR.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_ibp_c hF_ibp_d
      ((hi_a.add hi_wx2).add hi_c)
    rw [psi_self α hR.ne', psi_zero α R, zero_mul, zero_mul, one_mul, zero_sub] at hftc
    rw [intervalIntegral.integral_add (hi_a.add hi_wx2) hi_c,
      intervalIntegral.integral_add hi_a hi_wx2] at hftc
    dsimp only [Iwx2]; linarith
  have htrace : w 0 ^ 2 ≤ eps * Iwx2 + (1 / eps + 2 * α) * Iw2 + 4 * M ^ 2 / R :=
    uniqueness_trace_bound hR hM_nn heps_pos hw_x hwx_x hdw (fun x hx => (hbd_w x hx).1)
  have hterm_psiD : -(1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psiDeriv α R x * w x * wx x) ≤
      (1 / 8 : ℝ) * Iwx2 + 2 * α ^ 2 * Iw2 + 2 * M ^ 2 / R := by
    have hi_pd : IntervalIntegrable (fun x => -(1 / 2 : ℝ) * (psiDeriv α R x * w x * wx x))
        MeasureTheory.volume 0 R :=
      (((hpsiD_c.continuousOn.mul hw_x).mul hwx_x).intervalIntegrable_of_Icc hR.le).const_mul _
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
        -(1 / 2 : ℝ) * (psiDeriv α R x * w x * wx x) ≤
          (1 / 8 : ℝ) * (psi α R x * wx x ^ 2) + 2 * α ^ 2 * (psi α R x * w x ^ 2) +
          (4 * M ^ 2 / R) * Real.exp (-2 * x) := by
      intro x hx
      have hy : α * (psi α R x * w x * wx x) ≤
          (1 / 8 : ℝ) * (psi α R x * wx x ^ 2) + 2 * α ^ 2 * (psi α R x * w x ^ 2) := by
        have hsq : 0 ≤ psi α R x * (wx x - 4 * α * w x) ^ 2 :=
          mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
        nlinarith
      have hw_b := hbd_w x hx
      have hwwx_b : w x * wx x ≤ 4 * M ^ 2 * Real.exp (2 * A * x) := by
        calc w x * wx x ≤ |w x * wx x| := le_abs_self _
          _ = |w x| * |wx x| := abs_mul _ _
          _ ≤ (2 * M * Real.exp (A * x)) * (2 * M * Real.exp (A * x)) :=
              mul_le_mul hw_b.1 hw_b.2 (abs_nonneg _) (by positivity)
          _ = 4 * M ^ 2 * (Real.exp (A * x) * Real.exp (A * x)) := by ring
          _ = 4 * M ^ 2 * Real.exp (2 * A * x) := by rw [← Real.exp_add]; ring_nf
      have hfac1 : 0 ≤ 1 - x / R := by rw [sub_nonneg, div_le_one hR]; exact hx.2
      have hfac2 : 1 - x / R ≤ 1 := by linarith [div_nonneg hx.1 hR.le]
      have hexp_comb : Real.exp (-2 * α * x) * Real.exp (2 * A * x) = Real.exp (-2 * x) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
      have herr : (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (w x * wx x) ≤
          (4 * M ^ 2 / R) * Real.exp (-2 * x) := by
        have hpos_f : 0 ≤ (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) := by positivity
        have hpos_r : 0 ≤ 4 * M ^ 2 * Real.exp (2 * A * x) := by positivity
        have hstep1 : (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (w x * wx x) ≤
            (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (4 * M ^ 2 * Real.exp (2 * A * x)) :=
          mul_le_mul_of_nonneg_left hwwx_b hpos_f
        have hstep2 : (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) ≤
            (1 / R) * Real.exp (-2 * α * x) * 1 :=
          mul_le_mul_of_nonneg_left hfac2 (by positivity)
        have hstep3 := mul_le_mul_of_nonneg_right hstep2 hpos_r
        have heq_r : (1 / R) * Real.exp (-2 * α * x) * 1 * (4 * M ^ 2 * Real.exp (2 * A * x)) =
            (4 * M ^ 2 / R) * Real.exp (-2 * x) := by
          calc (1 / R) * Real.exp (-2 * α * x) * 1 * (4 * M ^ 2 * Real.exp (2 * A * x))
              = (4 * M ^ 2 / R) * (Real.exp (-2 * α * x) * Real.exp (2 * A * x)) := by ring
            _ = (4 * M ^ 2 / R) * Real.exp (-2 * x) := by rw [hexp_comb]
        linarith
      have hrew_d : -(1 / 2 : ℝ) * (psiDeriv α R x * w x * wx x) =
          α * (psi α R x * w x * wx x) +
          (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (w x * wx x) := by
        dsimp only [psiDeriv]; ring
      linarith
    have hint_le := intervalIntegral.integral_mono_on hR.le hi_pd
      (((hi_wx2.const_mul (1 / 8)).add (hi_w2.const_mul (2 * α ^ 2))).add
        (hi_exp2.const_mul (4 * M ^ 2 / R)))
      hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi_wx2.const_mul _).add (hi_w2.const_mul _)) (hi_exp2.const_mul _),
      intervalIntegral.integral_add (hi_wx2.const_mul _) (hi_w2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hmul_le := mul_le_mul_of_nonneg_left (integral_exp_neg_two_le hR) (by positivity : 0 ≤ 4 * M ^ 2 / R)
    have hhalf : 4 * M ^ 2 / R * (1 / 2 : ℝ) = 2 * M ^ 2 / R := by ring
    dsimp only [Iw2, Iwx2]
    linarith
  have hterm_v1 : v₁t * (∫ x in (0 : ℝ)..R, psi α R x * w x * wx x) ≤
      (1 / 8 : ℝ) * Iwx2 + 2 * Mv ^ 2 * Iw2 := by
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
        v₁t * (psi α R x * w x * wx x) ≤
          (1 / 8 : ℝ) * (psi α R x * wx x ^ 2) + 2 * Mv ^ 2 * (psi α R x * w x ^ 2) := by
      intro x _
      have hsq : 0 ≤ psi α R x * (wx x - 4 * v₁t * w x) ^ 2 :=
        mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
      have h1 : v₁t * (psi α R x * w x * wx x) ≤
          (1 / 8 : ℝ) * (psi α R x * wx x ^ 2) + 2 * v₁t ^ 2 * (psi α R x * w x ^ 2) := by
        have hexp : psi α R x * (wx x - 4 * v₁t * w x) ^ 2 =
            psi α R x * wx x ^ 2 - 8 * (v₁t * (psi α R x * w x * wx x)) +
            16 * (v₁t ^ 2 * (psi α R x * w x ^ 2)) := by ring
        linarith
      have hv2 : v₁t ^ 2 ≤ Mv ^ 2 := by
        rw [← sq_abs v₁t]; exact pow_le_pow_left₀ (abs_nonneg _) hv₁_bd 2
      have h2 : 2 * v₁t ^ 2 * (psi α R x * w x ^ 2) ≤ 2 * Mv ^ 2 * (psi α R x * w x ^ 2) := by
        have hpw : 0 ≤ psi α R x * w x ^ 2 := mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_right hv2 hpw
        linarith
      linarith
    have hint_le := intervalIntegral.integral_mono_on hR.le (hi_wwx.const_mul v₁t)
      ((hi_wx2.const_mul (1 / 8)).add (hi_w2.const_mul (2 * Mv ^ 2))) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi_wx2.const_mul _) (hi_w2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    exact hint_le
  have hterm_z : zt * (∫ x in (0 : ℝ)..R, psi α R x * w x * ux₂ x) ≤
      (1 / 2 : ℝ) * Iw2 + (M ^ 2 / 4) * zt ^ 2 := by
    have hi_wux2 : IntervalIntegrable (fun x => psi α R x * w x * ux₂ x) MeasureTheory.volume 0 R :=
      ((hpsi_c.continuousOn.mul hw_x).mul hux₂_x).intervalIntegrable_of_Icc hR.le
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
        zt * (psi α R x * w x * ux₂ x) ≤
          (1 / 2 : ℝ) * (psi α R x * w x ^ 2) + ((M ^ 2 / 2) * zt ^ 2) * Real.exp (-2 * x) := by
      intro x hx
      have hpsi_nn := psi_nonneg α R x
      have hy : zt * (psi α R x * w x * ux₂ x) ≤
          (1 / 2 : ℝ) * (psi α R x * w x ^ 2) + (1 / 2 : ℝ) * zt ^ 2 * (psi α R x * ux₂ x ^ 2) := by
        have hsq : 0 ≤ psi α R x * (w x - zt * ux₂ x) ^ 2 :=
          mul_nonneg hpsi_nn (sq_nonneg _)
        nlinarith
      have hux2_b : ux₂ x ^ 2 ≤ M ^ 2 * Real.exp (2 * A * x) := by
        rw [← sq_abs (ux₂ x)]
        calc |ux₂ x| ^ 2 ≤ (M * Real.exp (A * x)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hbd_ux₂ x hx) 2
          _ = M ^ 2 * (Real.exp (A * x) * Real.exp (A * x)) := by ring
          _ = M ^ 2 * Real.exp (2 * A * x) := by rw [← Real.exp_add]; ring_nf
      have hexp_comb : Real.exp (-2 * α * x) * Real.exp (2 * A * x) = Real.exp (-2 * x) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
      have hpsi_ux2 : psi α R x * ux₂ x ^ 2 ≤ M ^ 2 * Real.exp (-2 * x) := by
        calc psi α R x * ux₂ x ^ 2
            ≤ Real.exp (-2 * α * x) * (M ^ 2 * Real.exp (2 * A * x)) :=
              mul_le_mul (psi_le_exp hR hx) hux2_b (sq_nonneg _) (Real.exp_pos _).le
          _ = M ^ 2 * (Real.exp (-2 * α * x) * Real.exp (2 * A * x)) := by ring
          _ = M ^ 2 * Real.exp (-2 * x) := by rw [hexp_comb]
      nlinarith [sq_nonneg zt]
    have hint_le := intervalIntegral.integral_mono_on hR.le (hi_wux2.const_mul zt)
      ((hi_w2.const_mul (1 / 2)).add (hi_exp2.const_mul ((M ^ 2 / 2) * zt ^ 2))) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi_w2.const_mul _) (hi_exp2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have hmul_le := mul_le_mul_of_nonneg_left (integral_exp_neg_two_le hR)
      (by positivity : 0 ≤ (M ^ 2 / 2) * zt ^ 2)
    dsimp only [Iw2]
    linarith
  have hbdry : -(1 / 2 : ℝ) * (w 0 * wx 0) + (1 / 2 : ℝ) * zt * w 0 ≤
      (Mv + 1) * w 0 ^ 2 + (Mu ^ 2 / 2 + 1 / 8) * zt ^ 2 := by
    rw [hbc]
    have h1 : -(v₁t * w 0 ^ 2) ≤ Mv * w 0 ^ 2 := by
      have habs : -v₁t ≤ Mv := (neg_le_abs _).trans hv₁_bd
      have hm := mul_le_mul_of_nonneg_right habs (sq_nonneg (w 0))
      linarith
    have h2 : -(zt * u₂0 * w 0) ≤ (1 / 2 : ℝ) * w 0 ^ 2 + (Mu ^ 2 / 2) * zt ^ 2 := by
      have hsq : 0 ≤ (w 0 + zt * u₂0) ^ 2 := sq_nonneg _
      have hexp : (w 0 + zt * u₂0) ^ 2 = w 0 ^ 2 + 2 * (zt * u₂0 * w 0) + zt ^ 2 * u₂0 ^ 2 := by ring
      have hu2 : u₂0 ^ 2 ≤ Mu ^ 2 := by
        rw [← sq_abs u₂0]; exact pow_le_pow_left₀ (abs_nonneg _) hu₂0_bd 2
      have hzu : zt ^ 2 * u₂0 ^ 2 ≤ zt ^ 2 * Mu ^ 2 := mul_le_mul_of_nonneg_left hu2 (sq_nonneg zt)
      linarith
    have h3 : (1 / 2 : ℝ) * zt * w 0 ≤ (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 8 : ℝ) * zt ^ 2 := by
      have hsq : 0 ≤ (2 * w 0 - zt) ^ 2 := sq_nonneg _
      have hexp : (2 * w 0 - zt) ^ 2 = 4 * w 0 ^ 2 - 4 * (zt * w 0) + zt ^ 2 := by ring
      linarith
    have hrew : -(1 / 2 : ℝ) * (w 0 * (2 * v₁t * w 0 + 2 * zt * u₂0)) + (1 / 2 : ℝ) * zt * w 0 =
        -(v₁t * w 0 ^ 2) + -(zt * u₂0 * w 0) + (1 / 2 : ℝ) * zt * w 0 := by ring
    linarith
  have heps_cancel : (Mv + 1) * eps = 1 / 4 := by
    dsimp only [eps]
    have hne : Mv + 1 ≠ 0 := by linarith
    field_simp [hne]
  have htr_scaled := mul_le_mul_of_nonneg_left htrace (by linarith : 0 ≤ Mv + 1)
  rw [hpde_int, hibp]
  dsimp only [α, eps, Iw2, Iwx2] at htr_scaled heps_cancel hterm_psiD hterm_v1 hterm_z ⊢
  calc (1 / 2 : ℝ) * (-(w 0 * wx 0) - (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) -
          ∫ x in (0 : ℝ)..R, psiDeriv (A + 1) R x * w x * wx x) +
        v₁t * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x * wx x) +
        zt * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x * ux₂ x) +
        (1 / 2 : ℝ) * zt * w 0
      = (-(1 / 2 : ℝ) * (w 0 * wx 0) + (1 / 2 : ℝ) * zt * w 0) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
        (-(1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psiDeriv (A + 1) R x * w x * wx x)) +
        v₁t * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x * wx x) +
        zt * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x * ux₂ x) := by ring
    _ ≤ ((Mv + 1) * w 0 ^ 2 + (Mu ^ 2 / 2 + 1 / 8) * zt ^ 2) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
        ((1 / 8 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
          2 * (A + 1) ^ 2 * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) + 2 * M ^ 2 / R) +
        ((1 / 8 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
          2 * Mv ^ 2 * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2)) +
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) + (M ^ 2 / 4) * zt ^ 2) := by linarith
    _ ≤ (Mv + 1) * (1 / (4 * (Mv + 1)) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
          (1 / (1 / (4 * (Mv + 1))) + 2 * (A + 1)) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
          4 * M ^ 2 / R) +
        (Mu ^ 2 / 2 + 1 / 8 + M ^ 2 / 4) * zt ^ 2 -
        (1 / 4 : ℝ) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
        (2 * (A + 1) ^ 2 + 2 * Mv ^ 2 + 1 / 2) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
        2 * M ^ 2 / R := by linarith
    _ = ((Mv + 1) * (1 / (4 * (Mv + 1))) - 1 / 4) * (∫ x in (0 : ℝ)..R, psi (A + 1) R x * wx x ^ 2) +
        (2 * (A + 1) ^ 2 + 2 * Mv ^ 2 + 1 / 2 +
          (Mv + 1) * (1 / (1 / (4 * (Mv + 1))) + 2 * (A + 1))) *
          (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
        (M ^ 2 / 4 + Mu ^ 2 / 2 + 1 / 8) * zt ^ 2 +
        (2 * M ^ 2 + 4 * (Mv + 1) * M ^ 2) / R := by ring
    _ = (2 * (A + 1) ^ 2 + 2 * Mv ^ 2 + 1 / 2 +
          (Mv + 1) * (1 / (1 / (4 * (Mv + 1))) + 2 * (A + 1))) *
          (∫ x in (0 : ℝ)..R, psi (A + 1) R x * w x ^ 2) +
        (M ^ 2 / 4 + Mu ^ 2 / 2 + 1 / 8) * zt ^ 2 +
        (2 * M ^ 2 + 4 * (Mv + 1) * M ^ 2) / R := by rw [heps_cancel, sub_self, zero_mul, zero_add]

private lemma uniqueness_proof :
    ∀ (T : ℝ), 0 < T →
      ∀ (u₁ u₂ : ℝ → ℝ → ℝ) (v₁ v₂ : ℝ → ℝ),
        IsClassicalSolution T u₁ v₁ →
        IsClassicalSolution T u₂ v₂ →
        v₁ 0 = v₂ 0 →
        (∀ x ∈ Set.Ici (0 : ℝ), u₁ 0 x = u₂ 0 x) →
        (∀ t ∈ Set.Icc 0 T, v₁ t = v₂ t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), u₁ t x = u₂ t x) := by
  intro T hT u₁ u₂ v₁ v₂ hsol₁ hsol₂ hv0 hu0
  obtain ⟨ut₁, ux₁, uxx₁, hu₁_c, hut₁_c, hux₁_c, huxx₁_c, hv₁_c, hu₁_dt, hu₁_dx, hu₁_dxx, hv₁_dt, hpde₁, hbc₁,
    M₁, A₁, hM₁_nn, hA₁_nn, hbd₁⟩ := hsol₁
  obtain ⟨ut₂, ux₂, uxx₂, hu₂_c, hut₂_c, hux₂_c, huxx₂_c, hv₂_c, hu₂_dt, hu₂_dx, hu₂_dxx, hv₂_dt, hpde₂, hbc₂,
    M₂, A₂, hM₂_nn, hA₂_nn, hbd₂⟩ := hsol₂
  let w : ℝ → ℝ → ℝ := fun t x => u₁ t x - u₂ t x
  let wt : ℝ → ℝ → ℝ := fun t x => ut₁ t x - ut₂ t x
  let wx : ℝ → ℝ → ℝ := fun t x => ux₁ t x - ux₂ t x
  let wxx : ℝ → ℝ → ℝ := fun t x => uxx₁ t x - uxx₂ t x
  let z : ℝ → ℝ := fun t => v₁ t - v₂ t
  let M : ℝ := max M₁ M₂
  let A : ℝ := max A₁ A₂
  let α : ℝ := A + 1
  have hM_nn : 0 ≤ M := le_trans hM₁_nn (le_max_left _ _)
  have hA_nn : 0 ≤ A := le_trans hA₁_nn (le_max_left _ _)
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hbd_u₁ : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), |u₁ t x| + |ux₁ t x| ≤ M * Real.exp (A * x) := by
    intro t ht x hx
    calc |u₁ t x| + |ux₁ t x|
        ≤ M₁ * Real.exp (A₁ * x) := hbd₁ t ht x hx
      _ ≤ M * Real.exp (A * x) := mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
          (Real.exp_pos _).le hM_nn
  have hbd_u₂ : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), |u₂ t x| + |ux₂ t x| ≤ M * Real.exp (A * x) := by
    intro t ht x hx
    calc |u₂ t x| + |ux₂ t x|
        ≤ M₂ * Real.exp (A₂ * x) := hbd₂ t ht x hx
      _ ≤ M * Real.exp (A * x) := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hx))
          (Real.exp_pos _).le hM_nn
  have hbd_w : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      |w t x| ≤ 2 * M * Real.exp (A * x) ∧ |wx t x| ≤ 2 * M * Real.exp (A * x) := by
    intro t ht x hx
    have h1 := hbd_u₁ t ht x hx
    have h2 := hbd_u₂ t ht x hx
    constructor
    · calc |w t x| ≤ |u₁ t x| + |u₂ t x| := abs_sub _ _
        _ ≤ 2 * M * Real.exp (A * x) := by linarith [abs_nonneg (ux₁ t x), abs_nonneg (ux₂ t x)]
    · calc |wx t x| ≤ |ux₁ t x| + |ux₂ t x| := abs_sub _ _
        _ ≤ 2 * M * Real.exp (A * x) := by linarith [abs_nonneg (u₁ t x), abs_nonneg (u₂ t x)]
  -- Uniform bounds on |v₁(t)| and |u₂(t, 0)| on [0, T]
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₁_c
  let Mv : ℝ := max Mv₀ 0
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hv₁_bd : ∀ t ∈ Set.Icc 0 T, |v₁ t| ≤ Mv := fun t ht =>
    (hMv₀ t ht).trans (le_max_left _ _)
  have hu₂0_c : ContinuousOn (fun t => u₂ t 0) (Set.Icc 0 T) :=
    hu₂_c.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, Set.mem_Ici.mpr le_rfl⟩)
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₂0_c
  let Mu : ℝ := max Mu₀ 0
  have hMu_nn : 0 ≤ Mu := le_max_right _ _
  have hu₂0_bd : ∀ t ∈ Set.Icc 0 T, |u₂ t 0| ≤ Mu := fun t ht =>
    (hMu₀ t ht).trans (le_max_left _ _)
  -- Constants for Grönwall inequality (independent of R ≥ 1)
  let eps : ℝ := 1 / (4 * (Mv + 1))
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  let Cw : ℝ := 2 * α ^ 2 + 2 * Mv ^ 2 + 1 / 2 + (Mv + 1) * (1 / eps + 2 * α)
  let Cz : ℝ := M ^ 2 / 4 + Mu ^ 2 / 2 + 1 / 8
  let C : ℝ := max 1 (2 * Cw + 2 * Cz)
  let K : ℝ := 2 * M ^ 2 + 4 * (Mv + 1) * M ^ 2
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  -- Main energy estimate for every R ≥ 1
  have hE_bound : ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2) + (1 / 2 : ℝ) * z t ^ 2 ≤
        ((K / R) / C) * (Real.exp (C * T) - 1) := by
    intro R hR1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2) + (1 / 2 : ℝ) * z t ^ 2
    let E' : ℝ → ℝ := fun t => (∫ x in (0 : ℝ)..R, psi α R x * w t x * wt t x) + (1 / 2 : ℝ) * z t * w t 0
    have hrect_sub : Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) R ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Ici (0 : ℝ) :=
      Set.prod_mono Set.Subset.rfl (fun _ hx => hx.1)
    have hw_c : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hu₁_c.sub hu₂_c).mono hrect_sub
    have hwt_c : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hut₁_c.sub hut₂_c).mono hrect_sub
    have hwx_c : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hux₁_c.sub hux₂_c).mono hrect_sub
    have hwxx_c : ContinuousOn (fun p : ℝ × ℝ => wxx p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (huxx₁_c.sub huxx₂_c).mono hrect_sub
    have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
    have hpsi_rect : ContinuousOn (fun p : ℝ × ℝ => psi α R p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hpsi_c.comp continuous_snd).continuousOn
    have hF_c : ContinuousOn (fun p : ℝ × ℝ => psi α R p.2 * w p.1 p.2 ^ 2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 R) := hpsi_rect.mul (hw_c.pow 2)
    have hFt_c : ContinuousOn (fun p : ℝ × ℝ => 2 * psi α R p.2 * w p.1 p.2 * wt p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      ((continuousOn_const.mul hpsi_rect).mul hw_c).mul hwt_c
    have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_intervalIntegral_rect hT hR hF_c)).add
        (continuousOn_const.mul ((hv₁_c.sub hv₂_c).pow 2))
    have hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (E' t) t := by
      intro t ht
      have hInt_d := hasDerivAt_intervalIntegral_rect hT hR hF_c hFt_c
        (fun s hs x hx => by
          have hs_nhds : Set.Icc (0 : ℝ) T ∈ nhds s := Icc_mem_nhds hs.1 hs.2
          have hd1 := (hu₁_dt s (Set.Ioo_subset_Icc_self hs) x hx.1).hasDerivAt hs_nhds
          have hd2 := (hu₂_dt s (Set.Ioo_subset_Icc_self hs) x hx.1).hasDerivAt hs_nhds
          have hdw : HasDerivAt (fun τ => w τ x) (wt s x) s := hd1.fun_sub hd2
          have hsq := (hdw.fun_pow 2).const_mul (psi α R x)
          have heq : psi α R x * ((2 : ℕ) * w s x ^ (2 - 1) * wt s x) =
              2 * psi α R x * w s x * wt s x := by ring
          rwa [heq] at hsq)
        ht
      have hInt_half : HasDerivAt (fun s => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, psi α R x * w s x ^ 2)
          (∫ x in (0 : ℝ)..R, psi α R x * w t x * wt t x) t := by
        have h := hInt_d.const_mul (1 / 2 : ℝ)
        have hval : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, 2 * psi α R x * w t x * wt t x =
            ∫ x in (0 : ℝ)..R, psi α R x * w t x * wt t x := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => by ring
        rwa [hval] at h
      have hz_d : HasDerivAt (fun s => (1 / 2 : ℝ) * z s ^ 2) ((1 / 2 : ℝ) * z t * w t 0) t := by
        have ht_nhds : Set.Icc (0 : ℝ) T ∈ nhds t := Icc_mem_nhds ht.1 ht.2
        have hv1d := (hv₁_dt t (Set.Ioo_subset_Icc_self ht)).hasDerivAt ht_nhds
        have hv2d := (hv₂_dt t (Set.Ioo_subset_Icc_self ht)).hasDerivAt ht_nhds
        have hdz : HasDerivAt z ((1 / 2 : ℝ) * w t 0) t := by
          have h := hv1d.fun_sub hv2d
          have heq : (1 / 2 : ℝ) * u₁ t 0 - (1 / 2 : ℝ) * u₂ t 0 = (1 / 2 : ℝ) * w t 0 := by
            dsimp only [w]; ring
          rwa [heq] at h
        have h := (hdz.fun_pow 2).const_mul (1 / 2 : ℝ)
        have heq : (1 / 2 : ℝ) * ((2 : ℕ) * z t ^ (2 - 1) * ((1 / 2 : ℝ) * w t 0)) =
            (1 / 2 : ℝ) * z t * w t 0 := by ring
        rwa [heq] at h
      exact hInt_half.fun_add hz_d
    have hE_ineq : ∀ t ∈ Set.Ioo 0 T, E' t ≤ C * E t + K / R := by
      intro t ht
      have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      -- Slice continuity on [0, R]
      have hw_x : ContinuousOn (w t) (Set.Icc 0 R) :=
        hw_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hwx_x : ContinuousOn (wx t) (Set.Icc 0 R) :=
        hwx_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hwxx_x : ContinuousOn (wxx t) (Set.Icc 0 R) :=
        hwxx_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hux₂_x : ContinuousOn (ux₂ t) (Set.Icc 0 R) :=
        (hux₂_c.mono hrect_sub).comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hcomb : E' t ≤ Cw * (∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2) + Cz * z t ^ 2 + K / R := by
        dsimp only [E', Cw, Cz, K, α, eps]
        refine uniqueness_energy_step hR hM_nn hMv_nn (hv₁_bd t ht_cc) (hu₂0_bd t ht_cc)
          hw_x hwx_x hwxx_x hux₂_x ?_ ?_ ?_ ?_ ?_ ?_
        · intro x hx
          have hx_nhds : Set.Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx.1
          exact ((hu₁_dx t ht_cc x hx.1.le).hasDerivAt hx_nhds).fun_sub
            ((hu₂_dx t ht_cc x hx.1.le).hasDerivAt hx_nhds)
        · intro x hx
          exact (hu₁_dxx t ht_cc x hx.1).fun_sub (hu₂_dxx t ht_cc x hx.1)
        · intro x hx
          have h1 := hpde₁ t ht_cc x hx
          have h2 := hpde₂ t ht_cc x hx
          dsimp only [w, wt, wx, wxx, z]
          rw [h1, h2]; ring
        · dsimp only [wx, w, z]; rw [hbc₁ t ht_cc, hbc₂ t ht_cc]; ring
        · intro x hx
          exact hbd_w t ht_cc x hx.1
        · intro x hx
          linarith [hbd_u₂ t ht_cc x hx.1, abs_nonneg (u₂ t x)]
      have hIw2_nn : 0 ≤ ∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2 :=
        intervalIntegral.integral_nonneg hR.le fun x _ => mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
      have hE_eq : E t = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2) + (1 / 2 : ℝ) * z t ^ 2 := rfl
      have hC_ge : 2 * Cw + 2 * Cz ≤ C := le_max_right _ _
      have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
      have hCz_nn : 0 ≤ Cz := by dsimp only [Cz]; positivity
      have hCE : Cw * (∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2) + Cz * z t ^ 2 ≤ C * E t := by
        rw [hE_eq]
        nlinarith [sq_nonneg (z t)]
      linarith
    have hE0 : E 0 = 0 := by
      dsimp only [E]
      have hz0 : z 0 = 0 := sub_eq_zero.mpr hv0
      have hint0 : ∫ x in (0 : ℝ)..R, psi α R x * w 0 x ^ 2 = 0 := by
        have hzero : ∀ x ∈ Set.uIcc (0 : ℝ) R, psi α R x * w 0 x ^ 2 = 0 := by
          intro x hx
          rw [Set.uIcc_of_le hR.le] at hx
          have : w 0 x = 0 := sub_eq_zero.mpr (hu0 x hx.1)
          simp [this]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      rw [hz0, hint0]; ring
    exact gronwall_Icc hT hC_pos (div_nonneg hK_nn hR.le) hE_cont hE_deriv hE_ineq hE0
  -- Let R → ∞ to deduce v₁ = v₂ and u₁ = u₂
  let B := (K / C) * (Real.exp (C * T) - 1)
  have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg hK_nn hC_pos.le)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC_pos.le hT.le)))
  constructor
  · intro t ht
    have hz2_zero : z t ^ 2 = 0 := by
      refine zero_of_le_const_div_all (R₀ := 1) (sq_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB_nn) fun R hR1 => ?_
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hIw_nn : 0 ≤ ∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2 :=
        intervalIntegral.integral_nonneg hR.le fun x _ => mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
      have hEb := hE_bound R hR1 t ht
      have hrew : (K / R) / C * (Real.exp (C * T) - 1) = B / R := by dsimp only [B]; ring
      rw [hrew] at hEb
      have hle : (1 / 2 : ℝ) * z t ^ 2 ≤ B / R := by linarith
      have h2B : 2 * (B / R) = (2 * B) / R := by ring
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz2_zero)
  · intro t ht x₀ hx₀
    let b : ℝ := x₀ + 1
    have hb_pos : 0 < b := by dsimp only [b]; linarith [Set.mem_Ici.mp hx₀]
    have hw_x : ContinuousOn (w t) (Set.Icc 0 b) :=
      (hu₁_c.sub hu₂_c).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨ht, hx.1⟩)
    have hf_c : ContinuousOn (fun x => Real.exp (-2 * α * x) * w t x ^ 2) (Set.Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hw_x.pow 2)
    have hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ Real.exp (-2 * α * x) * w t x ^ 2 :=
      fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hint_zero : ∫ x in (0 : ℝ)..b, Real.exp (-2 * α * x) * w t x ^ 2 = 0 := by
      refine zero_of_le_const_div_all (R₀ := max 1 (2 * b))
        (intervalIntegral.integral_nonneg hb_pos.le hf_nn)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hB_nn) fun R hRge => ?_
      have hR1 : 1 ≤ R := (le_max_left 1 (2 * b)).trans hRge
      have hR2b : 2 * b ≤ R := (le_max_right 1 (2 * b)).trans hRge
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hEb := hE_bound R hR1 t ht
      have hrew : (K / R) / C * (Real.exp (C * T) - 1) = B / R := by dsimp only [B]; ring
      rw [hrew] at hEb
      have hIw_le : ∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2 ≤ (2 * B) / R := by
        have h2B : 2 * (B / R) = (2 * B) / R := by ring
        linarith [sq_nonneg (z t)]
      have hw_R : ContinuousOn (w t) (Set.Icc 0 R) :=
        (hu₁_c.sub hu₂_c).comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx.1⟩)
      have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
      have hsplit : (∫ x in (0 : ℝ)..b, psi α R x * w t x ^ 2) +
          (∫ x in b..R, psi α R x * w t x ^ 2) = ∫ x in (0 : ℝ)..R, psi α R x * w t x ^ 2 :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hpsi_c.continuousOn.mul (hw_x.pow 2)).intervalIntegrable_of_Icc hb_pos.le)
          (((hpsi_c.continuousOn.mul (hw_R.pow 2)).mono (Set.Icc_subset_Icc_left hb_pos.le)).intervalIntegrable_of_Icc (by linarith))
      have htail_nn : 0 ≤ ∫ x in b..R, psi α R x * w t x ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
      have hpt : ∀ x ∈ Set.Icc (0 : ℝ) b,
          (1 / 4 : ℝ) * (Real.exp (-2 * α * x) * w t x ^ 2) ≤ psi α R x * w t x ^ 2 := by
        intro x hx
        have hdiv : x / R ≤ 1 / 2 := by
          rw [div_le_iff₀ hR]; linarith [hx.2]
        have hsq : (1 / 4 : ℝ) ≤ (1 - x / R) ^ 2 := by nlinarith
        dsimp only [psi]
        have hew : 0 ≤ Real.exp (-2 * α * x) * w t x ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        nlinarith
      have hmono := intervalIntegral.integral_mono_on hb_pos.le
        ((hf_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_pos.le).const_mul (1 / 4 : ℝ))
        ((hpsi_c.continuousOn.mul (hw_x.pow 2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_pos.le)
        hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hmono
      have h8B : 4 * ((2 * B) / R) = (8 * B) / R := by ring
      linarith
    have hval := eq_zero_of_integral_nonneg_eq_zero hb_pos hf_c hf_nn hint_zero x₀ ⟨hx₀, by dsimp only [b]; linarith⟩
    have hw2 : w t x₀ ^ 2 = 0 := (mul_eq_zero.mp hval).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw2)

end Uniqueness

/-! ### Part 2: Positivity and monotonicity preservation -/

section Positivity

private noncomputable def negQuartic (s : ℝ) : ℝ := (1 / 4 : ℝ) * (min s 0) ^ 4
private def negQuartic' (s : ℝ) : ℝ := (min s 0) ^ 3
private def negQuartic'' (s : ℝ) : ℝ := 3 * (min s 0) ^ 2

private lemma negQuartic_nonneg (s : ℝ) : 0 ≤ negQuartic s := by
  dsimp only [negQuartic]; positivity

private lemma negQuartic_eq_zero_iff (s : ℝ) : negQuartic s = 0 ↔ 0 ≤ s := by
  dsimp only [negQuartic]
  constructor
  · intro h
    have hm : min s 0 = 0 := by
      have h4 : (min s 0) ^ 4 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero h4
    exact min_eq_right_iff.mp hm
  · intro h
    rw [min_eq_right h]; norm_num

private lemma negQuartic'_mul_self (s : ℝ) : negQuartic' s * s = 4 * negQuartic s := by
  dsimp only [negQuartic', negQuartic]
  rcases le_total s 0 with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

private lemma hasDerivAt_negQuartic (s : ℝ) : HasDerivAt negQuartic (negQuartic' s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : negQuartic =ᶠ[nhds s] fun τ : ℝ => (1 / 4 : ℝ) * τ ^ 4 := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      simp [negQuartic, min_eq_left (Set.mem_Iio.mp hτ).le]
    have hd : HasDerivAt (fun τ : ℝ => (1 / 4 : ℝ) * τ ^ 4) (s ^ 3) s := by
      have h := ((hasDerivAt_id' s).fun_pow 4).const_mul (1 / 4 : ℝ)
      have heq : (1 / 4 : ℝ) * ((4 : ℕ) * s ^ (4 - 1) * 1) = s ^ 3 := by ring
      rwa [heq] at h
    have hval : s ^ 3 = negQuartic' s := by simp [negQuartic', min_eq_left hlt.le]
    exact hev.hasDerivAt_iff.mpr (by rwa [hval] at hd)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, negQuartic, negQuartic', min_self, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have hhc : |h| ≤ c := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with hle | hge
      · rw [min_eq_left hle]
      · rw [min_eq_right hge, abs_zero]; exact abs_nonneg h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      abs_pow]
    have h4 : |min h 0| ^ 4 ≤ |h| ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hmin 4
    have h42 : |h| ^ 4 ≤ |h| ^ 2 := by
      have : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      nlinarith [sq_nonneg |h|]
    have h2c : |h| ^ 2 ≤ c * |h| := by nlinarith [abs_nonneg h]
    have hm4_nn : 0 ≤ |min h 0| ^ 4 := by positivity
    linarith
  · have hev : negQuartic =ᶠ[nhds s] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      simp [negQuartic, min_eq_right (Set.mem_Ioi.mp hτ).le]
    have hval : (0 : ℝ) = negQuartic' s := by simp [negQuartic', min_eq_right hgt.le]
    exact hev.hasDerivAt_iff.mpr (by rw [← hval]; exact hasDerivAt_const s 0)

private lemma hasDerivAt_negQuartic' (s : ℝ) : HasDerivAt negQuartic' (negQuartic'' s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : negQuartic' =ᶠ[nhds s] fun τ : ℝ => τ ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      simp [negQuartic', min_eq_left (Set.mem_Iio.mp hτ).le]
    have hd : HasDerivAt (fun τ : ℝ => τ ^ 3) (3 * s ^ 2) s := by
      have h := (hasDerivAt_id' s).fun_pow 3
      have heq : (3 : ℕ) * s ^ (3 - 1) * 1 = 3 * s ^ 2 := by ring
      rwa [heq] at h
    have hval : 3 * s ^ 2 = negQuartic'' s := by simp [negQuartic'', min_eq_left hlt.le]
    exact hev.hasDerivAt_iff.mpr (by rwa [hval] at hd)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, negQuartic', negQuartic'', min_self, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have hhc : |h| ≤ c := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with hle | hge
      · rw [min_eq_left hle]
      · rw [min_eq_right hge, abs_zero]; exact abs_nonneg h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h3 : |min h 0| ^ 3 ≤ |h| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hmin 3
    have h32 : |h| ^ 3 ≤ |h| ^ 2 := by nlinarith [sq_nonneg |h|, abs_nonneg h]
    have h2c : |h| ^ 2 ≤ c * |h| := by nlinarith [abs_nonneg h]
    linarith
  · have hev : negQuartic' =ᶠ[nhds s] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      simp [negQuartic', min_eq_right (Set.mem_Ioi.mp hτ).le]
    have hval : (0 : ℝ) = negQuartic'' s := by simp [negQuartic'', min_eq_right hgt.le]
    exact hev.hasDerivAt_iff.mpr (by rw [← hval]; exact hasDerivAt_const s 0)

private lemma positivity_energy_exists
    {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hsol : IsClassicalSolution T u v)
    (hu0 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u 0 x) :
    ∃ α B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
      ∫ x in (0 : ℝ)..R, psi α R x * negQuartic (u t x) ≤ B / R := by
  obtain ⟨ut, ux, uxx, hu_c, hut_c, hux_c, huxx_c, hv_c, hu_dt, hu_dx, hu_dxx, hv_dt, hpde, hbc,
    M, A, hM_nn, hA_nn, hbd⟩ := hsol
  let α : ℝ := 2 * A + 1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_c
  let Mv : ℝ := max Mv₀ 0
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hv_bd : ∀ t ∈ Set.Icc 0 T, |v t| ≤ Mv := fun t ht =>
    (hMv₀ t ht).trans (le_max_left _ _)
  let eps : ℝ := 1 / (4 * Mv + 1)
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  let C : ℝ := max 1 (4 * α ^ 2 + 4 * Mv ^ 2 + 4 * Mv * (2 * α + 1 / eps))
  let K : ℝ := M ^ 4 / 2 + Mv * M ^ 4
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hnq_c : Continuous negQuartic := by unfold negQuartic; fun_prop
  have hnq'_c : Continuous negQuartic' := by unfold negQuartic'; fun_prop
  have hnq''_c : Continuous negQuartic'' := by unfold negQuartic''; fun_prop
  -- Energy estimate for F_R(t) = ∫_0^R psi α R x * negQuartic (u t x)
  have hF_bound : ∀ (R : ℝ), 1 ≤ R → ∀ t ∈ Set.Icc 0 T,
      ∫ x in (0 : ℝ)..R, psi α R x * negQuartic (u t x) ≤
        ((K / R) / C) * (Real.exp (C * T) - 1) := by
    intro R hR1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..R, psi α R x * negQuartic (u t x)
    let F' : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * ut t x
    have hrect_sub : Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) R ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Ici (0 : ℝ) :=
      Set.prod_mono Set.Subset.rfl (fun _ hx => hx.1)
    have hu_r : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) := hu_c.mono hrect_sub
    have hut_r : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) := hut_c.mono hrect_sub
    have hux_r : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) := hux_c.mono hrect_sub
    have huxx_r : ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) := huxx_c.mono hrect_sub
    have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
    have hpsi_rect : ContinuousOn (fun p : ℝ × ℝ => psi α R p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hpsi_c.comp continuous_snd).continuousOn
    have hI_c : ContinuousOn (fun p : ℝ × ℝ => psi α R p.2 * negQuartic (u p.1 p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      hpsi_rect.mul (hnq_c.comp_continuousOn hu_r)
    have hIt_c : ContinuousOn (fun p : ℝ × ℝ => psi α R p.2 * negQuartic' (u p.1 p.2) * ut p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 R) :=
      (hpsi_rect.mul (hnq'_c.comp_continuousOn hu_r)).mul hut_r
    have hF_cont : ContinuousOn F (Set.Icc 0 T) := continuousOn_intervalIntegral_rect hT hR hI_c
    have hF_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F (F' t) t := by
      intro t ht
      refine hasDerivAt_intervalIntegral_rect hT hR
        (F := fun s x => psi α R x * negQuartic (u s x))
        (Ft := fun s x => psi α R x * negQuartic' (u s x) * ut s x)
        hI_c hIt_c (fun s hs x hx => ?_) ht
      have hs_nhds : Set.Icc (0 : ℝ) T ∈ nhds s := Icc_mem_nhds hs.1 hs.2
      have hdu := (hu_dt s (Set.Ioo_subset_Icc_self hs) x hx.1).hasDerivAt hs_nhds
      have hcomp : HasDerivAt (negQuartic ∘ fun τ => u τ x) (negQuartic' (u s x) * ut s x) s :=
        (hasDerivAt_negQuartic (u s x)).comp s hdu
      have hmul : HasDerivAt (fun τ => psi α R x * negQuartic (u τ x))
          (psi α R x * (negQuartic' (u s x) * ut s x)) s :=
        hcomp.const_mul (psi α R x)
      have heq : psi α R x * (negQuartic' (u s x) * ut s x) =
          psi α R x * negQuartic' (u s x) * ut s x := by ring
      rwa [heq] at hmul
    have hF_ineq : ∀ t ∈ Set.Ioo 0 T, F' t ≤ C * F t + K / R := by
      intro t ht
      have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      have hu_x : ContinuousOn (u t) (Set.Icc 0 R) :=
        hu_r.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hux_x : ContinuousOn (ux t) (Set.Icc 0 R) :=
        hux_r.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have huxx_x : ContinuousOn (uxx t) (Set.Icc 0 R) :=
        huxx_r.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht_cc, hx⟩)
      have hpsiD_c : Continuous (psiDeriv α R) := by unfold psiDeriv psi; fun_prop
      -- Rewrite F' using PDE on (0, R]
      have hpde_int : F' t =
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * uxx t x) +
          v t * (∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * ux t x) := by
        dsimp only [F']
        have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) R →
            psi α R x * negQuartic' (u t x) * ut t x =
              (1 / 2 : ℝ) * (psi α R x * negQuartic' (u t x) * uxx t x) +
              v t * (psi α R x * negQuartic' (u t x) * ux t x) := by
          filter_upwards with x hx
          rw [Set.uIoc_of_le hR.le] at hx
          rw [hpde t ht_cc x hx.1]; ring
        rw [intervalIntegral.integral_congr_ae hae]
        have hi1 : IntervalIntegrable (fun x => psi α R x * negQuartic' (u t x) * uxx t x)
            MeasureTheory.volume 0 R :=
          ((hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul huxx_x).intervalIntegrable_of_Icc hR.le
        have hi2 : IntervalIntegrable (fun x => psi α R x * negQuartic' (u t x) * ux t x)
            MeasureTheory.volume 0 R :=
          ((hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x).intervalIntegrable_of_Icc hR.le
        rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      -- IBP for ∫ psi * negQuartic'(u) * uxx
      have hibp : ∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * uxx t x =
          -(negQuartic' (u t 0) * ux t 0) -
          (∫ x in (0 : ℝ)..R, psi α R x * negQuartic'' (u t x) * ux t x ^ 2) -
          (∫ x in (0 : ℝ)..R, psiDeriv α R x * negQuartic' (u t x) * ux t x) := by
        have hG_c : ContinuousOn (fun x => psi α R x * negQuartic' (u t x) * ux t x) (Set.Icc 0 R) :=
          (hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x
        have hG_d : ∀ x ∈ Set.Ioo (0 : ℝ) R,
            HasDerivAt (fun y => psi α R y * negQuartic' (u t y) * ux t y)
              (psiDeriv α R x * negQuartic' (u t x) * ux t x +
               psi α R x * negQuartic'' (u t x) * ux t x ^ 2 +
               psi α R x * negQuartic' (u t x) * uxx t x) x := by
          intro x hx
          have hx_nhds : Set.Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx.1
          have hdu := (hu_dx t ht_cc x hx.1.le).hasDerivAt hx_nhds
          have hdux := hu_dxx t ht_cc x hx.1
          have hdnq' : HasDerivAt (fun y => negQuartic' (u t y)) (negQuartic'' (u t x) * ux t x) x :=
            (hasDerivAt_negQuartic' (u t x)).comp x hdu
          have h := ((hasDerivAt_psi α hR.ne' x).fun_mul hdnq').fun_mul hdux
          have heq : (psiDeriv α R x * negQuartic' (u t x) +
              psi α R x * (negQuartic'' (u t x) * ux t x)) * ux t x +
              psi α R x * negQuartic' (u t x) * uxx t x =
              psiDeriv α R x * negQuartic' (u t x) * ux t x +
              psi α R x * negQuartic'' (u t x) * ux t x ^ 2 +
              psi α R x * negQuartic' (u t x) * uxx t x := by ring
          rwa [heq] at h
        have hi_a : IntervalIntegrable (fun x => psiDeriv α R x * negQuartic' (u t x) * ux t x)
            MeasureTheory.volume 0 R :=
          ((hpsiD_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x).intervalIntegrable_of_Icc hR.le
        have hi_b : IntervalIntegrable (fun x => psi α R x * negQuartic'' (u t x) * ux t x ^ 2)
            MeasureTheory.volume 0 R :=
          ((hpsi_c.continuousOn.mul (hnq''_c.comp_continuousOn hu_x)).mul (hux_x.pow 2)).intervalIntegrable_of_Icc hR.le
        have hi_c : IntervalIntegrable (fun x => psi α R x * negQuartic' (u t x) * uxx t x)
            MeasureTheory.volume 0 R :=
          ((hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul huxx_x).intervalIntegrable_of_Icc hR.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_c hG_d
          ((hi_a.add hi_b).add hi_c)
        rw [psi_self α hR.ne', psi_zero α R, zero_mul, zero_mul, one_mul, zero_sub] at hftc
        rw [intervalIntegral.integral_add (hi_a.add hi_b) hi_c,
          intervalIntegral.integral_add hi_a hi_b] at hftc
        linarith
      let J := ∫ x in (0 : ℝ)..R, psi α R x * (min (u t x) 0) ^ 2 * ux t x ^ 2
      have hi_nq : IntervalIntegrable (fun x => psi α R x * negQuartic (u t x)) MeasureTheory.volume 0 R :=
        (hpsi_c.continuousOn.mul (hnq_c.comp_continuousOn hu_x)).intervalIntegrable_of_Icc hR.le
      have hmin_c : ContinuousOn (fun x => min (u t x) 0) (Set.Icc 0 R) :=
        (continuous_id.min continuous_const).comp_continuousOn hu_x
      have hi_J : IntervalIntegrable (fun x => psi α R x * (min (u t x) 0) ^ 2 * ux t x ^ 2)
          MeasureTheory.volume 0 R :=
        ((hpsi_c.continuousOn.mul (hmin_c.pow 2)).mul (hux_x.pow 2)).intervalIntegrable_of_Icc hR.le
      have hi_exp2 : IntervalIntegrable (fun x => Real.exp (-2 * x)) MeasureTheory.volume 0 R :=
        Continuous.intervalIntegrable (by fun_prop) 0 R
      have hJ_eq : ∫ x in (0 : ℝ)..R, psi α R x * negQuartic'' (u t x) * ux t x ^ 2 = 3 * J := by
        dsimp only [J, negQuartic'']
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by ring
      -- Helper growth bound for |u| and |ux|
      have hgrow : ∀ x ∈ Set.Icc (0 : ℝ) R,
          |min (u t x) 0| ≤ M * Real.exp (A * x) ∧ |ux t x| ≤ M * Real.exp (A * x) := by
        intro x hx
        have hb := hbd t ht_cc x hx.1
        have hmin : |min (u t x) 0| ≤ |u t x| := by
          rcases le_total (u t x) 0 with hle | hge
          · rw [min_eq_left hle]
          · rw [min_eq_right hge, abs_zero]; exact abs_nonneg _
        exact ⟨by linarith [abs_nonneg (ux t x)], by linarith [abs_nonneg (u t x)]⟩
      -- Weighted trace inequality: negQuartic (u t 0) ≤ eps * J + (2α + 1/eps) * F t + M^4 / (4 R)
      have htrace : negQuartic (u t 0) ≤ eps * J + (2 * α + 1 / eps) * F t + M ^ 4 / (4 * R) := by
        have hT_c : ContinuousOn (fun x => psi α R x * negQuartic (u t x)) (Set.Icc 0 R) :=
          hpsi_c.continuousOn.mul (hnq_c.comp_continuousOn hu_x)
        have hT_d : ∀ x ∈ Set.Ioo (0 : ℝ) R,
            HasDerivAt (fun y => psi α R y * negQuartic (u t y))
              (psiDeriv α R x * negQuartic (u t x) + psi α R x * negQuartic' (u t x) * ux t x) x := by
          intro x hx
          have hx_nhds : Set.Ici (0 : ℝ) ∈ nhds x := Ici_mem_nhds hx.1
          have hdu := (hu_dx t ht_cc x hx.1.le).hasDerivAt hx_nhds
          have hdnq : HasDerivAt (fun y => negQuartic (u t y)) (negQuartic' (u t x) * ux t x) x :=
            (hasDerivAt_negQuartic (u t x)).comp x hdu
          have h := (hasDerivAt_psi α hR.ne' x).fun_mul hdnq
          have heq : psiDeriv α R x * negQuartic (u t x) +
              psi α R x * (negQuartic' (u t x) * ux t x) =
              psiDeriv α R x * negQuartic (u t x) + psi α R x * negQuartic' (u t x) * ux t x := by ring
          rwa [heq] at h
        have hi_t1 : IntervalIntegrable (fun x => psiDeriv α R x * negQuartic (u t x)) MeasureTheory.volume 0 R :=
          (hpsiD_c.continuousOn.mul (hnq_c.comp_continuousOn hu_x)).intervalIntegrable_of_Icc hR.le
        have hi_t2 : IntervalIntegrable (fun x => psi α R x * negQuartic' (u t x) * ux t x) MeasureTheory.volume 0 R :=
          ((hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x).intervalIntegrable_of_Icc hR.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hT_c hT_d (hi_t1.add hi_t2)
        rw [psi_self α hR.ne', psi_zero α R, zero_mul, one_mul, zero_sub] at hftc
        have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
            -(psiDeriv α R x * negQuartic (u t x) + psi α R x * negQuartic' (u t x) * ux t x) ≤
              eps * (psi α R x * (min (u t x) 0) ^ 2 * ux t x ^ 2) +
              (2 * α + 1 / eps) * (psi α R x * negQuartic (u t x)) +
              (M ^ 4 / (2 * R)) * Real.exp (-2 * x) := by
          intro x hx
          set m := min (u t x) 0
          have hyoung : -(psi α R x * m ^ 3 * ux t x) ≤
              eps * (psi α R x * m ^ 2 * ux t x ^ 2) + (1 / eps) * (psi α R x * ((1 / 4 : ℝ) * m ^ 4)) := by
            have hsq : 0 ≤ psi α R x * (Real.sqrt eps * (m * ux t x) + (1 / (2 * Real.sqrt eps)) * m ^ 2) ^ 2 :=
              mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
            have hs1 : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps_pos.le
            have hsne : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr heps_pos).ne'
            have hprod : Real.sqrt eps * (1 / (2 * Real.sqrt eps)) = 1 / 2 := by field_simp [hsne]
            have hinv : (1 / (2 * Real.sqrt eps)) ^ 2 = 1 / (4 * eps) := by
              rw [div_pow, one_pow, mul_pow, hs1]; ring
            have hexp : (Real.sqrt eps * (m * ux t x) + (1 / (2 * Real.sqrt eps)) * m ^ 2) ^ 2 =
                eps * m ^ 2 * ux t x ^ 2 + m ^ 3 * ux t x + (1 / (4 * eps)) * m ^ 4 := by
              calc (Real.sqrt eps * (m * ux t x) + (1 / (2 * Real.sqrt eps)) * m ^ 2) ^ 2
                  = Real.sqrt eps ^ 2 * (m * ux t x) ^ 2 +
                    2 * (Real.sqrt eps * (1 / (2 * Real.sqrt eps))) * (m * ux t x) * m ^ 2 +
                    (1 / (2 * Real.sqrt eps)) ^ 2 * (m ^ 2) ^ 2 := by ring
                _ = eps * m ^ 2 * ux t x ^ 2 + m ^ 3 * ux t x + (1 / (4 * eps)) * m ^ 4 := by
                    rw [hs1, hprod, hinv]; ring
            rw [hexp] at hsq
            have hrew : psi α R x * (eps * m ^ 2 * ux t x ^ 2 + m ^ 3 * ux t x + (1 / (4 * eps)) * m ^ 4) =
                eps * (psi α R x * m ^ 2 * ux t x ^ 2) + (1 / eps) * (psi α R x * ((1 / 4 : ℝ) * m ^ 4)) +
                psi α R x * m ^ 3 * ux t x := by ring
            linarith
          have hm4 : (1 / 4 : ℝ) * m ^ 4 ≤ (1 / 4 : ℝ) * M ^ 4 * Real.exp (4 * A * x) := by
            have h1 : m ^ 4 = |m| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
            rw [h1]
            have hpow : |m| ^ 4 ≤ (M * Real.exp (A * x)) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) (hgrow x hx).1 4
            have hexp4 : Real.exp (A * x) ^ 4 = Real.exp (4 * A * x) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rw [mul_pow, hexp4] at hpow
            linarith
          have hfac1 : 0 ≤ 1 - x / R := by rw [sub_nonneg, div_le_one hR]; exact hx.2
          have hfac2 : 1 - x / R ≤ 1 := by linarith [div_nonneg hx.1 hR.le]
          have hexp_comb : Real.exp (-2 * α * x) * Real.exp (4 * A * x) = Real.exp (-2 * x) := by
            rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
          have herr : (2 / R) * Real.exp (-2 * α * x) * (1 - x / R) * ((1 / 4 : ℝ) * m ^ 4) ≤
              (M ^ 4 / (2 * R)) * Real.exp (-2 * x) := by
            calc (2 / R) * Real.exp (-2 * α * x) * (1 - x / R) * ((1 / 4 : ℝ) * m ^ 4)
                ≤ (2 / R) * Real.exp (-2 * α * x) * 1 * ((1 / 4 : ℝ) * M ^ 4 * Real.exp (4 * A * x)) := by
                  gcongr
              _ = (M ^ 4 / (2 * R)) * (Real.exp (-2 * α * x) * Real.exp (4 * A * x)) := by ring
              _ = (M ^ 4 / (2 * R)) * Real.exp (-2 * x) := by rw [hexp_comb]
          have hrew : -(psiDeriv α R x * negQuartic (u t x) + psi α R x * negQuartic' (u t x) * ux t x) =
              2 * α * (psi α R x * negQuartic (u t x)) +
              (2 / R) * Real.exp (-2 * α * x) * (1 - x / R) * ((1 / 4 : ℝ) * m ^ 4) -
              psi α R x * m ^ 3 * ux t x := by
            dsimp only [psiDeriv, negQuartic, negQuartic']; ring
          have hrew2 : (2 * α + 1 / eps) * (psi α R x * negQuartic (u t x)) =
              2 * α * (psi α R x * negQuartic (u t x)) +
              (1 / eps) * (psi α R x * ((1 / 4 : ℝ) * m ^ 4)) := by
            dsimp only [negQuartic]; ring
          linarith
        have hint_le := intervalIntegral.integral_mono_on hR.le (hi_t1.add hi_t2).neg
          (((hi_J.const_mul eps).add (hi_nq.const_mul (2 * α + 1 / eps))).add
            (hi_exp2.const_mul (M ^ 4 / (2 * R)))) hpt
        have hneg_ftc : ∫ x in (0 : ℝ)..R,
            -(psiDeriv α R x * negQuartic (u t x) + psi α R x * negQuartic' (u t x) * ux t x) =
            negQuartic (u t 0) := by
          rw [intervalIntegral.integral_neg, hftc, neg_neg]
        dsimp only [Pi.neg_apply] at hint_le
        rw [hneg_ftc,
          intervalIntegral.integral_add ((hi_J.const_mul eps).add (hi_nq.const_mul _)) (hi_exp2.const_mul _),
          intervalIntegral.integral_add (hi_J.const_mul eps) (hi_nq.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hint_le
        have hmul_le := mul_le_mul_of_nonneg_left (integral_exp_neg_two_le hR)
          (by positivity : 0 ≤ M ^ 4 / (2 * R))
        have hhalf : M ^ 4 / (2 * R) * (1 / 2 : ℝ) = M ^ 4 / (4 * R) := by ring
        dsimp only [F, J]
        linarith
      -- Bound -(1/2) ∫ psiDeriv * negQuartic'(u) * ux ≤ (1/4) J + 4 α^2 F t + M^4 / (2 R)
      have hterm_psiD : -(1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psiDeriv α R x * negQuartic' (u t x) * ux t x) ≤
          (1 / 4 : ℝ) * J + 4 * α ^ 2 * F t + M ^ 4 / (2 * R) := by
        have hi_pd : IntervalIntegrable (fun x => -(1 / 2 : ℝ) * (psiDeriv α R x * negQuartic' (u t x) * ux t x))
            MeasureTheory.volume 0 R :=
          (((hpsiD_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x).intervalIntegrable_of_Icc hR.le).const_mul _
        have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
            -(1 / 2 : ℝ) * (psiDeriv α R x * negQuartic' (u t x) * ux t x) ≤
              (1 / 4 : ℝ) * (psi α R x * (min (u t x) 0) ^ 2 * ux t x ^ 2) +
              4 * α ^ 2 * (psi α R x * negQuartic (u t x)) +
              (M ^ 4 / R) * Real.exp (-2 * x) := by
          intro x hx
          set m := min (u t x) 0
          have hy : α * (psi α R x * m ^ 3 * ux t x) ≤
              (1 / 4 : ℝ) * (psi α R x * m ^ 2 * ux t x ^ 2) + 4 * α ^ 2 * (psi α R x * ((1 / 4 : ℝ) * m ^ 4)) := by
            have hsq : 0 ≤ psi α R x * ((1 / 2 : ℝ) * m * ux t x - α * m ^ 2) ^ 2 :=
              mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
            nlinarith
          have hm3ux : m ^ 3 * ux t x ≤ M ^ 4 * Real.exp (4 * A * x) := by
            have hg := hgrow x hx
            have h3 : |m| ^ 3 ≤ (M * Real.exp (A * x)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hg.1 3
            calc m ^ 3 * ux t x ≤ |m ^ 3 * ux t x| := le_abs_self _
              _ = |m| ^ 3 * |ux t x| := by rw [abs_mul, abs_pow]
              _ ≤ (M * Real.exp (A * x)) ^ 3 * (M * Real.exp (A * x)) :=
                  mul_le_mul h3 hg.2 (abs_nonneg _) (by positivity)
              _ = M ^ 4 * Real.exp (A * x) ^ 4 := by ring
              _ = M ^ 4 * Real.exp (4 * A * x) := by rw [← Real.exp_nat_mul]; congr 2; ring
          have hfac1 : 0 ≤ 1 - x / R := by rw [sub_nonneg, div_le_one hR]; exact hx.2
          have hfac2 : 1 - x / R ≤ 1 := by linarith [div_nonneg hx.1 hR.le]
          have hexp_comb : Real.exp (-2 * α * x) * Real.exp (4 * A * x) = Real.exp (-2 * x) := by
            rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
          have herr : (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (m ^ 3 * ux t x) ≤
              (M ^ 4 / R) * Real.exp (-2 * x) := by
            have hpos_f : 0 ≤ (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) := by positivity
            calc (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (m ^ 3 * ux t x)
                ≤ (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (M ^ 4 * Real.exp (4 * A * x)) :=
                  mul_le_mul_of_nonneg_left hm3ux hpos_f
              _ ≤ (1 / R) * Real.exp (-2 * α * x) * 1 * (M ^ 4 * Real.exp (4 * A * x)) := by gcongr
              _ = (M ^ 4 / R) * (Real.exp (-2 * α * x) * Real.exp (4 * A * x)) := by ring
              _ = (M ^ 4 / R) * Real.exp (-2 * x) := by rw [hexp_comb]
          have hrew : -(1 / 2 : ℝ) * (psiDeriv α R x * negQuartic' (u t x) * ux t x) =
              α * (psi α R x * m ^ 3 * ux t x) +
              (1 / R) * Real.exp (-2 * α * x) * (1 - x / R) * (m ^ 3 * ux t x) := by
            dsimp only [psiDeriv, negQuartic']; ring
          have hrew2 : 4 * α ^ 2 * (psi α R x * negQuartic (u t x)) =
              4 * α ^ 2 * (psi α R x * ((1 / 4 : ℝ) * m ^ 4)) := rfl
          linarith
        have hint_le := intervalIntegral.integral_mono_on hR.le hi_pd
          (((hi_J.const_mul (1 / 4)).add (hi_nq.const_mul (4 * α ^ 2))).add
            (hi_exp2.const_mul (M ^ 4 / R))) hpt
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((hi_J.const_mul _).add (hi_nq.const_mul _)) (hi_exp2.const_mul _),
          intervalIntegral.integral_add (hi_J.const_mul _) (hi_nq.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hint_le
        have hmul_le := mul_le_mul_of_nonneg_left (integral_exp_neg_two_le hR) (by positivity : 0 ≤ M ^ 4 / R)
        have hhalf : M ^ 4 / R * (1 / 2 : ℝ) = M ^ 4 / (2 * R) := by ring
        dsimp only [F, J]
        linarith
      -- Bound v(t) ∫ psi * negQuartic'(u) * ux ≤ (1/4) J + 4 Mv^2 F t
      have hterm_v : v t * (∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * ux t x) ≤
          (1 / 4 : ℝ) * J + 4 * Mv ^ 2 * F t := by
        have hi_v : IntervalIntegrable (fun x => v t * (psi α R x * negQuartic' (u t x) * ux t x))
            MeasureTheory.volume 0 R :=
          (((hpsi_c.continuousOn.mul (hnq'_c.comp_continuousOn hu_x)).mul hux_x).intervalIntegrable_of_Icc hR.le).const_mul _
        have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
            v t * (psi α R x * negQuartic' (u t x) * ux t x) ≤
              (1 / 4 : ℝ) * (psi α R x * (min (u t x) 0) ^ 2 * ux t x ^ 2) +
              4 * Mv ^ 2 * (psi α R x * negQuartic (u t x)) := by
          intro x _
          set m := min (u t x) 0
          have hsq : 0 ≤ psi α R x * ((1 / 2 : ℝ) * m * ux t x - v t * m ^ 2) ^ 2 :=
            mul_nonneg (psi_nonneg α R x) (sq_nonneg _)
          have hv2 : v t ^ 2 ≤ Mv ^ 2 := by
            rw [← sq_abs (v t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd t ht_cc) 2
          dsimp only [negQuartic, negQuartic']
          have hm4_nn : 0 ≤ psi α R x * m ^ 4 := mul_nonneg (psi_nonneg α R x) (by positivity)
          nlinarith
        have hint_le := intervalIntegral.integral_mono_on hR.le hi_v
          ((hi_J.const_mul (1 / 4)).add (hi_nq.const_mul (4 * Mv ^ 2))) hpt
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hi_J.const_mul _) (hi_nq.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
        exact hint_le
      -- Boundary term: -(1/2) negQuartic'(u t 0) * ux t 0 = -4 v(t) negQuartic(u t 0) ≤ 4 Mv negQuartic(u t 0)
      have hbdry : -(1 / 2 : ℝ) * (negQuartic' (u t 0) * ux t 0) ≤ 4 * Mv * negQuartic (u t 0) := by
        rw [hbc t ht_cc]
        have hmul : -(1 / 2 : ℝ) * (negQuartic' (u t 0) * (2 * v t * u t 0)) =
            -v t * (negQuartic' (u t 0) * u t 0) := by ring
        rw [hmul, negQuartic'_mul_self]
        have habs : -v t ≤ |v t| := neg_le_abs _
        nlinarith [hv_bd t ht_cc, negQuartic_nonneg (u t 0)]
      have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hR.le fun x _ =>
        mul_nonneg (mul_nonneg (psi_nonneg α R x) (sq_nonneg _)) (sq_nonneg _)
      have hF_nn : 0 ≤ F t := intervalIntegral.integral_nonneg hR.le fun x _ =>
        mul_nonneg (psi_nonneg α R x) (negQuartic_nonneg _)
      have h4Mv_eps : 4 * Mv * eps ≤ 1 := by
        dsimp only [eps]
        have hpos : 0 < 4 * Mv + 1 := by linarith
        rw [mul_one_div, div_le_one hpos]; linarith
      have htr_scaled := mul_le_mul_of_nonneg_left htrace (by linarith : 0 ≤ 4 * Mv)
      have hC_ge : 4 * α ^ 2 + 4 * Mv ^ 2 + 4 * Mv * (2 * α + 1 / eps) ≤ C := le_max_right _ _
      rw [hpde_int, hibp, hJ_eq]
      calc (1 / 2 : ℝ) * (-(negQuartic' (u t 0) * ux t 0) - 3 * J -
              ∫ x in (0 : ℝ)..R, psiDeriv α R x * negQuartic' (u t x) * ux t x) +
            v t * (∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * ux t x)
          = (-(1 / 2 : ℝ) * (negQuartic' (u t 0) * ux t 0)) - (3 / 2 : ℝ) * J +
            (-(1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, psiDeriv α R x * negQuartic' (u t x) * ux t x)) +
            v t * (∫ x in (0 : ℝ)..R, psi α R x * negQuartic' (u t x) * ux t x) := by ring
        _ ≤ 4 * Mv * negQuartic (u t 0) - (3 / 2 : ℝ) * J +
            ((1 / 4 : ℝ) * J + 4 * α ^ 2 * F t + M ^ 4 / (2 * R)) +
            ((1 / 4 : ℝ) * J + 4 * Mv ^ 2 * F t) := by linarith
        _ ≤ 4 * Mv * (eps * J + (2 * α + 1 / eps) * F t + M ^ 4 / (4 * R)) - J +
            (4 * α ^ 2 + 4 * Mv ^ 2) * F t + M ^ 4 / (2 * R) := by linarith
        _ = (4 * Mv * eps - 1) * J +
            (4 * α ^ 2 + 4 * Mv ^ 2 + 4 * Mv * (2 * α + 1 / eps)) * F t +
            (M ^ 4 / 2 + Mv * M ^ 4) / R := by ring
        _ ≤ 0 + C * F t + K / R := by
            have h1 : (4 * Mv * eps - 1) * J ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hJ_nn
            have h2 : (4 * α ^ 2 + 4 * Mv ^ 2 + 4 * Mv * (2 * α + 1 / eps)) * F t ≤ C * F t :=
              mul_le_mul_of_nonneg_right hC_ge hF_nn
            dsimp only [K]; linarith
        _ = C * F t + K / R := by ring
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      have hzero : ∀ x ∈ Set.uIcc (0 : ℝ) R, psi α R x * negQuartic (u 0 x) = 0 := by
        intro x hx
        rw [Set.uIcc_of_le hR.le] at hx
        rw [(negQuartic_eq_zero_iff (u 0 x)).mpr (hu0 x hx.1), mul_zero]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    exact gronwall_Icc hT hC_pos (div_nonneg hK_nn hR.le) hF_cont hF_deriv hF_ineq hF0
  refine ⟨α, (K / C) * (Real.exp (C * T) - 1),
    mul_nonneg (div_nonneg hK_nn hC_pos.le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC_pos.le hT.le))), ?_⟩
  intro R hR1 t ht
  have hFb := hF_bound R hR1 t ht
  have hrew : (K / R) / C * (Real.exp (C * T) - 1) = ((K / C) * (Real.exp (C * T) - 1)) / R := by ring
  rwa [hrew] at hFb

private lemma positivity_proof :
    ∀ (T : ℝ), 0 < T →
      ∀ (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
        IsClassicalSolution T u v →
        0 ≤ v 0 →
        (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u 0 x) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u t x) ∧
        (∀ t ∈ Set.Icc 0 T, v 0 ≤ v t) := by
  intro T hT u v hsol _hv0 hu0
  obtain ⟨α, B, hB_nn, hF_bound⟩ := positivity_energy_exists hT hsol hu0
  obtain ⟨_ut, _ux, _uxx, hu_c, _hut_c, _hux_c, _huxx_c, hv_c, _hu_dt, _hu_dx, _hu_dxx, hv_dt,
    _hpde, _hbc, _M, _A, _hM_nn, _hA_nn, _hbd⟩ := hsol
  have hnq_c : Continuous negQuartic := by unfold negQuartic; fun_prop
  -- Deduce u(t, x) ≥ 0 everywhere
  have hu_nn : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u t x := by
    intro t ht x₀ hx₀
    let b : ℝ := x₀ + 1
    have hb_pos : 0 < b := by dsimp only [b]; linarith [Set.mem_Ici.mp hx₀]
    have hu_x : ContinuousOn (u t) (Set.Icc 0 b) :=
      hu_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx.1⟩)
    have hf_c : ContinuousOn (fun x => Real.exp (-2 * α * x) * negQuartic (u t x)) (Set.Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hnq_c.comp_continuousOn hu_x)
    have hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ Real.exp (-2 * α * x) * negQuartic (u t x) :=
      fun x _ => mul_nonneg (Real.exp_pos _).le (negQuartic_nonneg _)
    have hint_zero : ∫ x in (0 : ℝ)..b, Real.exp (-2 * α * x) * negQuartic (u t x) = 0 := by
      refine zero_of_le_const_div_all (R₀ := max 1 (2 * b))
        (intervalIntegral.integral_nonneg hb_pos.le hf_nn)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB_nn) fun R hRge => ?_
      have hR1 : 1 ≤ R := (le_max_left 1 (2 * b)).trans hRge
      have hR2b : 2 * b ≤ R := (le_max_right 1 (2 * b)).trans hRge
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hFb := hF_bound R hR1 t ht
      have hu_R : ContinuousOn (u t) (Set.Icc 0 R) :=
        hu_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx.1⟩)
      have hpsi_c : Continuous (psi α R) := by unfold psi; fun_prop
      have hsplit : (∫ x in (0 : ℝ)..b, psi α R x * negQuartic (u t x)) +
          (∫ x in b..R, psi α R x * negQuartic (u t x)) =
          ∫ x in (0 : ℝ)..R, psi α R x * negQuartic (u t x) :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hpsi_c.continuousOn.mul (hnq_c.comp_continuousOn hu_x)).intervalIntegrable_of_Icc hb_pos.le)
          (((hpsi_c.continuousOn.mul (hnq_c.comp_continuousOn hu_R)).mono
            (Set.Icc_subset_Icc_left hb_pos.le)).intervalIntegrable_of_Icc (by linarith))
      have htail_nn : 0 ≤ ∫ x in b..R, psi α R x * negQuartic (u t x) :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ =>
          mul_nonneg (psi_nonneg α R x) (negQuartic_nonneg _)
      have hpt : ∀ x ∈ Set.Icc (0 : ℝ) b,
          (1 / 4 : ℝ) * (Real.exp (-2 * α * x) * negQuartic (u t x)) ≤
            psi α R x * negQuartic (u t x) := by
        intro x hx
        have hdiv : x / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith [hx.2]
        have hsq : (1 / 4 : ℝ) ≤ (1 - x / R) ^ 2 := by
          have h12 : (1 / 2 : ℝ) ≤ 1 - x / R := by linarith
          have hmul := mul_le_mul h12 h12 (by norm_num) (by linarith)
          linarith [sq (1 - x / R)]
        dsimp only [psi]
        have hew : 0 ≤ Real.exp (-2 * α * x) * negQuartic (u t x) :=
          mul_nonneg (Real.exp_pos _).le (negQuartic_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hsq hew
        have heq : (1 - x / R) ^ 2 * (Real.exp (-2 * α * x) * negQuartic (u t x)) =
            Real.exp (-2 * α * x) * (1 - x / R) ^ 2 * negQuartic (u t x) := by ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hb_pos.le
        ((hf_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_pos.le).const_mul (1 / 4 : ℝ))
        ((hpsi_c.continuousOn.mul (hnq_c.comp_continuousOn hu_x)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_pos.le)
        hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hle1 : ∫ x in (0 : ℝ)..b, psi α R x * negQuartic (u t x) ≤ B / R := by linarith
      have hle2 : (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..b, Real.exp (-2 * α * x) * negQuartic (u t x) ≤ B / R :=
        hmono.trans hle1
      have hmul4 : ∫ x in (0 : ℝ)..b, Real.exp (-2 * α * x) * negQuartic (u t x) ≤ 4 * (B / R) := by
        linarith
      have hrew4 : 4 * (B / R) = (4 * B) / R := by ring
      rwa [hrew4] at hmul4
    have hval := eq_zero_of_integral_nonneg_eq_zero hb_pos hf_c hf_nn hint_zero x₀
      ⟨hx₀, by dsimp only [b]; linarith⟩
    have hnq0 : negQuartic (u t x₀) = 0 := (mul_eq_zero.mp hval).resolve_left (Real.exp_pos _).ne'
    exact (negQuartic_eq_zero_iff (u t x₀)).mp hnq0
  refine ⟨hu_nn, ?_⟩
  -- Monotonicity of v: v'(t) = (1/2) u(t, 0) ≥ 0 on (0, T)
  have hv_mono : MonotoneOn v (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hv_c ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact ((hv_dt t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hd := (hv_dt t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [hd.deriv]
      have hu0_nn := hu_nn t (Set.Ioo_subset_Icc_self ht) 0 (Set.mem_Ici.mpr le_rfl)
      linarith
  intro t ht
  exact hv_mono ⟨le_rfl, hT.le⟩ ht ht.1

end Positivity

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_263757.main :=
  ⟨OMA.uniqueness_proof, OMA.positivity_proof⟩
