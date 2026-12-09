import OMAStatements.S_arxiv_2106_11556
import Mathlib

open Set Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11556.main := by
  intro T a ha y μ F hy hy0 hym hF hF0 hFm hμ hμ0 hinc henv t ht0 htT
  -- continuity of compositions
  have hyc : ∀ s ∈ Icc (0:ℝ) T, ContinuousWithinAt y (Icc 0 T) s := fun s hs => hy s hs
  have hμy : ContinuousOn (fun x => μ (y x)) (Icc 0 T) :=
    hμ.comp hy (fun x hx => hy0 x hx)
  have hFy : ∀ p, 2 ≤ p → ContinuousOn (fun x => F p (y x)) (Icc 0 T) := by
    intro p hp
    have h1 : ContinuousOn (fun x => (p, y x)) (Icc 0 T) :=
      continuousOn_const.prodMk hy
    exact hF.comp h1 (fun x hx => ⟨hp, hy0 x hx⟩)
  set f : ℝ → ℝ := fun s => y s - y 0 - a * s - ∫ x in (0:ℝ)..s, μ (y x) with hf
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT.le
  have hint : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t →
      IntervalIntegrable (fun x => μ (y x)) volume u v := by
    intro u v hu huv hv
    apply ContinuousOn.intervalIntegrable
    apply hμy.mono
    intro w hw
    rw [uIcc_of_le huv] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hfc : ContinuousOn f (Icc 0 t) := by
    apply ContinuousOn.sub
    · exact ((hy.mono hsub).sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
    · have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
        (f := fun x => μ (y x)) (by
          rw [uIcc_of_le ht0.le]
          exact (hμy.mono hsub).integrableOn_Icc)
      rwa [uIcc_of_le ht0.le] at this
  -- local slope estimate
  have hslope : ∀ x, 0 < x → x < t → ∀ r, 0 < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r := by
    intro x hx0 hxt r hr
    obtain ⟨p, hp2, hpx⟩ := henv (y x) (hy0 x ⟨hx0.le, by linarith⟩)
    have hxmem : x ∈ Icc (0:ℝ) T := ⟨hx0.le, by linarith⟩
    have hcont : ContinuousWithinAt (fun w => F p (y w) - μ (y w)) (Icc 0 T) x :=
      ((hFy p hp2) x hxmem).sub (hμy x hxmem)
    have hev : ∀ᶠ w in 𝓝[Icc 0 T] x, F p (y w) - μ (y w) < r / 2 :=
      hcont.eventually (gt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδw⟩ := hev
    apply Eventually.frequently
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ (t - x), lt_min hδ (by linarith), fun z hz hzx => ?_⟩
    simp only [mem_Ioi] at hzx
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hz
    have hzδ : z - x < δ := lt_of_lt_of_le hz (min_le_left _ _)
    have hzt : z < t := by linarith [min_le_right δ (t - x)]
    have hineq := hinc x z hx0 hzx (by linarith) p hp2
    have hbound : ∫ w in x..z, (F p (y w) - μ (y w)) ≤ ∫ w in x..z, r / 2 := by
      apply intervalIntegral.integral_mono_on hzx.le
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hzx.le]
        apply ((hFy p hp2).sub hμy).mono
        intro w hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · exact intervalIntegrable_const
      · intro w hw
        apply le_of_lt
        apply hδw
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]
        · exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hFint : IntervalIntegrable (fun w => F p (y w)) volume x z := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hzx.le]
      apply (hFy p hp2).mono
      intro w hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [intervalIntegral.integral_sub hFint (hint x z hx0.le hzx.le hzt.le),
      intervalIntegral.integral_const, smul_eq_mul] at hbound
    have hsplit : (∫ w in (0:ℝ)..z, μ (y w)) - ∫ w in (0:ℝ)..x, μ (y w) =
        ∫ w in x..z, μ (y w) :=
      intervalIntegral.integral_interval_sub_left (hint 0 z le_rfl (by linarith) hzt.le)
        (hint 0 x le_rfl hx0.le hxt.le)
    rw [slope_def_field, div_lt_iff₀ (by linarith)]
    simp only [hf]
    nlinarith
  -- monotone-type comparison from each s0 > 0
  have hcomp : ∀ s0, 0 < s0 → s0 < t → f t ≤ f s0 := by
    intro s0 hs0 hs0t
    have h := image_le_of_liminf_slope_right_le_deriv_boundary (f := f) (a := s0) (b := t)
      (hfc.mono (Icc_subset_Icc hs0.le le_rfl)) (B := fun _ => f s0) (B' := fun _ => 0)
      le_rfl continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx r hr => hslope x (by linarith [hx.1]) hx.2 r hr)
    exact h ⟨hs0t.le, le_rfl⟩
  have hf0 : f 0 = 0 := by simp [hf]
  have htend : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have := (hfc 0 ⟨le_rfl, ht0.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT ht0)
    exact this
  have hle : f t ≤ f 0 := by
    apply ge_of_tendsto htend
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    exact hcomp s hs.1 hs.2
  rw [hf0] at hle
  simp only [hf] at hle
  linarith
