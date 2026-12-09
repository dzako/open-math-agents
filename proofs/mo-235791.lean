import OMAStatements.S_mo_235791
import Mathlib

open MeasureTheory Set Metric OMA.S_mo_235791 in
theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hf hfc
  have hball : ∀ (x : X n) (r : ℝ), 0 < r → MemLp b 2 (volume.restrict (ball x r)) := by
    intro x r hr
    obtain ⟨hmeas, C, hC⟩ := hb
    have hfinb : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.mpr hfinb
    set m := ballMean b x r
    have h1 : MemLp (fun y => b y - m) 2 (volume.restrict (ball x r)) := by
      refine ⟨hmeas.restrict.sub aestronglyMeasurable_const, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have hfin : ∫⁻ y in ball x r, ‖b y - m‖ₑ ^ (2:ℝ) < ⊤ :=
        lt_of_le_of_lt (hC x r hr) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
      have e2 : ((2 : ENNReal).toReal) = (2:ℝ) := by norm_num
      rw [e2]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
    have h2 : MemLp (fun _ => m) 2 (volume.restrict (ball x r)) := memLp_const m
    have h3 := h1.add h2
    have e : (fun y => b y - m) + (fun _ => m) = b := by funext y; simp
    rwa [e] at h3
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfTop : MemLp f ⊤ volume := hf.continuous.memLp_top_of_hasCompactSupport hfc volume
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  have hRpos : 0 < |R| + 1 := by positivity
  have hsub : tsupport f ⊆ ball (0 : X n) (|R| + 1) := by
    intro y hy
    have := hR hy
    rw [mem_closedBall] at this
    rw [mem_ball]
    linarith [le_abs_self R]
  have hbf : MemLp (fun x => b x * f x) 2 volume := by
    have hind : (fun x => b x * f x) = (ball (0 : X n) (|R| + 1)).indicator (fun x => b x * f x) := by
      funext y
      by_cases hy : y ∈ ball (0 : X n) (|R| + 1)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))
        rw [this, mul_zero]
    rw [hind, memLp_indicator_iff_restrict measurableSet_ball]
    exact MemLp.mul' (hfTop.restrict _) (hball 0 _ hRpos)
  refine ⟨hf2, hbf, ?_⟩
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R', hR'⟩ := hk.isBounded.subset_closedBall 0
  have hk' : k ⊆ ball (0 : X n) (|R'| + 1) := by
    intro y hy
    have := hR' hy
    rw [mem_closedBall] at this
    rw [mem_ball]
    linarith [le_abs_self R']
  refine IntegrableOn.mono_set ?_ hk'
  have hfinb : volume (ball (0 : X n) (|R'| + 1)) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : X n) (|R'| + 1))) :=
    isFiniteMeasure_restrict.mpr hfinb
  have hp : 0 < |R'| + 1 := by positivity
  apply Integrable.sub
  · have h1 : MemLp (fun x => b x * (T (hf2.toLp f)) x) 1
        (volume.restrict (ball (0 : X n) (|R'| + 1))) :=
      MemLp.mul' ((Lp.memLp (T (hf2.toLp f))).restrict _) (hball 0 _ hp)
    exact memLp_one_iff_integrable.mp h1
  · exact ((Lp.memLp (T (hbf.toLp _))).restrict _).integrable one_le_two
