import OMAStatements.S_mo_146533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨?_, fun p => ?_, fun g h p => ?_, fun g => ?_, rfl, fun g hg p hp => ?_, fun g hne => ?_,
    ⟨Homeomorph.refl _, fun t p => ?_, contDiff_id, contDiff_id⟩, fun b => ?_, ?_⟩
  · simp only [OMA.S_mo_146533.act, OMA.S_mo_146533.shear]
    fun_prop
  · simp [OMA.S_mo_146533.act, OMA.S_mo_146533.shear]
  · simp only [OMA.S_mo_146533.act, OMA.S_mo_146533.shear, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
    constructor
    · trivial
    · ring
  · simp [OMA.S_mo_146533.act, OMA.S_mo_146533.shear, Prod.ext_iff]
  · simp only [OMA.S_mo_146533.S, Set.mem_ofPred_eq, OMA.S_mo_146533.act] at hp ⊢
    rw [hg, hp, add_zero]
  · obtain ⟨_, ⟨p, hp, rfl⟩, hS⟩ := hne
    simp only [OMA.S_mo_146533.S, Set.mem_ofPred_eq, OMA.S_mo_146533.act] at hp hS
    rw [hp, add_zero] at hS
    exact hS
  · simp [OMA.S_mo_146533.act, OMA.S_mo_146533.shear]
  · have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).prodMk
      (hasFDerivAt_snd.add ((hasFDerivAt_fst.pow 2).const_mul b))
    have hd' : HasFDerivAt (OMA.S_mo_146533.shear b) _ 0 := hd
    rw [hd'.fderiv]
    ext v <;> simp
  · rintro ⟨W, hW, h0, hp⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
    have hq : ((0 : ℝ), ((ε / 2 : ℝ), (0 : ℝ))) ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      simp only [Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact max_lt hε (max_lt (by linarith) hε)
    obtain ⟨t, v, hv, hpv⟩ := hp _ hq
    have h1 := congrArg (fun q => q.2.2) (hv 1)
    simp only [OMA.S_mo_146533.act, OMA.S_mo_146533.shear, one_mul] at h1
    have h2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.2.1]
    have h3 := congrArg (fun q => q.2.1) hpv
    simp only [OMA.S_mo_146533.act, OMA.S_mo_146533.shear] at h3
    rw [h2] at h3
    linarith
