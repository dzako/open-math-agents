import OMAStatements.S_mo_294682
import Mathlib

open Bundle Topology Filter Set

namespace OMA.E12c

theorem norm_cont {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    Continuous (fun z : TotalSpace F E => ‖z.2‖) := by
  have h : Continuous (fun z : TotalSpace F E => (inner ℝ z.2 z.2 : ℝ)) :=
    Continuous.inner_bundle (F := F) (b := TotalSpace.proj) (v := fun z => z.2)
      (w := fun z => z.2) continuous_id continuous_id
  have : (fun z : TotalSpace F E => ‖z.2‖) = fun z => Real.sqrt (inner ℝ z.2 z.2) := by
    funext z; rw [norm_eq_sqrt_real_inner]
  rw [this]
  exact h.sqrt

theorem compact_disk {B F : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] (r : ℝ) (hr : 0 ≤ r) :
    IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ r} := by
  have hN := norm_cont (F := F) E
  have loc : ∀ x : B, ∃ K : Set B, (K ∈ 𝓝 x ∧ IsCompact K) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y ∈ K, y ∈ (trivializationAt F E x).baseSet ∧
        ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ < C := by
    intro x
    obtain ⟨C, hC, hev⟩ := eventually_norm_trivializationAt_lt F E x
    have hb : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt F E x).baseSet :=
      (trivializationAt F E x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    have hev2 : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt F E x).baseSet ∧
        ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ < C := hb.and hev
    obtain ⟨K, hK, hKs⟩ := (compact_basis_nhds x).mem_iff.mp hev2
    exact ⟨K, hK, C, hC, fun y hy => hKs hy⟩
  choose K hK C hC hKC using loc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ => (hK x).1)
  let W : B → Set (B × F) := fun x =>
    (K x ×ˢ Metric.closedBall (0 : F) (C x * r)) ∩
      (trivializationAt F E x).toOpenPartialHomeomorph.symm ⁻¹' {z | ‖z.2‖ ≤ r}
  have hW : ∀ x, IsCompact ((trivializationAt F E x).toOpenPartialHomeomorph.symm '' W x) := by
    intro x
    have hsub : K x ×ˢ Metric.closedBall (0 : F) (C x * r) ⊆
        (trivializationAt F E x).toOpenPartialHomeomorph.target := by
      intro p hp
      rw [(trivializationAt F E x).mem_target]
      exact ((hKC x) p.1 hp.1).1
    have hcont := (trivializationAt F E x).toOpenPartialHomeomorph.continuousOn_symm.mono hsub
    have hcl : IsClosed (W x) :=
      hcont.preimage_isClosed_of_isClosed ((hK x).2.isClosed.prod Metric.isClosed_closedBall)
        (isClosed_le hN continuous_const)
    have hcpt : IsCompact (W x) :=
      ((hK x).2.prod (isCompact_closedBall _ _)).of_isClosed_subset hcl inter_subset_left
    exact hcpt.image_of_continuousOn (hcont.mono inter_subset_left)
  have hU : IsCompact (⋃ x ∈ t, (trivializationAt F E x).toOpenPartialHomeomorph.symm '' W x) :=
    t.isCompact_biUnion (fun x _ => hW x)
  refine hU.of_isClosed_subset (isClosed_le hN continuous_const) ?_
  intro z hz
  simp only [mem_setOf_eq] at hz
  have hz' : z.proj ∈ ⋃ x ∈ t, K x := ht (mem_univ _)
  simp only [mem_iUnion] at hz' ⊢
  obtain ⟨x, hxt, hzK⟩ := hz'
  refine ⟨x, hxt, ?_⟩
  set e := trivializationAt F E x with he
  obtain ⟨hzb, hzC⟩ := hKC x z.proj hzK
  have hsrc : z ∈ e.source := e.mem_source.mpr hzb
  refine ⟨e z, ⟨⟨?_, ?_⟩, ?_⟩, e.symm_apply_apply hsrc⟩
  · rw [e.coe_fst hsrc]; exact hzK
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : (e z).2 = e.continuousLinearMapAt ℝ z.proj z.2 := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hzb]
    rw [h2]
    calc ‖e.continuousLinearMapAt ℝ z.proj z.2‖
        ≤ ‖e.continuousLinearMapAt ℝ z.proj‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C x * r := mul_le_mul hzC.le hz (norm_nonneg _) (hC x).le
  · have hss := e.symm_apply_apply hsrc
    simp only [mem_preimage, mem_setOf_eq]
    rw [hss]
    exact hz

end OMA.E12c

open OMA.E12c in
theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hN := norm_cont (F := F) E
  have hP : IsProperMap (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hN.pow 2, fun L hL => ?_⟩
    obtain ⟨M, hM⟩ := hL.isBounded.subset_closedBall 0
    have hsub : (fun z : TotalSpace F E => ‖z.2‖ ^ 2) ⁻¹' L ⊆
        {z : TotalSpace F E | ‖z.2‖ ≤ |M| + 1} := by
      intro z hz
      have h1 := hM hz
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      simp only [mem_setOf_eq]
      have h0 := norm_nonneg z.2
      have h3 : ‖z.2‖ ^ 2 ≤ |M| := by
        have := le_abs_self (‖z.2‖ ^ 2)
        have := le_abs_self M
        linarith
      nlinarith [abs_nonneg M]
    exact (compact_disk E (|M| + 1) (by positivity)).of_isClosed_subset
      (hL.isClosed.preimage (hN.pow 2)) hsub
  exact hP.comp hS.isProperMap_subtypeVal
