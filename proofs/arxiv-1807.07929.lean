import OMAStatements.S_arxiv_1807_07929
import Mathlib

namespace OMA.P_arxiv_1807_07929

theorem exists_compact_fund {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, ∃ γ ∈ Γ, g = k * γ := by
  choose W hWc hWn using fun g : G => exists_compact_mem_nhds g
  let O : G → Set (G ⧸ Γ) := fun g => (QuotientGroup.mk : G → G ⧸ Γ) '' interior (W g)
  have hO : ∀ g, IsOpen (O g) := fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO (by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.2 ⟨g, g, mem_interior_iff_mem_nhds.2 (hWn g), rfl⟩)
  refine ⟨⋃ g ∈ t, W g, t.isCompact_biUnion (fun g _ => hWc g), fun g' => ?_⟩
  have := ht (Set.mem_univ (g' : G ⧸ Γ))
  obtain ⟨g, hg, w, hw, hwg⟩ := Set.mem_iUnion₂.1 this
  refine ⟨w, Set.mem_iUnion₂.2 ⟨g, hg, interior_subset hw⟩, w⁻¹ * g', ?_, by group⟩
  exact QuotientGroup.eq.1 hwg

end OMA.P_arxiv_1807_07929

open OMA.P_arxiv_1807_07929 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  obtain ⟨K, hKc, hK⟩ := exists_compact_fund Γ
  have hΓc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hfin : ∀ C : Set G, IsCompact C → (C ∩ (Γ : Set G)).Finite := by
    intro C hC
    have h1 : IsCompact (((↑) : Γ → G) ⁻¹' C) :=
      hΓc.isClosedEmbedding_subtypeVal.isCompact_preimage hC
    have h2 := h1.finite_of_discrete
    have : C ∩ (Γ : Set G) = ((↑) : Γ → G) '' (((↑) : Γ → G) ⁻¹' C) := by
      ext x; constructor
      · rintro ⟨hx, hxΓ⟩; exact ⟨⟨x, hxΓ⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
    rw [this]; exact h2.image _
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨V, hVc, hVn⟩ := exists_compact_mem_nhds x
  let C : Set G := (fun p : G × G => p.1⁻¹ * p.2 * p.1) '' (K ×ˢ V)
  have hCc : IsCompact C := (hKc.prod hVc).image (by fun_prop)
  let Φ : Set G := (C ∩ (Γ : Set G)) ∩ conjugatesOf (u : G)
  have hΦ : Φ.Finite := (hfin C hCc).subset Set.inter_subset_left
  let D : Set G := ⋃ φ ∈ Φ, (fun k => k * φ * k⁻¹) '' K
  have hDc : IsClosed D := by
    apply Set.Finite.isClosed_biUnion hΦ
    intro φ _
    exact (hKc.image (by fun_prop)).isClosed
  have hDsub : D ⊆ conjugatesOf (u : G) := by
    intro y hy
    obtain ⟨φ, hφ, k, _, rfl⟩ := Set.mem_iUnion₂.1 hy
    have h1 : IsConj (u : G) φ := hφ.2
    exact h1.trans (isConj_iff.2 ⟨k, rfl⟩)
  have hsub : conjugatesOf (u : G) ∩ V ⊆ D := by
    rintro y ⟨hy, hyV⟩
    obtain ⟨g, rfl⟩ := isConj_iff.1 hy
    obtain ⟨k, hk, γ, hγ, rfl⟩ := hK g
    refine Set.mem_iUnion₂.2 ⟨γ * u * γ⁻¹, ⟨⟨?_, ?_⟩, ?_⟩, k, hk, by group⟩
    · exact ⟨(k, k * γ * u * (k * γ)⁻¹), ⟨hk, hyV⟩, by simp only; group⟩
    · exact Γ.mul_mem (Γ.mul_mem hγ u.2) (Γ.inv_mem hγ)
    · exact isConj_iff.2 ⟨γ, rfl⟩
  have hx2 : x ∈ closure (conjugatesOf (u : G) ∩ V) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨z, hz1, hz2⟩ := hx (t ∩ V) (Filter.inter_mem ht hVn)
    exact ⟨z, hz1.1, hz2, hz1.2⟩
  exact hDsub ((closure_minimal hsub hDc) hx2)
