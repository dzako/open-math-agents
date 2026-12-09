import OMAStatements.S_mo_306911
import Mathlib

open OMA.S_mo_306911 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    apply Ultrafilter.ext
    intro s
    have hs := congrFun h s
    simp only [probability] at hs
    by_cases hu : s ∈ u <;> by_cases hv : s ∈ v <;> simp_all
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · simp [probability]
    · have : (Set.univ : Set X) ∈ u := Filter.univ_mem
      simp [probability, this]
    · intro s t hst
      have hnot : ¬ (s ∈ u ∧ t ∈ u) := by
        rintro ⟨hs, ht⟩
        have h1 : s ∩ t ∈ u := Filter.inter_mem hs ht
        rw [hst.inter_eq] at h1
        simp at h1
      have hun : s ∪ t ∈ u ↔ s ∈ u ∨ t ∈ u := Ultrafilter.union_mem_iff
      simp only [probability]
      by_cases hs : s ∈ u <;> by_cases ht : t ∈ u <;> simp_all
  · have h2 : ∀ x : X, Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x)
        = stoneCechUnit x := fun x => congrFun (ultrafilter_extend_extends _) x
    constructor
    · intro hinj
      rw [discreteTopology_iff_isOpen_singleton]
      by_contra hne
      simp only [not_forall] at hne
      obtain ⟨x, hx⟩ := hne
      have hcl : x ∈ closure ({x}ᶜ : Set X) := by
        rw [closure_compl, Set.mem_compl_iff]
        intro hxi
        apply hx
        have : interior ({x} : Set X) = {x} :=
          Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.2 hxi)
        rw [← this]
        exact isOpen_interior
      rw [mem_closure_iff_nhdsWithin_neBot] at hcl
      have hu : ((Ultrafilter.of (𝓝[{x}ᶜ] x) : Ultrafilter X) : Filter X) ≤ 𝓝[{x}ᶜ] x :=
        Ultrafilter.of_le _
      have hux : ((Ultrafilter.of (𝓝[{x}ᶜ] x) : Ultrafilter X) : Filter X) ≤ 𝓝 x :=
        hu.trans nhdsWithin_le_nhds
      have hne : (Ultrafilter.of (𝓝[{x}ᶜ] x) : Ultrafilter X) ≠ pure x := by
        intro h
        have h1 : ({x}ᶜ : Set X) ∈ (Ultrafilter.of (𝓝[{x}ᶜ] x) : Ultrafilter X) :=
          hu self_mem_nhdsWithin
        rw [h] at h1
        simp at h1
      apply hne
      apply hinj
      rw [h2, ultrafilter_extend_eq_iff]
      exact (Filter.map_mono hux).trans (continuous_stoneCechUnit.tendsto x)
    · intro hd
      have hc : Continuous (pure : X → Ultrafilter X) := continuous_of_discreteTopology
      have heq : (stoneCechExtend hc ∘ Ultrafilter.extend (stoneCechUnit : X → StoneCech X))
          = id := by
        apply denseRange_pure.equalizer
        · exact (continuous_stoneCechExtend hc).comp (continuous_ultrafilter_extend _)
        · exact continuous_id
        · funext x
          simp only [Function.comp_apply, id]
          rw [h2]
          exact congrFun (stoneCechExtend_extends hc) x
      intro a b hab
      have := congrFun heq a
      have hb := congrFun heq b
      simp only [Function.comp_apply, id] at this hb
      rw [← this, ← hb, hab]
