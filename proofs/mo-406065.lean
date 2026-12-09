import OMAStatements.S_mo_406065
import Mathlib

open OMA.S_mo_406065 Set

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hne hcl hcv hcont hmaps htb
  have hKc : IsCompact (closure (T '' C)) := htb.closure.isCompact_of_isClosed isClosed_closure
  suffices H : ∀ c ⊆ {K | invariantMember C T K}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ {K | invariantMember C T K}, ∀ s ∈ c, lb ⊆ s by
    obtain ⟨m, -, hm⟩ := zorn_superset_nonempty {K | invariantMember C T K} H C
      ⟨subset_rfl, hne, hcl, hcv, hmaps⟩
    exact ⟨m, hm⟩
  intro c hcS hchain hcne
  have hmem : ∀ s ∈ c, invariantMember C T s := fun s hs => hcS hs
  refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
  · obtain ⟨s, hs⟩ := hcne
    exact (sInter_subset_of_mem hs).trans (hmem s hs).1
  · -- nonempty via compactness
    let t : c → Set E := fun s => s.1 ∩ closure (T '' C)
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) t := by
      intro a b
      rcases hchain.total a.2 b.2 with h | h
      · exact ⟨a, subset_rfl, inter_subset_inter_left _ h⟩
      · exact ⟨b, inter_subset_inter_left _ h, subset_rfl⟩
    have hne' : ∀ i, (t i).Nonempty := by
      intro i
      obtain ⟨hsub, ⟨x, hx⟩, -, -, hmt⟩ := hmem i.1 i.2
      exact ⟨T x, hmt hx, subset_closure ⟨x, hsub hx, rfl⟩⟩
    have hcl' : ∀ i, IsClosed (t i) := fun i => (hmem i.1 i.2).2.2.1.inter isClosed_closure
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne'
      (fun i => hKc.inter_left (hmem i.1 i.2).2.2.1) hcl'
    refine ⟨x, ?_⟩
    rw [mem_sInter]
    intro s hs
    exact (mem_iInter.mp hx ⟨s, hs⟩).1
  · exact isClosed_sInter fun s hs => (hmem s hs).2.2.1
  · exact convex_sInter fun s hs => (hmem s hs).2.2.2.1
  · intro x hx
    rw [mem_sInter] at hx ⊢
    intro s hs
    exact (hmem s hs).2.2.2.2 (hx s hs)
