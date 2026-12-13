import OMAReductions.R_Erdos207_erdos_207_R2
import Mathlib

/-!
Deleting any edge from a minimal obstruction preserves all its vertices.
Double counting the union of two proper subfamilies then gives the
four-vertex overlap bound.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos207_erdos_207_R2.H2 := by
  intro n E hsize hupper hmin
  have hdel (e : Finset (Fin n)) (he : e ∈ E) :
      E.card+2 ≤ ((E.erase e).biUnion id).card ∧ (E.erase e).biUnion id = E.biUnion id := by
    have hc := card_erase_of_mem he
    have h := hmin (E.erase e) (erase_subset _ _) (by omega) (by omega)
    have hs : (E.erase e).biUnion id ⊆ E.biUnion id := by
      intro v hv
      obtain ⟨f,hf,hv⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨f,mem_of_mem_erase hf,hv⟩
    exact ⟨by omega, eq_of_subset_of_card_le hs (by omega)⟩
  have heq : (E.biUnion id).card = E.card+2 := by
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < E.card)
    obtain ⟨h,h'⟩ := hdel _ he
    rw [h'] at h
    omega
  refine ⟨heq,?_,?_⟩
  · intro v hv
    obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hv
    rw [← (hdel _ he).2] at hv
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hv
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    have hs : ({f,e} : Finset _) ⊆ E.filter (fun t => v ∈ t) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem_filter.mpr ⟨hf,hvf⟩
      · exact mem_filter.mpr ⟨he,hv'⟩
    have hc := card_le_card hs
    simpa [hypergraphDegree,hne] using hc
  · intro A B he hd ha hb
    have hc := card_union_of_disjoint hd
    rw [he] at hc
    have hs : A ⊆ E := he ▸ subset_union_left
    have ht : B ⊆ E := he ▸ subset_union_right
    have hA := hmin A hs ha (by omega)
    have hB := hmin B ht hb (by omega)
    have hi := card_union_add_card_inter (A.biUnion id) (B.biUnion id)
    rw [← union_biUnion,he] at hi
    omega
