import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2
import Mathlib

/-! Handshake lemma for the induced subgraph `G[S]`: the degree of `v` in `G[S]` is the number of
neighbours of `v` inside `S`, and the degree sum of `G[S]` is twice its number of edges. -/

open SimpleGraph Finset in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R2.H2 := by
  intro V _ _ G _ S
  classical
  have hdeg : ∀ v : (S : Set V), (G.induce (S : Set V)).degree v = (S.filter (G.Adj v)).card := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun (w : (S : Set V)) _ => (w : V))
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_filter]
      exact ⟨w.2, hw⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_filter] at hw
      exact ⟨⟨w, hw.1⟩, by rw [mem_neighborFinset]; exact hw.2, rfl⟩
  have h1 := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at h1
  rw [← h1]
  simp only [hdeg]
  exact Finset.sum_finset_coe (fun v => (S.filter (G.Adj v)).card) S
