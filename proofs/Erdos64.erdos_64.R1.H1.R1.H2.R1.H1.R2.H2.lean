import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Tactic

/-! A finite edge set with exactly two odd vertices contains a path joining them.
Deleting that path leaves an even subset. -/
open SimpleGraph Finset
open scoped Classical
namespace PP77Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem reach (a b : V) (S : Finset (Sym2 V)) (hab : a ≠ b)
    (hS : S ⊆ G.edgeFinset)
    (odd : ∀ v : V, Odd (S.filter (fun e => v ∈ e)).card ↔ v = a ∨ v = b) :
    ∃ w : G.Walk a b, ∀ e ∈ w.edges, e ∈ S := by
  classical
  have ha := (odd a).mpr (Or.inl rfl)
  have pos : 0 < (S.filter (fun e => a ∈ e)).card := ha.pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp pos
  obtain ⟨hm, hinc⟩ := Finset.mem_filter.mp he
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hinc
  have edge : G.Adj a c := G.mem_edgeFinset.mp (hS hm)
  by_cases hcb : c = b
  · subst c
    exact ⟨.cons edge .nil, by simpa using hm⟩
  have next (v : V) :
      Odd ((S.erase s(a,c)).filter (fun e => v ∈ e)).card ↔ v = c ∨ v = b := by
    rw [Finset.filter_erase]
    have h := odd v
    by_cases hi : v ∈ s(a,c)
    · have hmem : s(a,c) ∈ S.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨hm, hi⟩
      have hlen := Finset.card_erase_add_one hmem
      rw [← hlen, Nat.odd_add_one] at h
      have hv := Sym2.mem_iff.mp hi
      have hac := edge.ne
      rcases hv with rfl | rfl <;> simp_all
      exact Nat.not_even_iff_odd.mp (fun hv => hac (h.mp hv).symm)
    · have out : s(a,c) ∉ S.filter (fun e => v ∈ e) := fun h => hi (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem out, h]
      simp only [Sym2.mem_iff, not_or] at hi
      simp [hi.1,hi.2]
  obtain ⟨p, hp⟩ := reach c b (S.erase s(a,c)) hcb
    (fun _ he => hS (Finset.mem_of_mem_erase he)) next
  refine ⟨.cons edge p, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hm
  · exact Finset.mem_of_mem_erase (hp e he)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hm

end PP77Forest

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2.H2 := by
  classical
  intro V G _ _ a b S hab hS hodd hforest
  obtain ⟨w, hw⟩ := PP77Forest.reach a b S hab hS hodd
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hs : p.edges.toFinset ⊆ S := fun e he =>
    hw e (w.edges_bypass_subset_edges (List.mem_toFinset.mp he))
  have even (x : V) : Even (((S \ p.edges.toFinset).filter (fun e => x ∈ e)).card) := by
    have hsub : (p.edges.toFinset.filter (fun e => x ∈ e)) ⊆ S.filter (fun e => x ∈ e) :=
      Finset.filter_subset_filter _ hs
    have ht := hp.isTrail.even_countP_edges_iff x
    have hc := hp.isTrail.edges_nodup.card_eq_countP (P := fun e => x ∈ e)
    rw [← hc] at ht
    have heq : ((S \ p.edges.toFinset).filter (fun e => x ∈ e)) =
        (S.filter (fun e => x ∈ e)) \ (p.edges.toFinset.filter (fun e => x ∈ e)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset hsub, Nat.even_sub' (Finset.card_le_card hsub),
      hodd x, ← not_iff_not, Nat.not_odd_iff_even, ht]
    tauto
  have empty := hforest (S \ p.edges.toFinset) Finset.sdiff_subset even
  have eq : p.edges.toFinset = S := Finset.Subset.antisymm hs (Finset.sdiff_eq_empty_iff_subset.mp empty)
  have hl : p.length = S.card := by rw [← eq, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  refine ⟨⟨p, hp, hl⟩, ?_⟩
  intro edge absent
  refine ⟨.cons edge p.reverse, (p.reverse.cons_isCycle_iff edge).mpr ⟨hp.reverse, ?_⟩, ?_⟩
  · simpa [Walk.edges_reverse] using (fun h => absent (hs (List.mem_toFinset.mpr h)) : s(a,b) ∉ p.edges)
  · simp [hl]

