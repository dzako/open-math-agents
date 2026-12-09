import OMAStatements.S_arxiv_2203_04664
import Mathlib

namespace OMA.P_arxiv_2203_04664

open SimpleGraph

theorem descent {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hg : ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) (t : V) :
    ∀ n : ℕ, ∀ w : V,
      (Finset.univ.filter (fun x => dist (p x) (p t) < dist (p w) (p t))).card ≤ n →
      ∃ W : G.Walk w t, ∀ x ∈ W.support.tail, dist (p x) (p t) < dist (p w) (p t) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    by_cases hwt : w = t
    · subst hwt
      exact ⟨Walk.nil, by simp⟩
    · obtain ⟨y, _, hy⟩ := hg w t hwt
      have hmem : y ∈ Finset.univ.filter (fun x => dist (p x) (p t) < dist (p w) (p t)) := by
        simp [hy]
      have := Finset.card_pos.mpr ⟨y, hmem⟩
      omega
  | succ n ih =>
    intro w hw
    by_cases hwt : w = t
    · subst hwt
      exact ⟨Walk.nil, by simp⟩
    · obtain ⟨y, hadj, hy⟩ := hg w t hwt
      have hsub : Finset.univ.filter (fun x => dist (p x) (p t) < dist (p y) (p t)) ⊂
          Finset.univ.filter (fun x => dist (p x) (p t) < dist (p w) (p t)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, by simp [hy], by simp⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact lt_trans hx hy
      have hc := Finset.card_lt_card hsub
      obtain ⟨W, hW⟩ := ih y (by omega)
      refine ⟨Walk.cons hadj W, ?_⟩
      intro x hx
      simp only [Walk.support_cons, List.tail_cons] at hx
      rw [← Walk.cons_tail_support] at hx
      rcases List.mem_cons.mp hx with h | h
      · subst h
        exact hy
      · exact lt_trans (hW x h) hy

theorem forward {V : Type} [Fintype V] (G : SimpleGraph V) (hT : G.IsTree)
    (p : V → EuclideanSpace ℝ (Fin 2))
    (hg : ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t))
    (u v t : V) (hadj : G.Adj u v) (hreach : (G.deleteEdges {s(u, v)}).Reachable u t) :
    dist (p t) (p u) < dist (p t) (p v) := by
  obtain ⟨W, hW⟩ := descent G p hg t _ v le_rfl
  have hbr : G.IsBridge s(u, v) :=
    isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (G.mem_edgeSet.mpr hadj)
  rw [isBridge_iff] at hbr
  have hmem : s(u, v) ∈ W.edges := by
    by_contra hne
    apply hbr
    have W' := W.toDeleteEdges {s(u, v)} (by
      intro e he hes
      rw [Set.mem_singleton_iff] at hes
      subst hes
      exact hne he)
    exact hreach.trans ⟨W'.reverse⟩
  have hu := W.fst_mem_support_of_mem_edges hmem
  rw [← Walk.cons_tail_support] at hu
  rcases List.mem_cons.mp hu with h | h
  · exact absurd h hadj.ne
  · rw [dist_comm (p t) (p u), dist_comm (p t) (p v)]
    exact hW u h

theorem backward {V : Type} (G : SimpleGraph V) (hT : G.IsTree)
    (p : V → EuclideanSpace ℝ (Fin 2))
    (h : ∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v))
    (s t : V) (hst : s ≠ t) : ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t) := by
  obtain ⟨W⟩ := hT.connected.preconnected s t
  classical
  have hP := W.bypass_isPath
  generalize W.bypass = Q at hP
  cases Q with
  | nil => exact absurd rfl hst
  | cons hadj Q' =>
    rename_i u'
    rw [Walk.cons_isPath_iff] at hP
    have hr : (G.deleteEdges {s(u', s)}).Reachable u' t :=
      ⟨Q'.toDeleteEdges {s(u', s)} (by
        intro e he hes
        rw [Set.mem_singleton_iff] at hes
        subst hes
        exact hP.2 (Q'.snd_mem_support_of_mem_edges he))⟩
    have := h u' s t hadj.symm hr
    refine ⟨u', hadj, ?_⟩
    rw [dist_comm (p u') (p t), dist_comm (p s) (p t)]
    exact this

theorem solution_main : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G hT p
  exact ⟨fun hg u v t hadj hreach => forward G hT p hg u v t hadj hreach,
    fun h s t hst => backward G hT p h s t hst⟩

end OMA.P_arxiv_2203_04664

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main :=
  OMA.P_arxiv_2203_04664.solution_main
