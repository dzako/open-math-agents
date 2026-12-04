import OMAStatements.S_mo_78973

namespace MO78973Proof

lemma path3_connected : (SimpleGraph.pathGraph 3).Connected := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · exact .refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact .refl 1
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact .refl 2

lemma singleton0_connected : ((SimpleGraph.pathGraph 3).singletonSubgraph 0).Connected := by
  have : Nonempty ((SimpleGraph.pathGraph 3).singletonSubgraph 0).verts := ⟨⟨0, by simp⟩⟩
  refine ⟨⟨fun u v => ?_⟩⟩
  have hu : u = ⟨0, by simp⟩ := Subtype.ext (by simpa using u.2)
  have hv : v = ⟨0, by simp⟩ := Subtype.ext (by simpa using v.2)
  rw [hu, hv]

lemma induce02_not_preconnected :
    ¬ ((SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3))).Preconnected := by
  intro h
  obtain ⟨w⟩ := h ⟨0, by simp⟩ ⟨2, by simp⟩
  cases w with
  | @cons _ b _ hadj _ =>
    rcases b with ⟨b, hb⟩
    fin_cases b <;> simp [SimpleGraph.pathGraph_adj] at hb hadj

theorem main : (SimpleGraph.pathGraph 3).Connected ∧
    ((SimpleGraph.pathGraph 3).singletonSubgraph 0).Connected ∧
    ¬ ((SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3))).Preconnected :=
  ⟨path3_connected, singleton0_connected, induce02_not_preconnected⟩

end MO78973Proof

theorem OMA.solution : type_of% @OMA.S_mo_78973.main := @MO78973Proof.main
