import OMAStatements.S_mo_224714
import Mathlib

/-!
The graph induced on treePart a (the left vertex a and all right vertices) is the star graph
centered at a, hence a tree. Vertices outside treePart a are left vertices, and two left
vertices are never adjacent in the complete bipartite graph.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  refine ⟨?_, ?_⟩
  · have h : (completeBipartiteGraph A B).induce (OMA.S_mo_224714.treePart a)
        = SimpleGraph.starGraph (⟨Sum.inl a, Or.inl rfl⟩ : OMA.S_mo_224714.treePart a) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj, ne_eq, Subtype.ext_iff,
        completeBipartiteGraph_adj]
      simp only [OMA.S_mo_224714.treePart, Set.mem_ofPred_eq] at hx hy
      rcases x with x | x <;> rcases y with y | y <;> simp_all
    rw [h]
    exact SimpleGraph.isTree_starGraph _
  · intro x hx y hy
    simp only [OMA.S_mo_224714.treePart, Set.mem_ofPred_eq, not_or] at hx hy
    rcases x with x | x <;> rcases y with y | y <;> simp_all
