import FormalConjectures.ErdosProblems.«554»

/-! The original five-cycle proof was submitted by @eitanteperman.
This argument builds on the shorter proofs by @VestigeClub, @katiem08 and @tannerbahora. -/

open SimpleGraph

theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five := by
  refine IsLeast.csInf_eq ⟨fun _ ↦ ⟨0, .of_le fun _ _ h ↦ by simp [h.ne, Fin.eq_zero]⟩, ?_⟩
  intro n hn
  obtain ⟨_, ⟨f⟩⟩ := hn fun _ ↦ 0
  exact Fin.le_of_embedding f.toEmbedding
