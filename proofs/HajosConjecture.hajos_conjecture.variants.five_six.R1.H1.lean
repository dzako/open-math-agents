import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R1
-- Credit: @LordMike

/-!
A k-clique of G is a subdivision of K_k: list the clique as f : Fin k → V and map each edge of
K_k to the one-edge walk between its ends. A one-edge walk has no internal vertices, so the
avoidance and disjointness conditions are vacuous.
-/

open SimpleGraph HajosConjecture in
theorem OMA.solution : OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1.H1 := by
  intro V _ G k _ _ hc
  rw [SimpleGraph.CliqueFree] at hc
  push Not at hc
  obtain ⟨s, hs⟩ := hc
  let e : s ≃ Fin k := Finset.equivFinOfCardEq hs.card_eq
  let f : Fin k → V := fun i => (e.symm i : V)
  have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  have hadj : ∀ i j : Fin k, (completeGraph (Fin k)).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    exact hs.isClique (e.symm i).2 (e.symm j).2 (fun h => hij (hf h))
  refine ⟨f, fun w w' h => Walk.cons (hadj w w' h) Walk.nil, ⟨hf, ?_, ?_, ?_⟩⟩
  · intro w w' h
    exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj (hadj w w' h))
  · intro w w' h x hx
    simp at hx
  · intro _ _ _ _ _ _ _ x hx
    simp at hx
