import FormalConjectures.ErdosProblems.«23»

/-! This shortens the neighborhood-cut argument in the previous proof.
The two vertices outside a length-two path determine the only possible
monochromatic edge. In a matching, orienting each edge gives a proper coloring. -/

open SimpleGraph Finset

/-- Any three distinct vertices leave at most two others to account for. -/
lemma OMA.cover (v a b : Fin 5) (h : v ≠ a ∧ v ≠ b ∧ a ≠ b) :
    ∃ x y : Fin 5, ∀ i, i = v ∨ i = a ∨ i = b ∨ i = x ∨ i = y := by
  revert v a b
  decide

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G free
  have tri (v a b) := mt is3Clique_triple_iff.2 (free {v,a,b})
  obtain ⟨c, e, bound⟩ : ∃ (c : Fin 5 → Prop) (e : Sym2 (Fin 5)),
      ∀ i j, G.Adj i j → (c i ↔ c j) → s(i,j) = e := by
    by_cases path : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
    · obtain ⟨v,a,b,ha,hb,hab⟩ := path
      obtain ⟨x,y,all⟩ := cover v a b ⟨ha.ne,hb.ne,hab⟩
      refine ⟨G.Adj v, s(x,y), fun i j hij same => ?_⟩
      have := tri v i j
      have := hij.symm
      have := hij.ne
      grind [Sym2.eq_iff, all i, all j]
    · refine ⟨fun i => ∃ j, G.Adj i j ∧ i < j, s(0,0), fun i j hij same => ?_⟩
      have := hij.symm
      have := hij.ne
      grind
  refine ⟨G ⊓ (⊤ : SimpleGraph Prop).comap c, inf_le_left, ?_, ?_⟩
  · simpa using (Coloring.mk c (fun h => h.2) : (G ⊓ _).Coloring Prop).colorable
  · apply card_le_one.mpr
    rintro ⟨i,j⟩ h ⟨k,l⟩ h'
    simp at h h'
    exact (bound i j h.1 (by grind)).trans (bound k l h'.1 (by grind)).symm
