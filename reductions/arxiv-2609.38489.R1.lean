import OMAStatements.S_arxiv_2609_38489

/-!
Use Karpelevitch's first-test decomposition, arXiv:2609.38489,
Sections 3.3 and 3.4. The known positive construction and the earlier
ten-test obstruction are separated from the new bipartite cases.
-/

namespace OMA.R_arxiv_2609_38489_R1

open Finset OMA.S_arxiv_2609_38489

/-- Pull a decision tree back to any smaller graph embedded in its candidate graph. -/
def H1 : Prop :=
  ∀ (m n k : ℕ) (f : Fin m ↪ Fin n) (U : Finset (Finset (Fin m))) (V : Finset (Finset (Fin n))),
    (∀ p ∈ U, p.map f ∈ V) → searchable n k V → searchable m k U

/-- The positive witness from Karpelevitch, Proposition 3.4. -/
def H2 : Prop :=
  searchable 328 11 ((univ : Finset (Fin 328)).powersetCard 2)

/-- The ten-test obstruction from Karpelevitch, Theorem 3.1. -/
def H3 : Prop :=
  ¬searchable 193 10 ((univ : Finset (Fin 193)).powersetCard 2)

/-- The mixed outcomes of the remaining possible first cuts. -/
def H4 : Prop :=
  ∀ t : Finset (Fin 329), 137 ≤ t.card → t.card ≤ 192 →
    ¬searchable 329 10 (((univ : Finset (Fin 329)).powersetCard 2).filter
      (fun p => (p ∩ t).card = 1))

private theorem intoSet (s : Finset (Fin 329)) (h : 193 ≤ s.card) :
    ∃ f : Fin 193 ↪ Fin 329, ∀ p : Finset (Fin 193), p.map f ⊆ s := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 193) ≤ Fintype.card s by simpa using h)
  let f : Fin 193 ↪ Fin 329 := g.trans (Function.Embedding.subtype _)
  refine ⟨f, fun p x hx => ?_⟩
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact (g y).property

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2609_38489.main := by
  intro pull yes no mixed
  refine ⟨yes, ?_⟩
  intro n hn
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 329) ≤ Fintype.card (Fin n) by simp; omega)
  have bad := pull 329 n 11 f ((univ : Finset (Fin 329)).powersetCard 2) _
    (by
      intro p hp
      exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hp).2⟩) hn
  rw [searchable] at bad
  obtain ⟨t,child⟩ := bad
  have large : t.card ≤ 192 := by
    by_contra! g
    obtain ⟨i,hi⟩ := intoSet t g
    apply no
    refine pull _ _ _ i _ _ ?_ (child 2)
    intro p hp
    have e : (p.map i).card = 2 := by rw [card_map]; exact (mem_powersetCard.mp hp).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e⟩,by rw [inter_eq_left.mpr (hi p)]; exact e⟩
  have small : 137 ≤ t.card := by
    by_contra! g
    obtain ⟨i,hi⟩ := intoSet tᶜ (by rw [card_compl,Fintype.card_fin]; omega)
    apply no
    refine pull _ _ _ i _ _ ?_ (child 0)
    intro p hp
    have e : (p.map i).card = 2 := by rw [card_map]; exact (mem_powersetCard.mp hp).2
    have z : p.map i ∩ t = ∅ := by
      ext x
      simp only [mem_inter,notMem_empty,iff_false]
      exact fun q => mem_compl.mp (hi p q.1) q.2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e⟩,by rw [z]; rfl⟩
  exact mixed t small large (child 1)

end OMA.R_arxiv_2609_38489_R1
