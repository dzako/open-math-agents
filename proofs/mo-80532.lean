import OMAStatements.S_mo_80532
import Mathlib

open OMA.S_mo_80532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80532.main) := by
  intro h
  have hA : ∀ e ∈ ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)),
      e.1 ≠ e.2 ∧ e.swap ∉ ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) := by decide
  obtain ⟨-, -, h3⟩ := h 3 {(0,1),(1,2)} hA
  obtain ⟨t, ht⟩ := ((h3 2).1).2 ⟨{0,2}, by decide, by decide⟩
  have hoff : (∑ v : Fin 3, out ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) v - 1) = 1 := by decide
  have hG : gadget ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) =
      {(.inl 0, .inl 1), (.inl 1, .inl 2), (.inl 2, .inr (2, none))} := by decide
  rw [hoff, hG] at ht
  unfold cut at ht
  by_cases h1 : (Sum.inl 1 : LeafVertex 3) ∈ t
  · have hsub : ({(.inl 0, .inl 1), (.inl 1, .inl 2), (.inl 2, .inr (2, none))} :
        Finset (LeafVertex 3 × LeafVertex 3)).filter (fun e => e.1 ∈ t ∧ e.2 ∉ t) ⊆
        {(.inl 1, .inl 2), (.inl 2, .inr (2, none))} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨rfl | rfl | rfl, h2⟩
      · exact absurd h1 h2.2
      · exact Or.inl rfl
      · exact Or.inr rfl
    have := Finset.card_le_card hsub
    have h2 : ({(.inl 1, .inl 2), (.inl 2, .inr (2, none))} :
        Finset (LeafVertex 3 × LeafVertex 3)).card = 2 := by decide
    omega
  · have hsub : ({(.inl 0, .inl 1), (.inl 1, .inl 2), (.inl 2, .inr (2, none))} :
        Finset (LeafVertex 3 × LeafVertex 3)).filter (fun e => e.1 ∈ t ∧ e.2 ∉ t) ⊆
        {(.inl 0, .inl 1), (.inl 2, .inr (2, none))} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨rfl | rfl | rfl, h2⟩
      · exact Or.inl rfl
      · exact absurd h2.1 h1
      · exact Or.inr rfl
    have := Finset.card_le_card hsub
    have h2 : ({(.inl 0, .inl 1), (.inl 2, .inr (2, none))} :
        Finset (LeafVertex 3 × LeafVertex 3)).card = 2 := by decide
    omega
