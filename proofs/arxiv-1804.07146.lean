import OMAStatements.S_arxiv_1804_07146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  let f : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹)
  let h : Sym (Fin k ⊕ Fin k) ℓ → G := fun s => ((s : Multiset _).map f).prod
  have hsub : OMA.S_arxiv_1804_07146.wordProducts g ℓ ⊆ Finset.univ.image h := by
    intro x hx
    unfold OMA.S_arxiv_1804_07146.wordProducts at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨w, rfl⟩ := hx
    refine ⟨⟨Multiset.map w Finset.univ.val, by simp⟩, ?_⟩
    show (Multiset.map f (Multiset.map w Finset.univ.val)).prod = _
    rw [Multiset.map_map]
    rfl
  calc (OMA.S_arxiv_1804_07146.wordProducts g ℓ).card
      ≤ (Finset.univ.image h).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).card := Finset.card_image_le
    _ = (2 * k + ℓ - 1).choose ℓ := by
      rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Nat.multichoose_eq,
        Fintype.card_sum, Fintype.card_fin, two_mul]
