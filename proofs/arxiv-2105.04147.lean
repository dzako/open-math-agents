import OMAStatements.S_arxiv_2105_04147
import Mathlib

namespace OMA.P_arxiv_2105_04147

open OMA.S_arxiv_2105_04147

open Classical in
theorem pw_succ (l : ℕ) (F : ℕ → Letter × Letter) (j : ℕ) :
    partialWeights l F (j + 1) =
      (addBit true (if sameClass (F j).1 (F j).2 then (partialWeights l F j).2.1 ∪
          (partialWeights l F j).2.2 else (partialWeights l F j).1),
        addBit false (if sameClass (F (j + 1)).1 (F j).1 then (partialWeights l F j).2.1
          else (partialWeights l F j).2.2 ∪ (partialWeights l F j).1),
        addBit false (if sameClass (F (j + 1)).2 (F j).2 then (partialWeights l F j).2.2
          else (partialWeights l F j).2.1 ∪ (partialWeights l F j).1)) := by
  rfl

theorem disj_tf (s t : Set (List Bool)) : Disjoint (addBit false s) (addBit true t) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, -, rfl⟩ ⟨b, -, hb⟩
  simp at hb

theorem inv (l : ℕ) (F : ℕ → Letter × Letter) : ∀ i : ℕ,
    Disjoint (partialWeights l F i).2.1 (partialWeights l F i).1 ∧
    Disjoint (partialWeights l F i).2.2 (partialWeights l F i).1 ∧
    ((partialWeights l F i).2.1 ⊆ (partialWeights l F i).2.2 ∨
      (partialWeights l F i).2.2 ⊆ (partialWeights l F i).2.1) := by
  intro i
  induction i with
  | zero =>
    have h0 : partialWeights l F 0 =
      (if l = 1 ∧ ((F 0).1 = .A ∨ (F 0).1 = .B ∨ (F 0).2 = .A ∨ (F 0).2 = .B)
        then ∅ else {[true]},
        if (F 0).1 = .O then ∅ else {[false]},
        if (F 0).2 = .O then ∅ else {[false]}) := by
      unfold partialWeights
      rfl
    rw [h0]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
  | succ j ih =>
    rw [pw_succ]
    dsimp only
    obtain ⟨-, -, hn⟩ := ih
    refine ⟨disj_tf _ _, disj_tf _ _, ?_⟩
    unfold addBit
    split_ifs
    · rcases hn with h | h
      · exact Or.inl (Set.image_mono h)
      · exact Or.inr (Set.image_mono h)
    · exact Or.inl (Set.image_mono Set.subset_union_left)
    · exact Or.inr (Set.image_mono Set.subset_union_left)
    · rcases hn with h | h
      · exact Or.inr (Set.image_mono (Set.union_subset_union_left _ h))
      · exact Or.inl (Set.image_mono (Set.union_subset_union_left _ h))

theorem solution_main : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro l F _ i _
  have h := inv l F i
  revert h
  generalize partialWeights l F i = p
  rcases p with ⟨bb, ab, ba⟩
  exact id

end OMA.P_arxiv_2105_04147

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main :=
  OMA.P_arxiv_2105_04147.solution_main
