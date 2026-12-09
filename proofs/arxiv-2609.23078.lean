import OMAStatements.S_arxiv_2609_23078
import Mathlib

namespace OMA.P_arxiv_2609_23078

open OMA.S_arxiv_2609_23078

theorem low_univ {B I : Type*} (string : I → B → Set B) (head : I → B → B) (lowest : B)
    (reachable : ∀ x, Relation.ReflTransGen
      (fun u v => ∃ i b, u ∈ string i b ∧ u ≠ head i b ∧ v ∈ string i b) lowest x)
    (A : Set B) (hA : Extremal string head A) (hl : lowest ∈ A) : A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hr := reachable x
  induction hr with
  | refl => exact hl
  | @tail u v _ hstep ih =>
    obtain ⟨i, b, hu, hne, hv⟩ := hstep
    have hmem : u ∈ string i b ∩ A := ⟨hu, ih⟩
    rcases hA i b with h | h | h
    · rw [h] at hmem
      simp at hmem
    · have hv' : v ∈ string i b ∩ A := by rw [h]; exact hv
      exact hv'.2
    · rw [h] at hmem
      exact absurd (Set.mem_singleton_iff.mp hmem) hne

theorem solution_main : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  let M : Set B := {x | ∃ A, (Extremal string head A ∧ A ≠ Set.univ) ∧ x ∈ A}
  have hMext : Extremal string head M := by
    intro i b
    by_cases h1 : ∃ A, (Extremal string head A ∧ A ≠ Set.univ) ∧ string i b ∩ A = string i b
    · obtain ⟨A, hA, hAs⟩ := h1
      right; left
      apply Set.Subset.antisymm Set.inter_subset_left
      intro x hx
      have hx' : x ∈ string i b ∩ A := by rw [hAs]; exact hx
      exact ⟨hx, A, hA, hx'.2⟩
    · by_cases h2 : ∃ A, (Extremal string head A ∧ A ≠ Set.univ) ∧ (string i b ∩ A).Nonempty
      · obtain ⟨A, hA, hAn⟩ := h2
        have hAh : string i b ∩ A = {head i b} := by
          rcases hA.1 i b with h | h | h
          · rw [h] at hAn; exact absurd hAn Set.not_nonempty_empty
          · exact absurd ⟨A, hA, h⟩ h1
          · exact h
        right; right
        apply Set.Subset.antisymm
        · rintro x ⟨hx, A', hA', hxA'⟩
          have hm : x ∈ string i b ∩ A' := ⟨hx, hxA'⟩
          rcases hA'.1 i b with h | h | h
          · rw [h] at hm
            simp at hm
          · exact absurd ⟨A', hA', h⟩ h1
          · rw [h] at hm
            exact hm
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          have hh : head i b ∈ string i b ∩ A := by rw [hAh]; rfl
          exact ⟨head_mem i b, A, hA, hh.2⟩
      · left
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, A, hA, hxA⟩
        exact h2 ⟨A, hA, x, hx, hxA⟩
  have hlow : lowest ∉ M := by
    rintro ⟨A, ⟨hAe, hAne⟩, hl⟩
    exact hAne (low_univ string head lowest reachable A hAe hl)
  have hMne : M ≠ Set.univ := fun h => hlow (h ▸ Set.mem_univ _)
  have hG : IsGreatest {A : Set B | Extremal string head A ∧ A ≠ Set.univ} M :=
    ⟨⟨hMext, hMne⟩, fun A hA x hx => ⟨A, hA, hx⟩⟩
  exact ⟨M, hG, fun A hA => hA.unique hG⟩

end OMA.P_arxiv_2609_23078

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main :=
  OMA.P_arxiv_2609_23078.solution_main
