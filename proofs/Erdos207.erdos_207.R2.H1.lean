import OMAReductions.R_Erdos207_erdos_207_R2
import Mathlib

/-!
Two distinct blocks cannot contain the same pair. In particular any
two blocks span at least five vertices and a third adds at least one.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos207_erdos_207_R2.H1 := by
  intro n H hH E hE hlo hhi
  have linear (A B : Finset (Fin n)) (ha : A ∈ H) (hb : B ∈ H) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    by_contra! h
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show 2 ≤ (A ∩ B).card by omega)
    obtain ⟨_,_,hu⟩ := hH.2 S hc
    exact hne ((hu A ⟨ha,hs.trans inter_subset_left⟩).trans
      (hu B ⟨hb,hs.trans inter_subset_right⟩).symm)
  have pair (A B : Finset (Fin n)) (ha : A ∈ H) (hb : B ∈ H) (hne : A ≠ B) :
      5 ≤ (A ∪ B).card := by
    have := linear A B ha hb hne
    have := hH.1 A ha
    have := hH.1 B hb
    have := card_union_add_card_inter A B
    omega
  rcases (show E.card = 2 ∨ E.card = 3 by omega) with he|he
  · rw [he]
    obtain ⟨A,B,hne,rfl⟩ := card_eq_two.mp he
    simpa using pair A B (hE (by simp)) (hE (by simp)) hne
  · rw [he]
    obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := card_eq_three.mp he
    have ha := hE (show A ∈ ({A,B,C} : Finset _) by simp)
    have hb := hE (show B ∈ ({A,B,C} : Finset _) by simp)
    have hc := hE (show C ∈ ({A,B,C} : Finset _) by simp)
    have hi : (A ∩ (B ∪ C)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add (linear A B ha hb hab)
        (linear A C ha hc hac))
    have hh := pair B C hb hc hbc
    have ht := card_union_add_card_inter A (B ∪ C)
    have hu := hH.1 A ha
    have hm : 6 ≤ (A ∪ (B ∪ C)).card := by omega
    simpa using hm
