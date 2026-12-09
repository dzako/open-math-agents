import OMAStatements.S_mo_466169
import Mathlib

namespace MO466169
open OMA.S_mo_466169

theorem edge_out {n : ℕ} (S : Finset (Finset (Fin n))) (u v : Finset (Fin n)) (hu : u ∈ S) (hv : v ∈ S)
    (he : dirEdge u v) : 1 ≤ maxOutDeg S ∧ 1 ≤ maxInDeg S := by
  constructor
  · have h1 : 0 < outDeg S u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, he⟩⟩
    exact le_trans h1 (Finset.le_sup (f := outDeg S) hu)
  · have h1 : 0 < inDeg S v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, he⟩⟩
    exact le_trans h1 (Finset.le_sup (f := inDeg S) hv)

def tog {n : ℕ} (z : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if z ∈ A then A.erase z else insert z A

theorem tog_tog {n : ℕ} (z : Fin n) (A : Finset (Fin n)) : tog z (tog z A) = A := by
  unfold tog
  by_cases h : z ∈ A
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem tog_card {n : ℕ} (z : Fin n) (A : Finset (Fin n)) :
    (tog z A).card % 2 ≠ A.card % 2 := by
  unfold tog
  by_cases h : z ∈ A
  · rw [if_pos h, Finset.card_erase_of_mem h]
    have := Finset.card_pos.2 ⟨z, h⟩
    omega
  · rw [if_neg h, Finset.card_insert_of_notMem h]
    omega

theorem parity_card (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)).card = 2 ^ (n - 1) := by
  set z : Fin n := ⟨0, hn⟩
  have hbij : (Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)).card =
      (Finset.univ.filter (fun A : Finset (Fin n) => ¬ (A.card % 2 ≠ n % 2))).card := by
    apply Finset.card_nbij' (tog z) (tog z)
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      have := tog_card z A
      omega
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      have := tog_card z A
      omega
    · intro A _
      exact tog_tog z A
    · intro A _
      exact tog_tog z A
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

end MO466169

open MO466169 OMA.S_mo_466169 in
theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n hn
  set z : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_⟩
  · intro S hS
    have ht : ((Finset.univ : Finset (Fin n)).erase z).powerset.card = 2 ^ (n - 1) := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨A, hA, B, hB, hAB, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := S) (t := ((Finset.univ : Finset (Fin n)).erase z).powerset) (f := fun A => A.erase z)
      (by rw [ht]; exact hS)
      (fun a _ => Finset.mem_powerset.2 (Finset.erase_subset_erase z (Finset.subset_univ a)))
    try simp only at heq
    have key : ∃ u ∈ S, ∃ v ∈ S, dirEdge u v := by
      by_cases hzA : z ∈ A
      · have hzB : z ∉ B := by
          intro hzB
          apply hAB
          rw [← Finset.insert_erase hzA, ← Finset.insert_erase hzB, heq]
        refine ⟨B, hB, A, hA, z, hzB, ?_⟩
        rw [← Finset.insert_erase hzA, heq, Finset.erase_eq_of_notMem hzB]
      · have hzB : z ∈ B := by
          by_contra hzB
          apply hAB
          rw [← Finset.erase_eq_of_notMem hzA, heq, Finset.erase_eq_of_notMem hzB]
        refine ⟨A, hA, B, hB, z, hzA, ?_⟩
        rw [← Finset.insert_erase hzB, ← heq, Finset.erase_eq_of_notMem hzA]
    obtain ⟨u, hu, v, hv, he⟩ := key
    obtain ⟨h1, h2⟩ := edge_out S u v hu hv he
    exact le_min h2 h1
  · set S := insert Finset.univ
      (Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)) with hSdef
    have hnot : (Finset.univ : Finset (Fin n)) ∉
        Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2) := by
      simp
    refine ⟨S, ?_, ?_⟩
    · rw [hSdef, Finset.card_insert_of_notMem hnot, parity_card n hn]
    · have hu0 : (Finset.univ : Finset (Fin n)).erase z ∈ S := by
        rw [hSdef]
        apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
        omega
      have hun : (Finset.univ : Finset (Fin n)) ∈ S := by rw [hSdef]; exact Finset.mem_insert_self _ _
      have he : dirEdge ((Finset.univ : Finset (Fin n)).erase z) Finset.univ :=
        ⟨z, Finset.notMem_erase z _, (Finset.insert_erase (Finset.mem_univ z)).symm⟩
      obtain ⟨h1, h2⟩ := edge_out S _ _ hu0 hun he
      have hle : maxOutDeg S ≤ 1 := by
        apply Finset.sup_le
        intro v hv
        have hsub : S.filter (fun w => dirEdge v w) ⊆ {Finset.univ} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hwS, i, hi, rfl⟩ := hw
          rw [Finset.mem_singleton]
          by_contra hne
          rw [hSdef, Finset.mem_insert] at hwS hv
          rcases hwS with hw1 | hw1
          · exact hne hw1
          rcases hv with hv1 | hv1
          · exact hi (hv1 ▸ Finset.mem_univ i)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hv1
          rw [Finset.card_insert_of_notMem hi] at hw1
          omega
        calc outDeg S v = (S.filter (fun w => dirEdge v w)).card := rfl
          _ ≤ ({Finset.univ} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
      exact le_antisymm (le_trans (min_le_right _ _) hle) (le_min h2 h1)
