import OMAStatements.S_arxiv_2304_13299
import Mathlib

open scoped BigOperators

namespace OMA.P_arxiv_2304_13299

open OMA.S_arxiv_2304_13299

variable {V : Type} [Fintype V] [DecidableEq V]

def pot (D : Clusters V) : ℕ := (D.map fun A => A.card ^ 2).sum

lemma pot_le (D : Clusters V) : pot D ≤ Multiset.card D * (Fintype.card V) ^ 2 := by
  unfold pot
  have h := Multiset.sum_le_card_nsmul (D.map fun A => A.card ^ 2) ((Fintype.card V) ^ 2)
    (by
      intro x hx
      obtain ⟨A, -, rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.pow_le_pow_left (Finset.card_le_univ A) 2)
  simpa [Multiset.card_map] using h

lemma cost_step (A B : Finset V) (R : Clusters V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : (A ∩ B).Nonempty) :
    clusterCost ((A ∪ B) ::ₘ (A ∩ B) ::ₘ R) ≤ clusterCost (A ::ₘ B ::ₘ R) := by
  unfold clusterCost
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons]
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := hA.card_pos
  have h3 := hB.card_pos
  have h4 := hAB.card_pos
  have h5 := (hA.mono (Finset.subset_union_left (s₂ := B))).card_pos
  have key : (A ∪ B).card - 1 + ((A ∩ B).card - 1) ≤ A.card - 1 + (B.card - 1) := by omega
  have := Nat.add_le_add_right key (Multiset.map (fun A => A.card - 1) R).sum
  simpa only [Nat.add_assoc] using this

lemma pot_step (A B : Finset V) (R : Clusters V) (h1 : ¬ A ⊆ B) (h2 : ¬ B ⊆ A) :
    pot (A ::ₘ B ::ₘ R) < pot ((A ∪ B) ::ₘ (A ∩ B) ::ₘ R) := by
  unfold pot
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have e1 := Finset.card_sdiff_add_card_inter A B
  have e2 := Finset.card_sdiff_add_card_inter B A
  have e3 := Finset.card_sdiff_add_card A B
  have hp : 0 < (A \ B).card := (Finset.sdiff_nonempty.mpr h1).card_pos
  have hq : 0 < (B \ A).card := (Finset.sdiff_nonempty.mpr h2).card_pos
  rw [Finset.inter_comm B A] at e2
  rw [← e3, ← e1, ← e2]
  set p := (A \ B).card
  set q := (B \ A).card
  set x := (A ∩ B).card
  have : 0 < p * q := Nat.mul_pos hp hq
  nlinarith

lemma cover_step (A B : Finset V) (R : Clusters V) (i j : V) :
    coverCount (A ::ₘ B ::ₘ R) i j ≤ coverCount ((A ∪ B) ::ₘ (A ∩ B) ::ₘ R) i j := by
  unfold coverCount
  simp only [Multiset.filter_cons]
  by_cases ha : i ∈ A ∧ j ∈ A <;> by_cases hb : i ∈ B ∧ j ∈ B <;>
  by_cases hu : i ∈ A ∪ B ∧ j ∈ A ∪ B <;> by_cases hi : i ∈ A ∩ B ∧ j ∈ A ∩ B <;>
  simp only [ha, hb, hu, hi, if_true, if_false, Multiset.card_cons, Multiset.zero_add] <;>
  simp_all [Finset.mem_union, Finset.mem_inter] <;> omega

lemma exists_laminar : ∀ k : ℕ, ∀ D : Clusters V, (∀ A ∈ D, A.Nonempty) →
    Multiset.card D * (Fintype.card V) ^ 2 - pot D ≤ k →
    ∃ D' : Clusters V, laminar D' ∧ (∀ A ∈ D', A.Nonempty) ∧
      clusterCost D' ≤ clusterCost D ∧ ∀ i j, coverCount D i j ≤ coverCount D' i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro D hne hk
  by_cases hl : laminar D
  · exact ⟨D, hl, hne, le_rfl, fun _ _ => le_rfl⟩
  · unfold laminar at hl
    push_neg at hl
    obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := hl
    have hne' : A ≠ B := by
      rintro rfl
      exact h1 (subset_refl _)
    have hBe : B ∈ D.erase A := Multiset.mem_erase_of_ne (Ne.symm hne') |>.mpr hB
    set R := (D.erase A).erase B
    have hD : D = A ::ₘ B ::ₘ R := by
      rw [Multiset.cons_erase hBe, Multiset.cons_erase hA]
    have hAB : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp h3
    set D' := (A ∪ B) ::ₘ (A ∩ B) ::ₘ R
    have hneD' : ∀ C ∈ D', C.Nonempty := by
      intro C hC
      simp only [D', Multiset.mem_cons] at hC
      rcases hC with rfl | rfl | hC
      · exact (hne A hA).mono Finset.subset_union_left
      · exact hAB
      · exact hne C (by rw [hD]; simp [hC])
    have hcard : Multiset.card D' = Multiset.card D := by
      rw [hD]; simp [D']
    have hpot : pot D < pot D' := by rw [hD]; exact pot_step A B R h1 h2
    have hbound := pot_le D'
    obtain ⟨E, hEl, hEne, hEc, hEcov⟩ :=
      ih (Multiset.card D' * (Fintype.card V) ^ 2 - pot D') (by rw [hcard] at hbound ⊢; omega)
        D' hneD' le_rfl
    refine ⟨E, hEl, hEne, ?_, ?_⟩
    · refine le_trans hEc ?_
      rw [hD]
      exact cost_step A B R (hne A hA) (hne B hB) hAB
    · intro i j
      refine le_trans ?_ (hEcov i j)
      rw [hD]
      exact cover_step A B R i j

lemma price_nonneg (m : ℕ) (a : V → ℕ) (D : Clusters V) : 0 ≤ price m a D := by
  unfold price
  positivity

lemma price_mono (m : ℕ) (a : V → ℕ) (D D' : Clusters V) (h : clusterCost D' ≤ clusterCost D) :
    price m a D' ≤ price m a D := by
  unfold price
  gcongr

theorem solution_main : type_of% @OMA.S_arxiv_2304_13299.main := by
  intro V _ _ G
  unfold logCanonicalThreshold packingOptimum
  have hbddA : BddBelow {s | ∃ (m : ℕ) (a : V → ℕ) (D : Clusters V),
      0 < m ∧ Covers G m a D ∧ s = price m a D} := by
    refine ⟨0, ?_⟩
    rintro s ⟨m, a, D, -, -, rfl⟩
    exact price_nonneg m a D
  have hbddL : BddBelow {s | ∃ (m : ℕ) (a : V → ℕ) (D : Clusters V),
      0 < m ∧ Covers G m a D ∧ laminar D ∧ s = price m a D} := by
    refine ⟨0, ?_⟩
    rintro s ⟨m, a, D, -, -, -, rfl⟩
    exact price_nonneg m a D
  have hcov0 : Covers G 1 (fun _ => 1) (0 : Clusters V) := by
    refine ⟨by simp, ?_⟩
    intro i j _
    show 1 ≤ 1 + 1 + _
    omega
  have hlam0 : laminar (0 : Clusters V) := by
    intro A hA
    simp at hA
  apply le_antisymm
  · refine le_csInf ⟨price 1 (fun _ => 1) (0 : Clusters V), 1, fun _ => 1, 0, Nat.one_pos, hcov0, rfl⟩ ?_
    rintro s ⟨m, a, D, hm, ⟨hne, hc⟩, rfl⟩
    obtain ⟨D', hl, hne', hcost, hcover⟩ :=
      exists_laminar _ D hne le_rfl
    have hC' : Covers G m a D' := ⟨hne', fun i j hij => le_trans (hc i j hij)
      (Nat.add_le_add_left (hcover i j) _)⟩
    exact le_trans (csInf_le hbddL ⟨m, a, D', hm, hC', hl, rfl⟩) (price_mono m a D D' hcost)
  · refine csInf_le_csInf hbddA ⟨price 1 (fun _ => 1) (0 : Clusters V), 1, fun _ => 1, 0, Nat.one_pos, hcov0, hlam0, rfl⟩ ?_
    rintro s ⟨m, a, D, hm, hc, -, rfl⟩
    exact ⟨m, a, D, hm, hc, rfl⟩

end OMA.P_arxiv_2304_13299

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main :=
  OMA.P_arxiv_2304_13299.solution_main
