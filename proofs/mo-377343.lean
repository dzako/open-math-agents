import OMAStatements.S_mo_377343
import Mathlib

namespace OMA.S_mo_377343

private lemma part1 {n : ℕ} (c x : Fin n → ℚ)
    (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hsum : ∑ i, c i * x i = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i) :
    (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0) := by
  let g : Fin n → ℚ := fun i => if 0 < c i then c i else 0
  have hg_sum : ∑ i, g i = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i := by
    simp [g, Finset.sum_filter]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), c i * x i ≤ g i := by
    intro i _
    rcases hx i with h0 | h1
    · rw [h0, mul_zero]; dsimp only [g]; split_ifs with hc
      · exact hc.le
      · exact le_rfl
    · rw [h1, mul_one]; dsimp only [g]; split_ifs with hc
      · exact le_rfl
      · exact le_of_not_gt hc
  have heq : ∀ i, c i * x i = g i := by
    intro i
    by_contra hne
    have hlt : c i * x i < g i := lt_of_le_of_ne (hle i (Finset.mem_univ i)) hne
    have hsum_lt : ∑ j : Fin n, c j * x j < ∑ j : Fin n, g j :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hlt⟩
    rw [hg_sum] at hsum_lt
    exact (ne_of_lt hsum_lt) hsum
  constructor
  · intro i hci
    have hi := heq i
    simp only [g, if_pos hci] at hi
    rcases hx i with h0 | h1
    · rw [h0, mul_zero] at hi; linarith
    · exact h1
  · intro i hci
    have hi := heq i
    have hnot : ¬ (0 < c i) := not_lt.mpr hci.le
    simp only [g, if_neg hnot] at hi
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hi; linarith

private lemma solution_aux : ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ),
    (∀ i, x i = 0 ∨ x i = 1) → ∑ i, c i * x i = r →
    (r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i →
      (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0)) ∧
    (r = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i →
      (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0)) ∧
    (r = 0 → (∀ i, 0 ≤ c i) → ∀ i, 0 < c i → x i = 0) ∧
    (r = 0 → (∀ i, c i ≤ 0) → ∀ i, c i < 0 → x i = 0) := by
  intro n c x r hx hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    exact part1 c x hx (hsum.trans hr)
  · intro hr
    have hneg : ∑ i, (-c i) * x i = ∑ i ∈ Finset.univ.filter (fun i => 0 < -c i), (-c i) := by
      have h1 : ∑ i, (-c i) * x i = -∑ i, c i * x i := by simp [Finset.sum_neg_distrib]
      rw [h1, hsum, hr, ← Finset.sum_neg_distrib]
      congr 1; ext i; simp
    have h := part1 (fun i => -c i) x hx hneg
    exact ⟨fun i hci => h.1 i (neg_pos.mpr hci), fun i hci => h.2 i (neg_lt_zero.mpr hci)⟩
  · intro hr hnonneg i hci
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℚ) ≤ c j * x j := by
      intro j _
      rcases hx j with h0 | h1
      · rw [h0, mul_zero]
      · rw [h1, mul_one]; exact hnonneg j
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), c j * x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hle).mp (hsum.trans hr)
    have hi := hzero i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hi; linarith
  · intro hr hnonpos i hci
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℚ) ≤ (-c j) * x j := by
      intro j _
      rcases hx j with h0 | h1
      · rw [h0, mul_zero]
      · rw [h1, mul_one]; exact neg_nonneg.mpr (hnonpos j)
    have hsum_neg : ∑ j, (-c j) * x j = 0 := by
      simp [Finset.sum_neg_distrib, hsum, hr]
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), (-c j) * x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum_neg
    have hi := hzero i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hi; linarith

end OMA.S_mo_377343

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := OMA.S_mo_377343.solution_aux
