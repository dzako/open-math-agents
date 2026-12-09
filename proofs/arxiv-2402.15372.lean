import OMAStatements.S_arxiv_2402_15372
import Mathlib

/-!
# The weight criterion for a quasi-stable clique configuration

For `M = n + d + 1 > 0` and an antitone `u : Fin n → ℤ` whose values span at most `M`,
the sum of the Euclidean quotients `u i / M` vanishes exactly when every `u i` lies in
`[0, M - 1]`.
-/

namespace Arxiv240215372

lemma ediv_eq_zero_iff {a M : ℤ} (hM : 0 < M) : a / M = 0 ↔ 0 ≤ a ∧ a < M := by
  have hdecomp : M * (a / M) + a % M = a := by
    rw [Int.emod_def]
    ring
  constructor
  · intro h
    rw [h, mul_zero, zero_add] at hdecomp
    constructor
    · rw [← hdecomp]
      exact Int.emod_nonneg a hM.ne'
    · rw [← hdecomp]
      exact Int.emod_lt_of_pos a hM
  · rintro ⟨h0, h1⟩
    exact Int.ediv_eq_zero_of_lt h0 h1

lemma le_of_ediv_pos {a M : ℤ} (hM : 0 < M) (h : 0 < a / M) : M ≤ a := by
  have hdecomp : M * (a / M) + a % M = a := by
    rw [Int.emod_def]
    ring
  have h1 : 1 ≤ a / M := h
  have h2 : 0 ≤ a % M := Int.emod_nonneg a hM.ne'
  nlinarith

lemma lt_of_ediv_neg {a M : ℤ} (hM : 0 < M) (h : a / M < 0) : a < 0 := by
  have hdecomp : M * (a / M) + a % M = a := by
    rw [Int.emod_def]
    ring
  have h1 : a / M ≤ -1 := by omega
  have h2 : a % M < M := Int.emod_lt_of_pos a hM
  nlinarith

end Arxiv240215372

open Arxiv240215372 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hanti hspread
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
  have hM : (0 : ℤ) < (n : ℤ) + d + 1 := by linarith
  rw [OMA.S_arxiv_2402_15372.cliqueWeight]
  constructor
  · intro h
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact (ediv_eq_zero_iff hM).mpr ⟨(h i).1, by linarith [(h i).2]⟩
  · intro hsum i
    by_contra hbad
    rw [not_and_or, not_le, not_le] at hbad
    have hne : u i / ((n : ℤ) + d + 1) ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := (ediv_eq_zero_iff hM).mp h0
      rcases hbad with h3 | h3 <;> linarith
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j => u j / ((n : ℤ) + d + 1)) (Finset.mem_univ i)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hex : ∃ j, 0 < u j / ((n : ℤ) + d + 1) := by
        by_contra hcon
        push_neg at hcon
        have hrest : ∑ j ∈ Finset.univ.erase i, u j / ((n : ℤ) + d + 1) ≤ 0 :=
          Finset.sum_nonpos (fun j _ => hcon j)
        linarith
      obtain ⟨j, hj⟩ := hex
      have hjM : (n : ℤ) + d + 1 ≤ u j := le_of_ediv_pos hM hj
      have hi0 : u i < 0 := lt_of_ediv_neg hM hneg
      have hsp := hspread j i
      linarith
    · have hex : ∃ j, u j / ((n : ℤ) + d + 1) < 0 := by
        by_contra hcon
        push_neg at hcon
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, u j / ((n : ℤ) + d + 1) :=
          Finset.sum_nonneg (fun j _ => hcon j)
        linarith
      obtain ⟨j, hj⟩ := hex
      have hiM : (n : ℤ) + d + 1 ≤ u i := le_of_ediv_pos hM hpos
      have hj0 : u j < 0 := lt_of_ediv_neg hM hj
      have hsp := hspread i j
      linarith
