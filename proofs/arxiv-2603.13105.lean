import OMAStatements.S_arxiv_2603_13105
import Mathlib

open scoped BigOperators Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  intro V _ r free hr remaining
  classical
  unfold OMA.S_arxiv_2603_13105.removalCoeff
  have hsum : ∀ d : V →₀ ℕ, d.sum (fun _ m => m) = ∑ v, d v := fun d =>
    Finsupp.sum_fintype _ _ (by simp)
  by_cases hle : remaining ≤ free
  · rw [if_pos hle]
    convert MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (free - remaining) r using 1
    by_cases h0 : remaining = 0
    · subst h0
      simp only [tsub_zero, if_true, hsum, ← hr]
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
      simp [hr]
    · have hne : ¬ (∑ v, (free - remaining) v = r) := by
        intro heq
        obtain ⟨w, hw⟩ : ∃ w, remaining w ≠ 0 := by
          by_contra hc
          simp only [not_exists, not_not] at hc
          exact h0 (Finsupp.ext hc)
        have hlt : ∑ v, (free - remaining) v < ∑ v, free v := by
          apply Finset.sum_lt_sum
          · intro v _; simp
          · refine ⟨w, Finset.mem_univ _, ?_⟩
            have := hle w
            simp only [Finsupp.coe_tsub, Pi.sub_apply]
            omega
        omega
      rw [if_neg h0, hsum, if_neg hne]
      rfl
  · rw [if_neg hle]
    have h0 : remaining ≠ 0 := by
      rintro rfl; exact hle bot_le
    rw [if_neg h0]
