import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1
import Mathlib

/-! Take `δ = 1/(k+1)`. For `S = {0, 2}`: `∏_{a ∈ S} (n + a) = n (n + 2)`, and the image of `S` mod a
prime `p` has one element for `p = 2` and two otherwise, so the weights and the singular series agree
with the hypothesis. All summands are nonnegative (`log n ≥ 0` for `n ≥ 1`, squared weights), so the
sum over all `n ∈ (N, 2N]` dominates the sum over odd `n`. The hypothesis gives such `N ≥ M` for every
`M`, which is the `∃ᶠ` statement. -/

namespace TwinR1H2R1H1

theorem card_image_mod (p : Nat.Primes) :
    ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) =
      if (p : ℕ) = 2 then 1 else 2 := by
  have hp2 := p.2.two_le
  by_cases h : (p : ℕ) = 2
  · rw [if_pos h, h]
    norm_num
  · rw [if_neg h]
    have h3 : 2 < (p : ℕ) := lt_of_le_of_ne hp2 (Ne.symm h)
    have e : ({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ)) = {0, 2} := by
      rw [Finset.image_insert, Finset.image_singleton, Nat.zero_mod, Nat.mod_eq_of_lt h3]
    rw [e]
    norm_num

end TwinR1H2R1H1

open Filter Finset Real TwinR1H2R1H1 in
open scoped ArithmeticFunction.Moebius in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H1 := by
  rintro ⟨r, hr0, hr4, l, k, hl, hmain⟩
  refine ⟨r, hr0, hr4, l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only at hmain ⊢
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hineq⟩ := hmain M
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  have hS2 : (∏' p : Nat.Primes,
      (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
        (1 - 1 / (p : ℝ)) ^ 2) =
      ∏' p : Nat.Primes,
        (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
    apply tprod_congr
    intro p
    rw [card_image_mod p]
  have hprod : ∀ n : ℕ, ∏ a ∈ ({0, 2} : Finset ℕ), (n + a) = n * (n + 2) := by
    intro n
    rw [Finset.prod_pair (by norm_num)]
    simp
  simp only [hprod, hS2]
  refine le_trans hineq ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n hn _
  rw [Finset.mem_Ioc] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : 0 ≤ (if n.Prime then Real.log (n : ℝ) else 0) := by
    split_ifs
    · exact Real.log_nonneg hn1
    · exact le_refl 0
  have h2 : 0 ≤ (if (n + 2).Prime then Real.log ((n + 2 : ℕ) : ℝ) else 0) := by
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
    · exact le_refl 0
  positivity
