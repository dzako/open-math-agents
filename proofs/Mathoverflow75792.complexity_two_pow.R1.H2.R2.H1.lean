import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

-- Step Mathoverflow75792.complexity_two_pow.R1.H2.R2.H1: hypothesis H1 of reduction
-- Mathoverflow75792.complexity_two_pow.R1.H2.R2 (reductions/Mathoverflow75792.complexity_two_pow.R1.H2.R2.lean)
-- Definitions from FormalConjectures/Mathoverflow/75792.lean (lefttosolve main).

/-! The odd number one below a power of two is reachable in at most `2·2^j + j` ones.

Method: **Fermat factorization**, as announced in the reduction's docstring. Each Fermat number
`F_i = 2^(2^i) + 1` is reachable in `2^(i+1) + 1` ones (`F_0 = 3 = 1+1+1`, and `F_{i+1}` is
`(2^(2^i))^2 + 1`, squaring costs twice the exponent `2^(i+1)`), and the classical identity
`2^(2^j) - 1 = ∏_{i<j} (2^(2^i) + 1)` multiplies the `j` factors, whose costs add up to
`∑_{i<j} (2^(i+1) + 1) = 2^(j+1) - 2 + j ≤ 2·2^j + j`.

Note (this replaces an earlier, incorrect route): the "binary method" bound `2k-1` for `2^k - 1`
is FALSE in this cost model, where doubling `x` costs `‖x‖` again (`Reachable.mul`). E.g.
`‖7‖ = 6 > 2·3-1 = 5`. Only the dyadic exponents `k = 2^j`, where the Fermat product applies,
have the required bound. -/

open Mathoverflow75792

/-- Fermat numbers: `2 ^ (2 ^ j) + 1` is reachable in `2 ^ (j + 1) + 1` ones. -/
theorem reach_fermat (j : ℕ) : Reachable (2 ^ (2 ^ j) + 1) (2 ^ (j + 1) + 1) := by
  induction j with
  | zero => simpa using Reachable.self 3 (by decide)
  | succ j ih =>
      -- `2^(2^(j+1)) = (2^(2^j))^2`, so squaring the lower Fermat power and adding one works.
      have hsq : 2 ^ (2 ^ (j + 1)) = 2 ^ (2 ^ j) * 2 ^ (2 ^ j) := by
        rw [show 2 ^ (j + 1) = 2 ^ j * 2 from by rw [pow_succ]]
        rw [pow_mul, pow_two]
      have hbase : Reachable (2 ^ (2 ^ j)) (2 * 2 ^ j) :=
        Reachable.pow 2 (2 ^ j) (by decide) (Nat.two_pow_pos j)
      have hmul : Reachable (2 ^ (2 ^ j) * 2 ^ (2 ^ j)) (2 * 2 ^ j + 2 * 2 ^ j) :=
        hbase.mul hbase
      have hadd := hmul.add Reachable.one
      have hcost : 2 * 2 ^ j + 2 * 2 ^ j + 1 = 2 ^ (j + 1 + 1) + 1 := by
        rw [pow_succ, pow_succ]
        ring
      rw [← hsq, hcost] at hadd
      exact hadd

/-- The Fermat product identity `(2^(2^j) - 1)·(2^(2^j) + 1) = 2^(2^(j+1)) - 1`. -/
theorem fermat_step (j : ℕ) :
    (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) = 2 ^ (2 ^ (j + 1)) - 1 := by
  have hsq : 2 ^ (2 ^ (j + 1)) = 2 ^ (2 ^ j) * 2 ^ (2 ^ j) := by
    rw [show 2 ^ (j + 1) = 2 ^ j * 2 from by rw [pow_succ]]
    rw [pow_mul, pow_two]
  rw [hsq]
  have h := mul_self_tsub_one (2 ^ (2 ^ j))
  rw [mul_comm (2 ^ (2 ^ j) + 1) (2 ^ (2 ^ j) - 1)] at h
  exact h.symm

/-- `2 ^ (2 ^ j) - 1` is reachable in `2·2^j + j` ones (dyadic exponents only). -/
theorem reach_dyadic (j : ℕ) :
    ∃ b, Reachable (2 ^ (2 ^ j) - 1) b ∧ b ≤ 2 * 2 ^ j + j := by
  induction j with
  | zero => exact ⟨1, by simpa using Reachable.one, by norm_num⟩
  | succ j ih =>
      obtain ⟨b, hb, hble⟩ := ih
      refine ⟨b + (2 ^ (j + 1) + 1), ?_, ?_⟩
      · have h := hb.mul (reach_fermat j)
        rwa [fermat_step j] at h
      · have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        omega

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  exact reach_dyadic j
