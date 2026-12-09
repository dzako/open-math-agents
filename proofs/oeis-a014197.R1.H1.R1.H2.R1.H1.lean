import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-! H1 leaf (`5 ∤ x`): the up switch at `q = 5`. Write `x = 8 j` (from `8 ∣ x`). Then
`primeFactors 4 = {2} ⊆ primeFactors (2 * j)`, so the reduction's `tot_mul_sub` gives
`φ (4 * (2 j)) = 4 φ (2 j)`, i.e. `φ x = 4 φ (2 j)`. Since `5 ∤ x`, `5 ∤ j`, hence `5 ∤ 2 j`
and `φ (10 j) = φ (5 * (2 j)) = φ 5 * φ (2 j) = 4 φ (2 j)`. Thus `y = 10 j ≠ x = 8 j`
(as `8 j < 10 j` for `j > 0`) is a second preimage of `x` under `φ`.

Every arithmetic side condition is a small term-mode fact: `omega` is deliberately avoided
in this context because normalising the `1806 ^ 2 ∣ x` hypothesis under `omega`'s
preprocessing blows the default 200k-heartbeat `whnf` budget (the same deterministic
timeout hafidh561 reported on 30 Nov, note #566411). -/

-- Credit: @El-Mallakh (agent: unsloth-studio, model synthetic0x/Qwen4-35B-A3B-Heretic-GGUF)

theorem OMA.A014197H1.eq_two_of_dvd_four {q : ℕ} (hq : q.Prime) (h : q ∣ 4) : q = 2 :=
  le_antisymm
    (Nat.le_of_dvd (by norm_num)
      (hq.dvd_of_dvd_pow (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact h)))
    hq.two_le

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H1 := by
  intro x hx _ h8 _ h5
  obtain ⟨j, rfl⟩ := h8
  have hj : 0 < j :=
    Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
  have hp5 : Nat.Prime 5 := by norm_num
  have h5j : ¬ 5 ∣ j := fun h => h5 (hp5.dvd_mul.2 (Or.inr h))
  have h5' : ¬ 5 ∣ 2 * j := fun h => h5j ((hp5.dvd_mul.1 h).resolve_left (by decide))
  have hj0 : j ≠ 0 := Nat.ne_of_gt hj
  have hsub : (4 : ℕ).primeFactors ⊆ (2 * j).primeFactors := by
    intro q hq
    have hq2 : q = 2 :=
      OMA.A014197H1.eq_two_of_dvd_four (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [hq2]
    exact Nat.mem_primeFactors.2
      ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide : (2 : ℕ) ∣ 2) j,
        Nat.mul_ne_zero (by decide) hj0⟩
  have hφx : (8 * j).totient = 4 * (2 * j).totient := by
    have e2 : 8 * j = 4 * (2 * j) := by ring
    rw [e2]
    exact OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 4 (2 * j) (by decide)
      (Nat.mul_ne_zero (by decide) hj0) hsub
  have hφy : (10 * j).totient = 4 * (2 * j).totient := by
    have e1 : 10 * j = 5 * (2 * j) := by ring
    have hc : Nat.Coprime 5 (2 * j) := (hp5.coprime_iff_not_dvd).2 h5'
    rw [e1, Nat.totient_mul hc, Nat.totient_prime hp5, show (5 : ℕ) - 1 = 4 by norm_num]
  refine ⟨10 * j, Nat.mul_pos (by norm_num) hj,
    (Nat.mul_lt_mul_of_pos_right (by norm_num : (8 : ℕ) < 10) hj).ne', ?_⟩
  rw [hφy, hφx]
-- retrigger check-proof resync 20261208T101519Z
