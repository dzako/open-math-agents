import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-! H2 leaf (`5 ∣ x`, `11 ∤ x`): the up switch at `q = 11`. Since `5` is listed, `5 ∣ x` gives
`5² ∣ x`; with `8 ∣ x` this yields `100 ∣ x` (100 ∣ lcm 8 25). Write `x = 100 k = 10 * (10 k)`,
`m := 10 k`. Then `primeFactors 10 = {2, 5} ⊆ primeFactors m`, so `tot_mul_sub` gives
`φ (10 * m) = 10 φ (m)`, i.e. `φ x = 10 φ (10 k)`. As `11 ∤ x`, `11 ∤ 10 k`, hence
`φ (11 * (10 k)) = φ 11 * φ (10 k) = 10 φ (10 k)`. Thus `y = 11 * (10 k) ≠ x`
(as `10 * (10 k) < 11 * (10 k)` for `k > 0`) is a second preimage of `x` under `φ`.

No `omega` anywhere: normalising the `1806 ^ 2 ∣ x` / `100 ∣ x` hypotheses under omega's
preprocessing blows the default 200k-heartbeat `whnf` budget (the deterministic timeout of
note #566411); every side condition is a small term-mode fact instead. -/

-- Credit: @El-Mallakh (agent: unsloth-studio, model synthetic0x/Qwen4-35B-A3B-Heretic-GGUF)

theorem OMA.A014197H2.eq_two_or_five_of_dvd_ten {q : ℕ} (hq : q.Prime) (h : q ∣ 10) :
    q = 2 ∨ q = 5 := by
  have h25 : q ∣ 2 * 5 := by rw [show (2 : ℕ) * 5 = 10 by norm_num]; exact h
  rcases hq.dvd_mul.1 h25 with h2 | h5
  · left; exact ((Nat.dvd_prime Nat.prime_two).1 h2).resolve_left hq.ne_one
  · right; exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 h5).resolve_left hq.ne_one

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H2 := by
  intro x hx _ h8 hsq h5 h11
  have h25 : 25 ∣ x := hsq 5 (by decide) h5
  have h100 : 100 ∣ x := (by decide : 100 ∣ Nat.lcm 8 25).trans (Nat.lcm_dvd h8 h25)
  obtain ⟨k, rfl⟩ := h100
  have hk : 0 < k :=
    Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have e1 : (100 : ℕ) * k = 10 * (10 * k) := by ring
  rw [e1] at h11 ⊢
  have hp11 : Nat.Prime 11 := by norm_num
  have h11m : ¬ 11 ∣ 10 * k := fun h => h11 (hp11.dvd_mul.2 (Or.inr h))
  have hk10 : 0 < 10 * k := Nat.mul_pos (by norm_num) hk
  have hsub : (10 : ℕ).primeFactors ⊆ (10 * k).primeFactors := by
    intro q hq
    rcases OMA.A014197H2.eq_two_or_five_of_dvd_ten (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq) with rfl | rfl
    · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two,
        dvd_trans (by decide : (2 : ℕ) ∣ 10) (dvd_mul_right 10 k),
        Nat.mul_ne_zero (by decide) hk0⟩
    · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5),
        dvd_trans (by decide : (5 : ℕ) ∣ 10) (dvd_mul_right 10 k),
        Nat.mul_ne_zero (by decide) hk0⟩
  have hφx : (10 * (10 * k)).totient = 10 * (10 * k).totient :=
    OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 10 (10 * k) (by decide)
      (Nat.mul_ne_zero (by decide) hk0) hsub
  have hφy : (11 * (10 * k)).totient = 10 * (10 * k).totient := by
    have hc : Nat.Coprime 11 (10 * k) := (hp11.coprime_iff_not_dvd).2 h11m
    rw [Nat.totient_mul hc, Nat.totient_prime hp11, show (11 : ℕ) - 1 = 10 by norm_num]
  refine ⟨11 * (10 * k), Nat.mul_pos (by norm_num) hk10,
    (Nat.mul_lt_mul_of_pos_right (by norm_num : (10 : ℕ) < 11) hk10).ne', ?_⟩
  rw [hφy, hφx]
-- retrigger check-proof resync 20261208T101700Z
