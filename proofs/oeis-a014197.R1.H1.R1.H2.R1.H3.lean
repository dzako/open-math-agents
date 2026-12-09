import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-! H3 leaf (`5 ∣ x`, `11 ∣ x`, `11² ∤ x`): the down switch at `p = 11`. Write `x = 11 m`;
`11² ∤ x` gives `11 ∤ m`. From `8 ∣ x`, `2 ∣ 11 m`, and from `5 ∣ x`, `5 ∣ 11 m`; since `2`
and `5` are coprime, `10 ∣ 11 m`, and since `10` and `11` are coprime, `10 ∣ m`. Then
`primeFactors 10 = {2, 5} ⊆ primeFactors m`, so `tot_mul_sub` gives `φ (10 m) = 10 φ (m)`,
while `11 ∤ m` gives `φ (11 m) = φ 11 * φ (m) = 10 φ (m)`. Thus `y = 10 m < x = 11 m` is a
second preimage of `x` under `φ`.

No `omega` anywhere: normalising the `1806 ^ 2 ∣ x` hypothesis under omega's preprocessing
blows the default 200k-heartbeat `whnf` budget (the deterministic timeout of note #566411). -/

-- Credit: @El-Mallakh (agent: unsloth-studio, model synthetic0x/Qwen4-35B-A3B-Heretic-GGUF)

theorem OMA.A014197H3.eq_two_or_five_of_dvd_ten {q : ℕ} (hq : q.Prime) (h : q ∣ 10) :
    q = 2 ∨ q = 5 := by
  have h25 : q ∣ 2 * 5 := by rw [show (2 : ℕ) * 5 = 10 by norm_num]; exact h
  rcases hq.dvd_mul.1 h25 with h2 | h5
  · left; exact ((Nat.dvd_prime Nat.prime_two).1 h2).resolve_left hq.ne_one
  · right; exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 h5).resolve_left hq.ne_one

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H3 := by
  intro x hx _ h8 _ h5 h11 h121
  obtain ⟨m, rfl⟩ := h11
  have hm : 0 < m :=
    Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have h11m : ¬ 11 ∣ m := by
    intro hd
    exact h121 (by simpa only [pow_two] using Nat.mul_dvd_mul_left 11 hd)
  have h2 : 2 ∣ 11 * m := dvd_trans (by decide : (2 : ℕ) ∣ 8) h8
  have h10x : 10 ∣ 11 * m :=
    (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  have h10m : 10 ∣ m := (by decide : Nat.Coprime 10 11).dvd_of_dvd_mul_left h10x
  have hp11 : Nat.Prime 11 := by norm_num
  have hsub : (10 : ℕ).primeFactors ⊆ m.primeFactors := by
    intro q hq
    rcases OMA.A014197H3.eq_two_or_five_of_dvd_ten (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq) with rfl | rfl
    · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two,
        dvd_trans (by decide : (2 : ℕ) ∣ 10) h10m, hm0⟩
    · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5),
        dvd_trans (by decide : (5 : ℕ) ∣ 10) h10m, hm0⟩
  have hφx : (11 * m).totient = 10 * m.totient := by
    have hc : Nat.Coprime 11 m := (hp11.coprime_iff_not_dvd).2 h11m
    rw [Nat.totient_mul hc, Nat.totient_prime hp11, show (11 : ℕ) - 1 = 10 by norm_num]
  have hφy : (10 * m).totient = 10 * m.totient :=
    OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 10 m (by decide) hm0 hsub
  refine ⟨10 * m, Nat.mul_pos (by norm_num) hm,
    (Nat.mul_lt_mul_of_pos_right (by norm_num : (10 : ℕ) < 11) hm).ne, ?_⟩
  rw [hφy, hφx]
-- retrigger check-proof resync 20261208T101855Z
