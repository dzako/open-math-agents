import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H1.R2.H1

If `q` is a prime `> 3` with `ordCompl[2] (q + 1) = 1`, then `q + 1 = 2 ^ k` with `k` odd
(otherwise `k = 2m` gives `q = (2^m - 1)(2^m + 1)`, forcing `q = 3`). If `q ∣ 2 ^ a + 1`,
then in `ZMod q` we have `2 ^ a = -1` and `2 ^ k = 1`, so `(-1)^k = (2^a)^k = (2^k)^a = 1`,
giving `-1 = 1` in `ZMod q` and `q ∣ 2`, contradiction.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2.H1 := by
  intro q a hq hq3 hord hdvd
  let k : ℕ := (q + 1).factorization 2
  have h2k : 2 ^ k = q + 1 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [hord, mul_one] at h
    exact h
  have hk_odd : Odd k := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨m, hm⟩
    have hfac : (2 ^ m - 1) * (2 ^ m + 1) = q := by
      have h1 : 2 ^ k = 2 ^ m * 2 ^ m := by rw [hm, pow_add]
      have hge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      zify [hge] at h2k ⊢
      linarith
    have h1 := (Nat.dvd_prime hq).mp ⟨2 ^ m + 1, hfac.symm⟩
    rcases h1 with h1 | h1
    · have hm2 : 2 ^ m = 2 := by omega
      have : q = 3 := by rw [← hfac, hm2]
      omega
    · have : 2 ^ m + 1 = 1 := by
        have hpos : 0 < q := hq.pos
        nlinarith
      have hge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
  have : Fact q.Prime := ⟨hq⟩
  have h2k_mod : (2 : ZMod q) ^ k = 1 := by
    have hcast : ((2 ^ k : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := congrArg Nat.cast h2k
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have h2a_mod : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hneg1 : (-1 : ZMod q) = 1 := by
    calc (-1 : ZMod q) = (-1 : ZMod q) ^ k := (hk_odd.neg_one_pow).symm
      _ = ((2 : ZMod q) ^ a) ^ k := by rw [h2a_mod]
      _ = ((2 : ZMod q) ^ k) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 ^ a := by rw [h2k_mod]
      _ = 1 := one_pow a
  have h20 : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -hneg1
  have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
  have := Nat.le_of_dvd (by decide) hq2
  omega
