import OMAStatements.S_arxiv_2011_03268
import Mathlib

lemma OMA.A2011.Lmul (x n m : ℕ) : ∑ i ∈ Finset.range (n * m), x ^ i =
    (∑ i ∈ Finset.range n, x ^ i) * ∑ j ∈ Finset.range m, (x ^ n) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp_rw [pow_add, ← Finset.mul_sum, ← pow_mul]
    ring

lemma OMA.A2011.Lppow (q r : ℕ) (hq : ((q : ℕ) : ZMod r) = 1) (a : ℕ) :
    r ^ a ∣ ∑ i ∈ Finset.range (r ^ a), q ^ i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, OMA.A2011.Lmul q (r ^ a) r]
    refine mul_dvd_mul ih ?_
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [hq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq1 hqN hmod d N' q' hd hN hq' k hk
  have hqcop : Nat.Coprime q N := by
    unfold Nat.Coprime
    rw [hmod.gcd_eq]
    exact hpN
  set f := Nat.totient (N * d ^ (k + 1)) with hf
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r e hr hre
  have hrp : r.Prime := hr
  -- reduce p to q modulo r ^ e
  have hpq : ((p : ℕ) : ZMod (r ^ e)) = (q : ZMod (r ^ e)) :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hre hmod)).symm
  suffices hS : r ^ e ∣ ∑ i ∈ Finset.range f, q ^ i by
    rw [← ZMod.natCast_eq_zero_iff] at hS ⊢
    push_cast at hS ⊢
    rw [hpq]
    exact hS
  rcases Nat.eq_zero_or_pos e with he | he
  · simp [he]
  by_cases hrq : r ∣ q - 1
  · -- r divides d
    have hrN : r ∣ N := dvd_trans (dvd_pow_self r he.ne') hre
    have hrd : r ∣ d := hd ▸ Nat.dvd_gcd hrN hrq
    have h1 : r ^ (e + 1) ∣ N * d ^ (k + 1) := by
      rw [pow_succ]
      exact mul_dvd_mul hre (dvd_trans hrd (dvd_pow_self d (Nat.succ_ne_zero k)))
    have h2 : r ^ e ∣ f := by
      have := Nat.totient_dvd_of_dvd h1
      rw [Nat.totient_prime_pow_succ hrp] at this
      exact dvd_trans (dvd_mul_right _ _) this
    obtain ⟨m, hm⟩ := h2
    rw [hm, OMA.A2011.Lmul]
    refine dvd_mul_of_dvd_left (OMA.A2011.Lppow q r ?_ e) _
    have : 1 ≡ q [MOD r] := (Nat.modEq_iff_dvd' hq1).mpr hrq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr this).symm.trans Nat.cast_one
  · have hcop : Nat.Coprime (q - 1) (r ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hrq).symm
    have hqr : Nat.Coprime q (r ^ e) := Nat.Coprime.coprime_dvd_right hre hqcop
    have hphi : Nat.totient (r ^ e) ∣ f :=
      Nat.totient_dvd_of_dvd (dvd_trans hre (dvd_mul_right N _))
    obtain ⟨t, ht⟩ := hphi
    have hpow : (q : ZMod (r ^ e)) ^ f = 1 := by
      have h := Nat.ModEq.pow_totient hqr
      have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      push_cast at h'
      rw [ht, pow_mul, h', one_pow]
    have hu : IsUnit ((q : ZMod (r ^ e)) - 1) := by
      have := (ZMod.unitOfCoprime (q - 1) hcop).isUnit
      rw [ZMod.coe_unitOfCoprime, Nat.cast_sub hq1, Nat.cast_one] at this
      exact this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hg := geom_sum_mul (q : ZMod (r ^ e)) f
    rw [hpow, sub_self] at hg
    exact (hu.mul_left_eq_zero).mp hg
