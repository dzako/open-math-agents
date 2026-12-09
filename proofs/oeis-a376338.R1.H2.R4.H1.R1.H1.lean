import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

namespace A376338Q32

open OMA.S_oeis_a376338

theorem two_ne {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp this)

theorem three_ne {q : ℕ} [hq : Fact q.Prime] (hq3 : q ≠ 3) : (3 : ZMod q) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp this)

theorem four_dvd {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (i : ZMod q) (hi : i ^ 2 = -1) :
    4 ∣ q - 1 := by
  have hne : i ≠ 0 := by
    rintro rfl
    have : (1 : ZMod q) = 0 := by linear_combination hi
    exact one_ne_zero this
  have h1 : ¬ i ^ (2 ^ 1) = 1 := by
    intro h
    apply two_ne hq2
    rw [pow_one] at h
    linear_combination hi - h
  have h2 : i ^ (2 ^ (1 + 1)) = 1 := by
    rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by rfl, pow_mul, hi]; norm_num
  have ho := orderOf_eq_prime_pow h1 h2
  have := ZMod.orderOf_dvd_card_sub_one hne
  rw [ho] at this
  simpa using this

theorem three_dvd {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (s : ZMod q)
    (hs : s ^ 2 = -3) : 3 ∣ q - 1 := by
  set t := (2 : ZMod q)⁻¹
  have ht : 2 * t = 1 := mul_inv_cancel₀ (two_ne hq2)
  set w := (s - 1) * t
  have h4 : 4 * (w ^ 2 + w + 1) = 0 := by
    simp only [w]
    linear_combination hs + ((s - 1) ^ 2 * (2 * t + 1) + 2 * (s - 1)) * ht
  have hw : w ^ 2 + w + 1 = 0 := by
    have h4ne : (4 : ZMod q) ≠ 0 := by
      have : (4 : ZMod q) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero (two_ne hq2) (two_ne hq2)
    exact (mul_eq_zero.mp h4).resolve_left h4ne
  have hne : w ≠ 0 := by
    intro h0; rw [h0] at hw; simp at hw
  have h1 : ¬ w ^ (3 ^ 0) = 1 := by
    intro h
    rw [pow_zero, pow_one] at h
    rw [h] at hw
    apply three_ne hq3
    linear_combination hw
  have h2 : w ^ (3 ^ (0 + 1)) = 1 := by
    norm_num
    linear_combination (w - 1) * hw
  have ho := orderOf_eq_prime_pow h1 h2
  have := ZMod.orderOf_dvd_card_sub_one hne
  rw [ho] at this
  simpa using this

theorem odd_prime_factor (n : ℕ) (k : ℕ) (hk : k = 2 ∨ k = 4) (hn : n % (2 * k) = k)
    (hbig : 2 * k < n) : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ 2 := by
  have hkn : k ∣ n := by
    rcases hk with rfl | rfl <;> omega
  obtain ⟨m, rfl⟩ := hkn
  have hm1 : m ≠ 1 := by intro h; subst h; omega
  have hmodd : m % 2 = 1 := by
    rcases hk with rfl | rfl <;> omega
  refine ⟨m.minFac, Nat.minFac_prime hm1, Dvd.dvd.mul_left (Nat.minFac_dvd m) k, ?_⟩
  intro h2
  have := Nat.minFac_dvd m
  rw [h2] at this
  omega

theorem tot_dvd {q n : ℕ} (hq : q.Prime) (h : q ∣ n) : q - 1 ∣ n.totient := by
  rw [← Nat.totient_prime hq]; exact Nat.totient_dvd_of_dvd h

theorem H1 : (∀ a : ℕ, 3 ≤ a → Odd a → ¬ IsTerm (3^a)) ∧
    (∀ p a : ℕ, p.Prime → p%8=3 → 3 ≤ a → Even a → ¬ IsTerm (p^a)) := by
  constructor
  · rintro a ha ⟨b, rfl⟩ ⟨_, h⟩
    have htot : (3 ^ (2 * b + 1)).totient = 3 ^ (2 * b) * 2 := by
      rw [Nat.totient_prime_pow Nat.prime_three (by omega)]; rfl
    rw [htot] at h
    have hφ : (3 ^ (2 * b + 1) + 1).totient + 1 = 3 ^ (2 * b) := by
      have : (((3 ^ (2 * b + 1) + 1).totient + 1 : ℕ) : ℚ) = ((3 ^ (2 * b) : ℕ) : ℚ) := by
        push_cast at h ⊢; linarith
      exact_mod_cast this
    have h9 : 9 ^ b % 8 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hpow : 3 ^ (2 * b + 1) = 3 * 9 ^ b := by rw [pow_succ, pow_mul]; norm_num; ring
    have hmod : (3 ^ (2 * b + 1) + 1) % 8 = 4 := by
      rw [hpow]; omega
    have hb1 : 1 ≤ b := by omega
    have hbig : 8 < 3 ^ (2 * b + 1) + 1 := by
      have : 3 ^ 3 ≤ 3 ^ (2 * b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨q, hq, hqd, hq2⟩ := odd_prime_factor _ 4 (Or.inr rfl) hmod hbig
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ 3 ^ (2 * b + 1) := dvd_pow_self 3 (by omega)
      omega
    haveI := Fact.mk hq
    have hz : ((3 ^ (2 * b + 1) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    push_cast at hz
    have hs : ((3 : ZMod q) ^ (b + 1)) ^ 2 = -3 := by
      rw [← pow_mul, show (b + 1) * 2 = (2 * b + 1) + 1 by ring, pow_succ]
      linear_combination 3 * hz
    have h3 := (three_dvd hq2 hq3 _ hs).trans (tot_dvd hq hqd)
    have : 3 ∣ 3 ^ (2 * b) := dvd_pow_self 3 (by omega)
    omega
  · rintro p a hp hp8 ha ⟨b, rfl⟩ ⟨_, h⟩
    set c := (p - 1) / 2 with hc
    have hp1 : p - 1 = 2 * c := by omega
    have hc4 : c % 4 = 1 := by omega
    have htot : (p ^ (b + b)).totient = p ^ (b + b - 1) * c * 2 := by
      rw [Nat.totient_prime_pow hp (by omega), hp1]; ring
    rw [htot] at h
    have hφ : (p ^ (b + b) + 1).totient + 1 = p ^ (b + b - 1) * c := by
      have : (((p ^ (b + b) + 1).totient + 1 : ℕ) : ℚ) = ((p ^ (b + b - 1) * c : ℕ) : ℚ) := by
        push_cast at h ⊢; linarith
      exact_mod_cast this
    have hp2 : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]; have : p % 4 = 3 := by omega
      rw [this]
    have hpp : (p ^ 2) ^ (b - 1) % 4 = 1 := by
      rw [Nat.pow_mod, hp2]; simp
    have hpb : (p ^ 2) ^ b % 4 = 1 := by
      rw [Nat.pow_mod, hp2]; simp
    have e1 : p ^ (b + b - 1) = p * (p ^ 2) ^ (b - 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have e2 : p ^ (b + b) = (p ^ 2) ^ b := by rw [← pow_mul]; congr 1; ring
    have hr : (p ^ (b + b - 1) * c) % 4 = 3 := by
      rw [e1, Nat.mul_mod, Nat.mul_mod p, hpp, hc4]
      have : p % 4 = 3 := by omega
      rw [this]
    have hmod : (p ^ (b + b) + 1) % 4 = 2 := by
      rw [e2]; omega
    have hbig : 4 < p ^ (b + b) + 1 := by
      have : p ^ 1 ≤ p ^ (b + b) := Nat.pow_le_pow_right hp.pos (by omega)
      have : 3 ≤ p := by omega
      simp at *; omega
    obtain ⟨q, hq, hqd, hq2⟩ := odd_prime_factor _ 2 (Or.inl rfl) hmod hbig
    haveI := Fact.mk hq
    have hz : ((p ^ (b + b) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    push_cast at hz
    have hi : ((p : ZMod q) ^ b) ^ 2 = -1 := by
      rw [← pow_mul, show b * 2 = b + b by ring]
      linear_combination hz
    have h4 := (four_dvd hq2 _ hi).trans (tot_dvd hq hqd)
    omega

end A376338Q32

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H1 :=
  A376338Q32.H1
