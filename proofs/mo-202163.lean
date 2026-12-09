import OMAStatements.S_mo_202163
import Mathlib

private lemma mulLeft_pow {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : A) (n : ℕ) : (LinearMap.mulLeft k q) ^ n = LinearMap.mulLeft k (q ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext x
    simp [Module.End.mul_apply, pow_succ, mul_assoc]

private lemma mulRight_pow {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : A) (n : ℕ) : (LinearMap.mulRight k q) ^ n = LinearMap.mulRight k (q ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ', ih]
    ext x
    simp [Module.End.mul_apply, pow_succ, mul_assoc]

private lemma sub_pow_prime_of_commute {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (hcast : (p : R) = 0) {a b : R} (hcomm : Commute a b) :
    (a - b) ^ p = a ^ p - b ^ p := by
  have hneg : Commute a (-b) := hcomm.neg_right
  rw [sub_eq_add_neg, hneg.add_pow]
  rw [Finset.sum_range_succ]
  have hpos : 0 < p := hp.pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hmid : ∑ x ∈ Finset.range p, a ^ x * (-b) ^ (p - x) * (p.choose x : R) = (-b) ^ p := by
    rw [hm, Finset.sum_range_succ']
    have hzero : ∑ x ∈ Finset.range m, a ^ (x + 1) * (-b) ^ (m.succ - (x + 1)) * (m.succ.choose (x + 1) : R) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      have hdvd : p ∣ p.choose (x + 1) := hp.dvd_choose_self (Nat.succ_ne_zero x) (by omega)
      rw [← hm]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, hcast, zero_mul, mul_zero]
    rw [hzero, zero_add]
    simp [hm]
  rw [hmid]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [neg_sq]
    apply eq_neg_of_add_eq_zero_left
    have h2 : b ^ 2 + b ^ 2 = ((2 : ℕ) : R) * b ^ 2 := by norm_num; rw [two_mul]
    rw [h2, hcast, zero_mul]
  · exact (Nat.odd_iff.mpr hodd).neg_pow b

private lemma sub_pow_prime_pow_of_commute {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (hcast : (p : R) = 0) {a b : R} (hcomm : Commute a b) (j : ℕ) :
    (a - b) ^ (p ^ j) = a ^ (p ^ j) - b ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_prime_of_commute hp hcast (hcomm.pow_pow _ _), ← pow_mul, ← pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p hp k A _ _ _ _ _ q
  have hcomm : Commute (LinearMap.mulLeft k q) (LinearMap.mulRight k q) := by
    ext x
    simp [Module.End.mul_apply, mul_assoc]
  have hcast : (p : Module.End k A) = 0 := by
    rw [← nsmul_one]
    ext x
    simp [← Nat.cast_smul_eq_nsmul k]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun h => ?_⟩
    have hle : n ≤ p ^ n :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hp.out.two_le n)
    have hpow : (LinearMap.mulLeft k q - LinearMap.mulRight k q) ^ (p ^ n) = 0 := by
      rw [← Nat.add_sub_of_le hle, pow_add, hn, zero_mul]
    rw [sub_pow_prime_pow_of_commute hp.out hcast hcomm n, mulLeft_pow, mulRight_pow] at hpow
    have h0 := congr_arg (fun f : Module.End k A => f h) hpow
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0
  · rintro ⟨j, hj⟩
    refine ⟨p ^ j, ?_⟩
    rw [sub_pow_prime_pow_of_commute hp.out hcast hcomm j, mulLeft_pow, mulRight_pow]
    ext h
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply, sub_eq_zero]
    exact hj h
