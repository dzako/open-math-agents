import OMAStatements.S_oeis_a277215
import Mathlib

open OMA.S_oeis_a277215

namespace OMA_oeis_a277215

theorem c_even (x : ℕ) (h1 : x ≠ 1) (h2 : x % 2 = 0) : collatz x = x / 2 := by
  unfold collatz; rw [if_neg h1, if_pos h2]

theorem c_odd (x : ℕ) (h1 : x ≠ 1) (h2 : x % 2 = 1) : collatz x = 3 * x + 1 := by
  unfold collatz; rw [if_neg h1, if_neg (by omega)]

theorem step2 (A : ℕ) (hA : 2 ≤ A) : collatz^[2] (2 * (2 * A - 1)) = 2 * (3 * A - 1) := by
  have h1 : collatz (2 * (2 * A - 1)) = 2 * A - 1 := by
    rw [c_even _ (by omega) (by omega)]; omega
  have h2 : collatz (2 * A - 1) = 2 * (3 * A - 1) := by
    rw [c_odd _ (by omega) (by omega)]; omega
  show collatz (collatz (2 * (2 * A - 1))) = _
  rw [h1, h2]

theorem pow2 : ∀ k e : ℕ, collatz^[k] (2 ^ e) = 2 ^ (e - k) := by
  intro k
  induction k with
  | zero => intro e; simp
  | succ k ih =>
    intro e
    rw [Function.iterate_succ_apply]
    rcases e with _ | e
    · have : collatz (2 ^ 0) = 2 ^ 0 := by unfold collatz; simp
      rw [this, ih]; simp
    · have : collatz (2 ^ (e + 1)) = 2 ^ e := by
        rw [c_even _ (by
          have : 2 ≤ 2 ^ (e + 1) := Nat.le_self_pow (by omega) 2
          omega) (by rw [pow_succ]; omega)]
        rw [pow_succ]; omega
      rw [this, ih]
      congr 1
      omega

theorem adm (n q m : ℕ) (hn : 1 ≤ n) (hq2 : 2 ≤ q) (hqodd : q % 2 = 1) (hq3 : q % 3 ≠ 0)
    (hm : 1 ≤ m) (hqm : q * 3 ^ n = 2 ^ m + 1) : Admissible n q := by
  have even_it : ∀ j, j ≤ n → collatz^[2 * j] (start n q) = 2 * (q * 2 ^ (n - j) * 3 ^ j - 1) := by
    intro j
    induction j with
    | zero => intro _; simp [start]
    | succ j ih =>
      intro hj
      have hA : 2 ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by
        have h1 : 1 ≤ 2 ^ (n - (j + 1)) := Nat.one_le_two_pow
        have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
        calc 2 ≤ q := hq2
          _ = q * 1 * 1 := by ring
          _ ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by gcongr
      have e1 : q * 2 ^ (n - j) * 3 ^ j = 2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) := by
        rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
      rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih (by omega), e1,
        step2 _ hA]
      congr 2
      ring
  have odd_it : ∀ j, j < n → collatz^[2 * j + 1] (start n q) =
      2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) - 1 := by
    intro j hj
    have hA : 2 ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by
      have h1 : 1 ≤ 2 ^ (n - (j + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
      calc 2 ≤ q := hq2
        _ = q * 1 * 1 := by ring
        _ ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by gcongr
    have e1 : q * 2 ^ (n - j) * 3 ^ j = 2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
    rw [Function.iterate_succ_apply', even_it j hj.le, e1, c_even _ (by omega) (by omega)]
    omega
  have hend : endpoint n q = 2 ^ (m + 1) := by
    unfold endpoint; rw [hqm, pow_succ]; omega
  have hlast : collatz^[2 * n] (start n q) = endpoint n q := by
    rw [even_it n le_rfl]; simp [endpoint]
  have hle : ∀ j, j ≤ n → q * 2 ^ (n - j) * 3 ^ j ≤ q * 3 ^ n := by
    intro j hj
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    calc 2 ^ (n - j) * 3 ^ j ≤ 3 ^ (n - j) * 3 ^ j := by
          gcongr; norm_num
      _ = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have hpos : 1 ≤ q * 3 ^ n := by rw [hqm]; omega
  refine ⟨hqodd, hq3, ?_, ?_, hlast, ?_, ?_, ?_⟩
  · unfold start
    have h3 : ¬ 3 ∣ q * 2 ^ n := by
      intro h
      rcases (Nat.prime_three.dvd_mul).mp h with h | h
      · omega
      · have := Nat.prime_three.dvd_of_dvd_pow h; omega
    have : 1 ≤ q * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    generalize q * 2 ^ n = X at h3 this ⊢
    omega
  · intro j hj
    refine ⟨?_, ?_⟩
    · rw [even_it j hj.le]
      have : 1 ≤ q * 2 ^ (n - j) * 3 ^ j := by
        have := hle j hj.le
        have h1 : 1 ≤ 2 ^ (n - j) := Nat.one_le_two_pow
        have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
        calc 1 ≤ 1 * 1 * 1 := by norm_num
          _ ≤ q * 2 ^ (n - j) * 3 ^ j := by gcongr; omega
      have e1 : q * 2 ^ (n - j) * 3 ^ j = 2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) := by
        rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
      omega
    · rw [odd_it j hj]
      have h1 : 1 ≤ 2 ^ (n - (j + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have : 2 ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by
        calc 2 ≤ q := hq2
          _ = q * 1 * 1 := by ring
          _ ≤ q * 2 ^ (n - (j + 1)) * 3 ^ j := by gcongr
      omega
  · rw [hend, pow_succ, show m = (m - 1) + 1 by omega, pow_succ]
    omega
  · right
    refine ⟨(m + 1) + 2 * n, ?_⟩
    rw [Function.iterate_add_apply, hlast, hend, pow2]
    simp
  · intro t
    rcases le_or_gt t (2 * n) with ht | ht
    · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
      · rw [even_it j (by omega)]
        have := hle j (by omega)
        unfold endpoint
        omega
      · rw [odd_it j (by omega)]
        have := hle j (by omega)
        have e1 : q * 2 ^ (n - j) * 3 ^ j = 2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) := by
          rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
        unfold endpoint
        omega
    · rw [show t = (t - 2 * n) + 2 * n by omega, Function.iterate_add_apply, hlast, hend, pow2]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem numth (k : ℕ) : ∃ q m : ℕ, 2 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧ 1 ≤ m ∧
    q * 3 ^ (k + 1) = 2 ^ m + 1 := by
  set N := 32 ^ (3 ^ k) + 1 with hN
  have hv : padicValNat 3 N = k + 1 := by
    have h := padicValNat.pow_add_pow (p := 3) (x := 32) (y := 1) (by decide) (by norm_num)
      (by norm_num) (n := 3 ^ k) (Odd.pow (by decide))
    rw [one_pow] at h
    rw [hN, h, padicValNat.prime_pow]
    have : padicValNat 3 33 = 1 := by
      rw [show (33 : ℕ) = 3 * 11 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [show (32 + 1 : ℕ) = 33 by norm_num, this]
    ring
  have hN0 : N ≠ 0 := by positivity
  have hdvd : 3 ^ (k + 1) ∣ N := hv ▸ pow_padicValNat_dvd
  have hndvd : ¬ 3 ^ (k + 2) ∣ N := by
    have := pow_succ_padicValNat_not_dvd (p := 3) hN0
    rwa [hv] at this
  obtain ⟨q, hq⟩ := hdvd
  have hm : (2 : ℕ) ^ (5 * 3 ^ k) = 32 ^ (3 ^ k) := by rw [pow_mul]; norm_num
  refine ⟨q, 5 * 3 ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hlt
    have hk : k + 1 ≤ 3 ^ k := Nat.lt_pow_self (by norm_num)
    have h6 : 2 * 3 ^ (k + 1) ≤ 32 ^ (3 ^ k) := by
      calc 2 * 3 ^ (k + 1) ≤ 2 ^ (k + 1) * 3 ^ (k + 1) := by
            gcongr; exact Nat.le_self_pow (by omega) 2
        _ = 6 ^ (k + 1) := by rw [← mul_pow]; norm_num
        _ ≤ 32 ^ (k + 1) := Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 32 ^ (3 ^ k) := Nat.pow_le_pow_right (by norm_num) hk
    have : q ≤ 1 := by omega
    have : 3 ^ (k + 1) * q ≤ 3 ^ (k + 1) := by
      calc 3 ^ (k + 1) * q ≤ 3 ^ (k + 1) * 1 := Nat.mul_le_mul_left _ this
        _ = 3 ^ (k + 1) := by ring
    omega
  · have hodd : N % 2 = 1 := by
      rw [hN, Nat.add_mod, Nat.pow_mod]; norm_num
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      rw [hq, hr] at hodd
      have : 3 ^ (k + 1) * (r + r) = 2 * (3 ^ (k + 1) * r) := by ring
      omega
    · omega
  · intro h3
    apply hndvd
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h3
    exact ⟨r, by rw [hq, hr]; ring⟩
  · have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  · rw [hm, ← hN, hq]; ring

end OMA_oeis_a277215

open OMA_oeis_a277215 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277215.main := by
  intro n
  rcases n with _ | k
  · refine ⟨1, ?_⟩
    refine ⟨by norm_num, by norm_num, by simp [start], fun j hj => absurd hj (by omega),
      by simp [start, endpoint], by simp [endpoint], Or.inl (by simp [start]), ?_⟩
    intro t
    have h0 : ∀ t, collatz^[t] 0 = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
    simp [start, endpoint, h0]
  · obtain ⟨q, m, h2, h3, h4, h5, h6⟩ := numth k
    exact ⟨q, adm (k + 1) q m (by omega) h2 h3 h4 h5 h6⟩
