import OMAReductions.R_oeis_a261303_R1

namespace OMA.P_oeis_a261303_R1_H1

open OMA.S_oeis_a261303

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def tinyPrimes : List ℕ := [2, 3, 5, 7]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 101).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 100) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 10000) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 100 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def stepA (n cur : ℕ) : ℕ :=
  if n = 0 then 1 else Int.natAbs ((cur : ℤ) - (Nat.gcd cur (3 * n + 2) : ℤ))

private def checkFrom : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, cur, steps + 1 =>
    (decide (n ≤ 2) || decide (cur ≠ 0) || isPrimeB (3 * n + 2)) &&
    checkFrom (n + 1) (stepA n cur) steps

private lemma checkFrom_sound : ∀ steps n,
    checkFrom n (a n) steps = true →
    ∀ m, n ≤ m → m < n + steps → 2 < m → m ≤ 3000 → a m = 0 → (3 * m + 2).Prime
  | 0, _, _, _, h1, h2, _, _, _ => by omega
  | steps + 1, n, hchk, m, h1, h2, hm2, hmle, ham0 => by
    unfold checkFrom at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    by_cases hmn : m = n
    · subst hmn
      rcases hchk.1 with (hn2 | hne) | hp
      · omega
      · exact absurd ham0 hne
      · exact isPrimeB_sound (by omega) hp
    · have hstep : stepA n (a n) = a (n + 1) := rfl
      rw [hstep] at hchk
      exact checkFrom_sound steps (n + 1) hchk.2 m (by omega) (by omega) hm2 hmle ham0

set_option maxRecDepth 16000 in
private lemma chkAll : checkFrom 0 (a 0) 3001 = true := by rfl

end OMA.P_oeis_a261303_R1_H1

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  intro n h2 hle ha0
  exact OMA.P_oeis_a261303_R1_H1.checkFrom_sound 3001 0 OMA.P_oeis_a261303_R1_H1.chkAll n (by omega) (by omega) h2 hle ha0
