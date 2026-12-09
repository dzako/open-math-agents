import OMAReductions.R_oeis_a099468_R1

namespace OMA.P_oeis_a099468_R1_H1

open OMA.S_oeis_a099468

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrime800 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 28) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime800_sound {v : ℕ} (hv : v ≤ 800) (h : isPrime800 v = true) : v.Prime := by
  simp only [isPrime800, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 28 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def termsList : List ℕ := [1, 21, 45, 51, 81, 213, 249, 315]

private def checkAll : Bool :=
  (List.range 401).all fun n =>
    decide (n % 2 = 0) || termsList.contains n ||
      (List.range 16).any (fun k => decide (m n k < 2 * n) && isPrime800 (m n k))

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

private lemma mem_terms_of_mem_termsList {n : ℕ} (h : n ∈ termsList) : n ∈ terms := by
  simp only [termsList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [terms]

end OMA.P_oeis_a099468_R1_H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hle hodd hgood
  have hchk := OMA.P_oeis_a099468_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a099468_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have hn_mem : n ∈ List.range 401 := List.mem_range.mpr (by omega)
  have h1 := hchk n hn_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true,
    Bool.and_eq_true] at h1
  rcases h1 with (heven | hterm) | ⟨k, _, hlt, hp_b⟩
  · rcases hodd with ⟨t, ht⟩
    omega
  · exact OMA.P_oeis_a099468_R1_H1.mem_terms_of_mem_termsList hterm
  · exfalso
    have hp : (OMA.S_oeis_a099468.m n k).Prime :=
      OMA.P_oeis_a099468_R1_H1.isPrime800_sound (by omega) hp_b
    exact hgood k hlt hp
