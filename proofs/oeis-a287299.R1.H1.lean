import OMAReductions.R_oeis_a287299_R1

namespace OMA.P_oeis_a287299_R1_H1

open OMA.S_oeis_a287299

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrime1000 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 31) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrime1000_iff {v : ℕ} (hv : v ≤ 1000) : isPrime1000 v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrime1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 31 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrime1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      rcases hv_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def isSqFree1000 (v : ℕ) : Bool :=
  decide (1 ≤ v) && smallPrimes.all (fun p => decide (v % (p * p) ≠ 0))

private lemma isSqFree1000_sound {v : ℕ} (hv : v ≤ 1000) (h : isSqFree1000 v = true) : Squarefree v := by
  simp only [isSqFree1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hv1, hall⟩ := h
  intro x hx
  by_contra hnu
  have hx0 : x ≠ 0 := by rintro rfl; rcases hx with ⟨c, hc⟩; omega
  have hx1 : x ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
  have hd_prime : x.minFac.Prime := Nat.minFac_prime hx1
  have hd_dvd_x : x.minFac ∣ x := Nat.minFac_dvd x
  have hd_sq_dvd : x.minFac * x.minFac ∣ v := dvd_trans (mul_dvd_mul hd_dvd_x hd_dvd_x) hx
  have hd_sq_le : x.minFac * x.minFac ≤ v := Nat.le_of_dvd (by omega) hd_sq_dvd
  have hd_le : x.minFac ≤ 31 := by nlinarith
  have hd_mem : x.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  exact hall x.minFac hd_mem (Nat.mod_eq_zero_of_dvd hd_sq_dvd)

private def checkRange (lo : ℕ) (W : List (ℕ × ℕ)) : Bool :=
  (List.range 100).all fun d =>
    let n := lo + d
    decide (n ≤ 108) || decide (1000 < n) ||
      match W.getD d (0, 0) with
      | (p, k) =>
        let u := p ^ k
        let v := n - u
        decide (p ≤ 1000) && isPrime1000 p && decide (2 ≤ k) &&
        decide (u + 1 ≤ n) && isSqFree1000 v && !isPrime1000 v

private def w0 : List (ℕ × ℕ) := [(2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 w0 = true := by rfl
private def w100 : List (ℕ × ℕ) := [(2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,4), (3,3), (2,3), (2,2), (2,2), (3,4), (2,5), (2,2), (2,2), (3,2), (2,4), (2,2), (2,2), (3,2), (2,5), (2,2), (2,2), (3,2), (2,6), (2,3), (2,3), (3,2), (2,2), (2,2), (2,4), (3,4), (2,2), (2,2), (2,4), (5,2), (2,3), (2,2), (2,5), (5,2), (2,2), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,3), (2,5), (3,3), (2,4), (2,2), (2,2), (3,3), (2,4), (2,2), (2,2), (3,2), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,4), (3,3), (2,3), (2,2), (2,4), (3,4), (2,4), (2,2), (2,6), (5,2), (2,2), (2,2), (2,6), (5,2), (2,3), (2,2), (2,2), (3,3), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,5), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk100 : checkRange 100 w100 = true := by rfl
private def w200 : List (ℕ × ℕ) := [(3,4), (2,4), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,2), (2,2), (2,5), (5,3), (2,2), (2,2), (2,2), (5,2), (2,2), (2,2), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,4), (3,3), (2,4), (2,2), (2,2), (3,3), (2,4), (2,3), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,3), (2,4), (3,3), (2,5), (2,2), (2,2), (7,2), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (5,2), (2,3), (2,2), (2,2), (3,2), (2,4), (2,2), (2,3), (3,2), (2,2), (2,2), (2,2), (5,2), (2,3), (2,3), (2,3), (3,2), (2,2), (2,2), (2,5), (3,3), (2,3), (2,2), (2,4), (3,4), (2,5), (2,2), (2,5), (13,2), (2,2), (2,2), (2,2), (3,3), (2,3), (2,2), (2,2), (3,2), (2,5), (2,3), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk200 : checkRange 200 w200 = true := by rfl
private def w300 : List (ℕ × ℕ) := [(3,2), (2,4), (2,2), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,4), (3,4), (2,3), (2,2), (2,4), (3,5), (2,4), (2,2), (2,2), (5,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,2), (3,4), (2,5), (2,3), (2,2), (3,2), (2,2), (2,4), (2,3), (3,2), (2,2), (2,2), (2,4), (5,2), (2,3), (2,3), (2,4), (3,3), (2,4), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,5), (3,3), (2,2), (2,2), (2,4), (3,3), (2,3), (2,2), (2,2), (3,4), (2,5), (2,2), (2,3), (3,2), (2,2), (2,3), (2,6), (3,3), (2,2), (2,2), (2,4), (3,5), (2,2), (2,2), (2,6), (3,3), (2,3), (2,2), (2,2), (5,2), (2,2), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk300 : checkRange 300 w300 = true := by rfl
private def w400 : List (ℕ × ℕ) := [(3,2), (2,3), (2,2), (2,2), (3,2), (2,6), (2,2), (2,2), (3,2), (2,4), (2,2), (2,2), (3,2), (2,5), (2,2), (2,2), (3,2), (2,2), (2,3), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,4), (3,5), (2,4), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,2), (3,3), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,5), (3,5), (2,2), (2,2), (2,2), (3,4), (2,3), (2,3), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,8), (2,2), (2,4), (13,2), (2,2), (2,2), (2,4), (3,3), (2,2), (2,2), (2,2), (3,4), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,5), (3,4), (2,2), (2,2), (2,2), (3,4), (2,2), (2,3), (2,3), (3,2), (2,2), (2,4), (5,2), (3,3), (2,2), (2,2), (2,4)]
set_option maxRecDepth 8000 in
private lemma chk400 : checkRange 400 w400 = true := by rfl
private def w500 : List (ℕ × ℕ) := [(3,3), (2,2), (2,2), (2,5), (7,2), (2,2), (2,2), (3,2), (3,3), (2,2), (2,2), (2,6), (3,3), (2,3), (2,2), (2,2), (3,3), (2,4), (2,2), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,3), (2,3), (3,2), (2,5), (2,2), (2,2), (3,3), (2,4), (2,2), (2,3), (3,2), (2,2), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,2), (3,5), (2,2), (2,2), (2,3), (3,2), (2,3), (2,3), (2,2), (7,3), (2,2), (2,2), (2,2), (3,2), (2,3), (2,3), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,2), (2,2), (2,4), (3,3), (2,3), (2,2), (2,4), (5,2), (2,2), (2,2), (2,6), (3,3), (2,3), (2,3), (2,2), (3,5), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,2), (2,2), (2,2), (3,4), (2,3), (2,3), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk500 : checkRange 500 w500 = true := by rfl
private def w600 : List (ℕ × ℕ) := [(3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,4), (3,3), (2,6), (2,2), (2,4), (17,2), (2,2), (2,2), (2,2), (3,3), (2,3), (2,2), (2,2), (3,2), (2,5), (2,2), (2,3), (3,2), (2,4), (2,2), (2,2), (3,5), (2,5), (2,2), (2,2), (3,2), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (3,4), (2,3), (2,2), (2,3), (3,2), (2,4), (2,2), (2,5), (5,2), (2,2), (2,2), (2,4), (5,2), (2,2), (2,3), (2,2), (3,3), (2,3), (2,2), (2,2), (3,2), (2,4), (2,2), (2,3), (3,2), (2,4), (2,2), (2,2), (5,3), (2,2), (2,3), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,4), (2,2), (2,2), (5,3), (2,2), (2,2), (2,3), (3,2), (2,2), (2,3), (2,2), (3,3), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk600 : checkRange 600 w600 = true := by rfl
private def w700 : List (ℕ × ℕ) := [(7,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,3), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,2), (2,2), (2,2), (5,2), (2,2), (2,2), (2,3), (3,2), (2,2), (2,3), (2,2), (3,5), (2,3), (2,4), (2,3), (3,2), (2,4), (2,2), (2,2), (3,4), (2,4), (2,2), (2,3), (3,2), (2,2), (2,3), (2,6), (3,3), (2,2), (2,2), (2,4), (3,3), (2,2), (2,2), (2,6), (3,4), (2,2), (2,3), (2,5), (5,2), (2,2), (2,2), (2,2), (3,4), (2,3), (2,2), (2,2), (3,2), (2,4), (2,2), (2,2), (3,2), (2,4), (2,2), (2,2), (3,2), (2,5), (2,2), (2,2), (3,2), (2,5), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (3,4), (2,2), (2,2), (2,3), (3,2), (2,2), (2,2), (2,5), (5,2), (2,2), (2,2), (2,2), (3,4), (2,2), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk700 : checkRange 700 w700 = true := by rfl
private def w800 : List (ℕ × ℕ) := [(3,2), (2,3), (2,2), (2,2), (3,2), (2,4), (2,2), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (3,3), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,5), (5,2), (2,4), (2,2), (2,4), (3,3), (2,4), (2,2), (2,2), (3,4), (2,5), (2,2), (2,2), (3,2), (2,6), (2,2), (2,3), (3,2), (2,5), (2,2), (2,2), (3,4), (2,5), (2,3), (2,3), (3,2), (2,2), (2,4), (2,2), (5,2), (2,3), (2,2), (2,3), (3,2), (3,3), (2,2), (2,5), (7,2), (2,2), (2,2), (2,4), (5,2), (2,2), (2,2), (2,6), (3,4), (2,2), (2,2), (2,2), (3,3), (2,3), (2,2), (2,3), (3,2), (2,4), (2,2), (2,2), (3,4), (2,4), (2,3), (2,3), (3,2), (2,2), (2,2), (2,7), (3,3), (2,2), (2,2), (2,4), (3,3), (2,2), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk800 : checkRange 800 w800 = true := by rfl
private def w900 : List (ℕ × ℕ) := [(7,2), (2,2), (2,2), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,2), (2,2), (2,3), (3,2), (2,3), (2,2), (2,4), (3,3), (2,2), (2,2), (2,2), (3,3), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2), (3,3), (2,3), (2,2), (2,3), (3,2), (2,4), (2,2), (2,5), (11,2), (2,2), (2,2), (2,2), (3,3), (2,3), (2,2), (2,2), (3,2), (2,5), (2,2), (2,2), (3,2), (2,4), (2,2), (2,3), (3,2), (2,2), (2,3), (2,2), (3,5), (2,3), (2,4), (2,2), (3,2), (2,2), (2,2), (2,2), (3,2), (2,3), (2,2), (2,3), (3,2), (2,2), (2,2), (2,4), (7,2), (2,2), (2,2), (2,4), (3,3), (2,2), (2,2), (2,6), (3,4), (2,3), (2,2), (2,2), (3,3), (2,4), (2,2), (2,3), (3,2), (2,2), (2,2), (2,2), (3,3), (2,2), (2,3), (2,3), (3,2), (2,2), (2,2), (2,2)]
set_option maxRecDepth 8000 in
private lemma chk900 : checkRange 900 w900 = true := by rfl
private def w1000 : List (ℕ × ℕ) := [(3,3)]
set_option maxRecDepth 8000 in
private lemma chk1000 : checkRange 1000 w1000 = true := by rfl

private lemma solve_from_range {lo n : ℕ} {W : List (ℕ × ℕ)}
    (hlo : lo ≤ n) (hhi : n < lo + 100) (h108 : 108 < n) (hle : n ≤ 1000)
    (hc : checkRange lo W = true) : 0 < a n := by
  unfold checkRange at hc
  rw [List.all_eq_true] at hc
  have h := hc (n - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (n - lo) = n := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_le | h_gt) | hok
  · omega
  · omega
  · cases hget : W.getD (n - lo) (0, 0) with
    | mk p k =>
      rw [hget] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨hp_le, hp_b⟩, hk2⟩, hu_lt⟩, hsf_b⟩, hnp_b⟩ := hok
      have hp : p.Prime := (isPrime1000_iff hp_le).mp hp_b
      have hpp : IsProperPrimePow (p ^ k) := by
        refine ⟨⟨p, k, hp.prime, by omega, rfl⟩, ?_⟩
        intro hpk
        have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
        rcases hpk.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · have := hp.two_le; omega
        · have hp2 := hp.two_le
          have hlt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [pow_one] at hlt; omega
      have hnsf : IsNonprimeSquarefree (n - p ^ k) := by
        refine ⟨by omega, isSqFree1000_sound (by omega) hsf_b, ?_⟩
        intro hvp
        have := (isPrime1000_iff (by omega)).mpr hvp
        rw [hnp_b] at this; exact absurd this (by decide)
      unfold a
      exact Finset.card_pos.mpr ⟨p ^ k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hnsf⟩⟩

end OMA.P_oeis_a287299_R1_H1

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := by
  intro n h108 hle
  by_cases h_500 : n < 500
  ·
    by_cases h_200 : n < 200
    ·
      by_cases h_100 : n < 100
      ·
        exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk0
      ·
        exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk100
    ·
      by_cases h_300 : n < 300
      ·
        exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk200
      ·
        by_cases h_400 : n < 400
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk300
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk400
  ·
    by_cases h_800 : n < 800
    ·
      by_cases h_600 : n < 600
      ·
        exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk500
      ·
        by_cases h_700 : n < 700
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk600
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk700
    ·
      by_cases h_900 : n < 900
      ·
        exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk800
      ·
        by_cases h_1000 : n < 1000
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk900
        ·
          exact OMA.P_oeis_a287299_R1_H1.solve_from_range (by omega) (by omega) h108 hle OMA.P_oeis_a287299_R1_H1.chk1000
