import OMAReductions.R_oeis_a007675_R2

namespace OMA.P_oeis_a007675_R2_H1


private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrime500 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 23) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrime500_iff {v : ℕ} (hv : v ≤ 500) : isPrime500 v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrime500, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 23 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrime500, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      rcases hv_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def primMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => if isPrime500 k then (primMod m k * k) % m else primMod m k

private lemma prod_filter_range_mod (m : ℕ) :
    ∀ k ≤ 501, ((Finset.range k).filter Nat.Prime).prod id % m = primMod m k
  | 0, _ => by simp [primMod]
  | k + 1, hle => by
    rw [Finset.range_add_one, Finset.filter_insert]
    have hiff : isPrime500 k = true ↔ k.Prime := isPrime500_iff (by omega)
    by_cases hk : k.Prime
    · have hnot : k ∉ (Finset.range k).filter Nat.Prime := by simp
      rw [if_pos hk, Finset.prod_insert hnot, id_eq, mul_comm, Nat.mul_mod,
        prod_filter_range_mod m k (by omega)]
      simp only [primMod, hiff.mpr hk, ↓reduceIte]
      rw [Nat.mul_mod_mod]
    · have hf : isPrime500 k = false := by
        cases h : isPrime500 k
        · rfl
        · exact absurd (hiff.mp h) hk
      rw [if_neg hk, prod_filter_range_mod m k (by omega)]
      simp [primMod, hf]

private lemma primorial_mod {p m : ℕ} (hp : p ≤ 500) :
    OMA.S_oeis_a007675.primorial p % m = primMod m (p + 1) :=
  prod_filter_range_mod m (p + 1) (by omega)

private lemma primorial_pos {p : ℕ} : 1 ≤ OMA.S_oeis_a007675.primorial p := by
  unfold OMA.S_oeis_a007675.primorial
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
  rw [Finset.mem_filter] at hq
  exact hq.2.ne_zero

private def checkQAux (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | p, acc, steps + 1 =>
    let acc' := if isPrime500 p then (acc * p) % m else acc
    (!isPrime500 p || (decide (acc' ≠ 1) && decide (acc' ≠ m - 1))) &&
    checkQAux m (p + 1) acc' steps

private lemma checkQAux_sound (m : ℕ) :
    ∀ steps k, checkQAux m k (primMod m k) steps = true →
      ∀ p, k ≤ p → p < k + steps → isPrime500 p = true →
        primMod m (p + 1) ≠ 1 ∧ primMod m (p + 1) ≠ m - 1
  | 0, _, _, _, hk1, hk2, _ => by omega
  | steps + 1, k, h, p, hk1, hk2, hp => by
    simp only [checkQAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    have hstep : (if isPrime500 k then (primMod m k * k) % m else primMod m k) = primMod m (k + 1) := rfl
    rw [hstep] at h
    by_cases heq : p = k
    · subst heq
      rcases h.1 with hf | hok
      · rw [hp] at hf; exact absurd hf (by decide)
      · exact hok
    · exact checkQAux_sound m steps (k + 1) h.2 p (by omega) (by omega) hp

private def checkRange (lo : ℕ) : Bool :=
  (List.range 100).all fun d =>
    let q := lo + d
    decide (500 < q) || !isPrime500 q || checkQAux (q * q) 0 (1 % (q * q)) q

set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk100 : checkRange 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk200 : checkRange 200 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk300 : checkRange 300 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk400 : checkRange 400 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk500 : checkRange 500 = true := by rfl

private lemma solve_from_range {lo q p : ℕ} (hlo : lo ≤ q) (hhi : q < lo + 100)
    (hq : q.Prime) (hq500 : q ≤ 500) (hp : p.Prime) (hpq : p < q)
    (hc : checkRange lo = true) :
    ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p - 1) ∧ ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p + 1) := by
  unfold checkRange at hc
  rw [List.all_eq_true] at hc
  have h := hc (q - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (q - lo) = q := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hqb : isPrime500 q = true := (isPrime500_iff hq500).mpr hq
  have hpb : isPrime500 p = true := (isPrime500_iff (by omega)).mpr hp
  have haux : checkQAux (q * q) 0 (primMod (q * q) 0) q = true := by
    rcases h with (hgt | hf) | hok
    · omega
    · rw [hqb] at hf; exact absurd hf (by decide)
    · exact hok
  obtain ⟨hne1, hnem1⟩ := checkQAux_sound (q * q) q 0 haux p (by omega) (by omega) hpb
  have hmod := primorial_mod (p := p) (m := q * q) (by omega)
  have hq2 : 2 ≤ q := hq.two_le
  have hm4 : 4 ≤ q * q := by nlinarith
  have hpos : 1 ≤ OMA.S_oeis_a007675.primorial p := primorial_pos
  constructor
  · intro hdvd
    have h0 : (OMA.S_oeis_a007675.primorial p - 1) % (q * q) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 : OMA.S_oeis_a007675.primorial p % (q * q) = 1 := by
      have : OMA.S_oeis_a007675.primorial p = (OMA.S_oeis_a007675.primorial p - 1) + 1 := by omega
      rw [this, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h1
    exact hne1 h1
  · intro hdvd
    have h0 : (OMA.S_oeis_a007675.primorial p + 1) % (q * q) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 : OMA.S_oeis_a007675.primorial p % (q * q) = q * q - 1 := by
      have hadd := Nat.add_mod (OMA.S_oeis_a007675.primorial p) 1 (q * q)
      rw [h0, Nat.mod_eq_of_lt (show 1 < q * q by omega)] at hadd
      have hlt := Nat.mod_lt (OMA.S_oeis_a007675.primorial p) (show 0 < q * q by omega)
      have hmod_ne0 : OMA.S_oeis_a007675.primorial p % (q * q) + 1 = q * q := by
        by_contra hne
        have hlt2 : OMA.S_oeis_a007675.primorial p % (q * q) + 1 < q * q := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hadd
        omega
      omega
    rw [hmod] at h1
    exact hnem1 h1

end OMA.P_oeis_a007675_R2_H1

theorem OMA.solution : OMA.R_oeis_a007675_R2.H1 := by
  intro q hq hq500 p hp hpq
  by_cases c1 : q < 300
  · by_cases c2 : q < 100
    · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) c2 hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk0
    · by_cases c3 : q < 200
      · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) c3 hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk100
      · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) c1 hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk200
  · by_cases c2 : q < 400
    · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) c2 hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk300
    · by_cases c3 : q < 500
      · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) c3 hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk400
      · exact OMA.P_oeis_a007675_R2_H1.solve_from_range (by omega) (by omega) hq hq500 hp hpq OMA.P_oeis_a007675_R2_H1.chk500
