import OMAReductions.R_oeis_a154404_R1

namespace OMA.P_oeis_a154404_R1_H1

open OMA.S_oeis_a154404

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime200 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 14) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime200_sound {v : ℕ} (hv : v ≤ 200) (h : isPrime200 v = true) : v.Prime := by
  simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 14 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def fibPairs : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (4, 3), (5, 5), (6, 8), (7, 13), (8, 21), (9, 34), (10, 55), (11, 89), (12, 144)]

private def catPairs : List (ℕ × ℕ) :=
  [(1, 1), (2, 2), (3, 5), (4, 14), (5, 42), (6, 132)]

private lemma fibPairs_sound : ∀ x ∈ fibPairs, 2 ≤ x.1 ∧ x.1 ≤ x.2 + 1 ∧ Nat.fib x.1 = x.2 := by
  intro x hx
  simp only [fibPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by omega, by omega, by decide⟩

private lemma cat_1 : catalan 1 = 1 := by simp [catalan]
private lemma cat_2 : catalan 2 = 2 := by simp [catalan, Fin.sum_univ_two, cat_1]
private lemma cat_3 : catalan 3 = 5 := by simp [catalan, Fin.sum_univ_three, cat_1, cat_2]
private lemma cat_4 : catalan 4 = 14 := by simp [catalan, Fin.sum_univ_four, cat_1, cat_2, cat_3]
private lemma cat_5 : catalan 5 = 42 := by simp [catalan, Fin.sum_univ_five, cat_1, cat_2, cat_3, cat_4]
private lemma cat_6 : catalan 6 = 132 := by simp [catalan, Fin.sum_univ_six, cat_1, cat_2, cat_3, cat_4, cat_5]

private lemma catPairs_sound : ∀ x ∈ catPairs, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ catalan x.1 = x.2 := by
  intro x hx
  simp only [catPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, by omega, cat_1⟩
  · exact ⟨by omega, by omega, cat_2⟩
  · exact ⟨by omega, by omega, cat_3⟩
  · exact ⟨by omega, by omega, cat_4⟩
  · exact ⟨by omega, by omega, cat_5⟩
  · exact ⟨by omega, by omega, cat_6⟩

private def checkAll : Bool :=
  (List.range 201).all fun n =>
    decide (n ≤ 4) ||
      fibPairs.any fun fs =>
        catPairs.any fun ct =>
          decide (fs.2 + ct.2 + 3 ≤ n) &&
          isPrime200 (n - fs.2 - ct.2) &&
          decide ((n - fs.2 - ct.2) % 2 = 1)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a154404_R1_H1

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hle h4
  have hchk := OMA.P_oeis_a154404_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a154404_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with hle4 | ⟨fs, hfs, ct, hct, ⟨hle_sum, hp_b⟩, hodd_mod⟩
  · omega
  · obtain ⟨hs2, hs_le, hfib⟩ := OMA.P_oeis_a154404_R1_H1.fibPairs_sound fs hfs
    obtain ⟨ht1, ht_le, hcat⟩ := OMA.P_oeis_a154404_R1_H1.catPairs_sound ct hct
    set p := n - fs.2 - ct.2
    have hp : p.Prime := OMA.P_oeis_a154404_R1_H1.isPrime200_sound (by omega) hp_b
    have hodd : Odd p := ⟨p / 2, by omega⟩
    unfold OMA.S_oeis_a154404.a
    refine Finset.card_pos.mpr ⟨(p, fs.1, ct.1), ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    refine ⟨⟨by omega, ⟨hs2, by omega⟩, ⟨ht1, by omega⟩⟩, hp, hodd, ?_⟩
    rw [hfib, hcat]
    omega
