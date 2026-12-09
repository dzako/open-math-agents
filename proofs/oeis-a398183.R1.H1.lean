import OMAReductions.R_oeis_a398183_R1

namespace OMA.P_oeis_a398183_R1_H1

open OMA.S_oeis_a398183

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrime400 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 20) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime400_sound {v : ℕ} (hv : v ≤ 400) (h : isPrime400 v = true) : v.Prime := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 20 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def isPartner (n p : ℕ) : Bool :=
  decide (p ≤ n) && isPrime400 p && isPrime400 (2 * n - p)

private def checkAll : Bool :=
  (List.range 201).all fun n =>
    decide (n < 3) || decide (n = 3) || decide (n = 4) || decide (n = 6) ||
      (List.range (n + 1)).any fun p =>
        isPartner n p &&
          (List.range (n + 1)).any fun q =>
            decide (p < q) && isPartner n q

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

private lemma no_two_3 : ¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner 3 p ∧ hasGoldbachPartner 3 q := by
  rintro ⟨p, q, hlt, ⟨hp_le, hp, hp2⟩, ⟨hq_le, hq, hq2⟩⟩
  have hp2' : 2 ≤ p := hp.two_le
  interval_cases p
  · norm_num at hp2
  · omega

private lemma no_two_4 : ¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner 4 p ∧ hasGoldbachPartner 4 q := by
  rintro ⟨p, q, hlt, ⟨hp_le, hp, hp2⟩, ⟨hq_le, hq, hq2⟩⟩
  have hp2' : 2 ≤ p := hp.two_le
  have hq2' : 2 ≤ q := hq.two_le
  interval_cases p <;> interval_cases q
  all_goals first | omega | exact absurd hp (by decide) | exact absurd hp2 (by decide) | exact absurd hq (by decide) | exact absurd hq2 (by decide)

private lemma no_two_6 : ¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner 6 p ∧ hasGoldbachPartner 6 q := by
  rintro ⟨p, q, hlt, ⟨hp_le, hp, hp2⟩, ⟨hq_le, hq, hq2⟩⟩
  have hp2' : 2 ≤ p := hp.two_le
  have hq2' : 2 ≤ q := hq.two_le
  interval_cases p <;> interval_cases q
  all_goals first | omega | exact absurd hp (by decide) | exact absurd hp2 (by decide) | exact absurd hq (by decide) | exact absurd hq2 (by decide)

end OMA.P_oeis_a398183_R1_H1

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 := by
  intro n hle h3
  by_cases hexc : n = 3 ∨ n = 4 ∨ n = 6
  · constructor
    · intro _; exact hexc
    · intro _
      rcases hexc with rfl | rfl | rfl
      · exact OMA.P_oeis_a398183_R1_H1.no_two_3
      · exact OMA.P_oeis_a398183_R1_H1.no_two_4
      · exact OMA.P_oeis_a398183_R1_H1.no_two_6
  · constructor
    · intro hno
      exfalso
      have hchk := OMA.P_oeis_a398183_R1_H1.checkAll_eq
      unfold OMA.P_oeis_a398183_R1_H1.checkAll at hchk
      rw [List.all_eq_true] at hchk
      have h1 := hchk n (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
        OMA.P_oeis_a398183_R1_H1.isPartner] at h1
      rcases h1 with (((h_lt3 | h_3) | h_4) | h_6) | ⟨p, _, ⟨⟨hple, hpp⟩, hpp2⟩, q, _, hlt, ⟨hqle, hqp⟩, hqp2⟩
      · omega
      · exact hexc (Or.inl h_3)
      · exact hexc (Or.inr (Or.inl h_4))
      · exact hexc (Or.inr (Or.inr h_6))
      · exact hno ⟨p, q, hlt,
          ⟨hple, OMA.P_oeis_a398183_R1_H1.isPrime400_sound (by omega) hpp,
                 OMA.P_oeis_a398183_R1_H1.isPrime400_sound (by omega) hpp2⟩,
          ⟨hqle, OMA.P_oeis_a398183_R1_H1.isPrime400_sound (by omega) hqp,
                 OMA.P_oeis_a398183_R1_H1.isPrime400_sound (by omega) hqp2⟩⟩
    · intro h; exact absurd h hexc
