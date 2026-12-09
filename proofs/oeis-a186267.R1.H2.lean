import OMAReductions.R_oeis_a186267_R1

-- Step oeis-a186267.R1.H2: hypothesis H2 of reduction oeis-a186267.R1
-- Credit: @EN1AK

open OMA.S_oeis_a186267

private lemma f_of_mod_zero {k : ℕ} (hk : k % 3 = 0) : f k = 5 := by
  have h : (k + 2) % 3 = 2 := by omega
  simp [f, h]

private lemma f_of_mod_one {k : ℕ} (hk : k % 3 = 1) : f k = -1 := by
  have h : (k + 2) % 3 = 0 := by omega
  simp [f, h]

private lemma f_of_mod_two {k : ℕ} (hk : k % 3 = 2) : f k = 1 := by
  have h : (k + 2) % 3 = 1 := by omega
  simp [f, h]

private lemma dvd_natAbs_of_int_dvd {d : ℕ} {z : ℤ} (h : (d : ℤ) ∣ z) :
    d ∣ z.natAbs := by
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht hlen htest
  have hs3 : 3 ≤ 3 * Nat.sqrt (t + 6) := by
    have h : 3 ≤ Nat.sqrt (t + 6) := Nat.le_sqrt.mpr (by omega)
    omega

  /- A divisor caught in any of the three coprimality tests must be one. -/
  have exclude (o d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
      (hbound : q * d ≤ 3 * Nat.sqrt (t + 6))
      (hphase : f (t - q * d + 1) = (o : ℤ) - 1)
      (hdvd : d ∣ t + o) : d = 1 := by
    have hqt : q * d ≤ t := by omega
    have hcast : ((t - q * d + 1 : ℕ) : ℤ) = (t : ℤ) - (q * d : ℕ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hqt]
    obtain ⟨a, ha⟩ := hdvd
    have haZ : (t : ℤ) + (o : ℤ) = (d : ℤ) * (a : ℤ) := by
      exact_mod_cast ha
    have hz : (d : ℤ) ∣ (((t - q * d + 1 : ℕ) : ℤ) + f (t - q * d + 1)) := by
      rw [hcast, hphase]
      refine ⟨(a : ℤ) - (q : ℤ), ?_⟩
      push_cast
      linear_combination haZ
    exact Nat.eq_one_of_dvd_coprimes (htest (q * d) (Nat.mul_pos hq hd) hbound)
      (dvd_mul_left d q) (dvd_natAbs_of_int_dvd hz)

  have htmod : t % 3 = 2 := by
    have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have hk : (t - 1 * 3 + 1) % 3 = 1 := by omega
      have hd : 3 ∣ t := Nat.dvd_of_mod_eq_zero hr
      have h := exclude 0 3 1 (by decide) (by decide) (by simpa using hs3)
        (by simpa using f_of_mod_one hk) (by simpa using hd)
      norm_num at h
    · have hk : (t - 1 * 3 + 1) % 3 = 2 := by omega
      have hd : 3 ∣ t + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have h := exclude 2 3 1 (by decide) (by decide) (by simpa using hs3)
        (by simpa using f_of_mod_two hk) hd
      norm_num at h
    · exact hr

  /- Multiplying a non-multiple of three by one of `1,2,3` hits any desired residue. -/
  have choose_q (d s : ℕ) (hd : d % 3 ≠ 0) (hs : s ≤ 2) :
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 3 ∧ (q * d) % 3 = s := by
    have hdr : d % 3 = 1 ∨ d % 3 = 2 := by omega
    have hsr : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hdr with hdr | hdr
    · rcases hsr with rfl | rfl | rfl
      · exact ⟨3, by decide, by decide, by simp⟩
      · exact ⟨1, by decide, by decide, by simp [hdr]⟩
      · exact ⟨2, by decide, by decide, by simp [Nat.mul_mod, hdr]⟩
    · rcases hsr with rfl | rfl | rfl
      · exact ⟨3, by decide, by decide, by simp⟩
      · exact ⟨2, by decide, by decide, by simp [Nat.mul_mod, hdr]⟩
      · exact ⟨1, by decide, by decide, by simp [hdr]⟩

  have h3zero : ¬ 3 ∣ t := by
    rintro ⟨a, ha⟩
    omega
  have h3two : ¬ 3 ∣ t + 2 := by
    rintro ⟨a, ha⟩
    omega
  have h3six : ¬ 3 ∣ t + 6 := by
    rintro ⟨a, ha⟩
    omega

  have prime_offset (o r : ℕ) (ho : o ≤ 6) (hr : r ≤ 2) (hnot3 : ¬ 3 ∣ t + o)
      (hf : ∀ k : ℕ, k % 3 = r → f k = (o : ℤ) - 1) : (t + o).Prime := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hdsqrt hdvd
    have hd3 : d % 3 ≠ 0 := by
      intro hzero
      exact hnot3 ((Nat.dvd_of_mod_eq_zero hzero).trans hdvd)
    have hdst : d ≤ Nat.sqrt (t + 6) :=
      hdsqrt.trans (Nat.sqrt_le_sqrt (by omega))
    let s := (t + 1 + 3 - r) % 3
    obtain ⟨q, hq, hq3, hqm⟩ := choose_q d s hd3 (by dsimp [s]; omega)
    have hbound : q * d ≤ 3 * Nat.sqrt (t + 6) := by
      calc
        q * d ≤ 3 * d := Nat.mul_le_mul_right d hq3
        _ ≤ 3 * Nat.sqrt (t + 6) := Nat.mul_le_mul_left 3 hdst
    have hqt : q * d ≤ t := by omega
    have hk : (t - q * d + 1) % 3 = r := by
      dsimp [s] at hqm
      omega
    have hdone := exclude o d q (by omega) hq hbound (hf _ hk) hdvd
    omega

  exact ⟨prime_offset 0 1 (by decide) (by decide) h3zero
      (fun k hk => by simpa using f_of_mod_one hk),
    prime_offset 2 2 (by decide) (by decide) h3two
      (fun k hk => by simpa using f_of_mod_two hk),
    prime_offset 6 0 (by decide) (by decide) h3six
      (fun k hk => by simpa using f_of_mod_zero hk)⟩
