import OMAReductions.R_oeis_a099143_R1_H1_R1

/-! If `m` is prime and both `k` and `k + 6` first divide `m!` at index `m`, then `m` divides
both `k` and `k + 6` (otherwise `k` is coprime to `m` and already divides `(m-1)!`).
Hence `m ∣ 6`, so `m ≤ 3`, and then `k + 6 ≤ m! ≤ 6` contradicts `1 ≤ k`. -/

theorem OMA.solution : OMA.R_oeis_a099143_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a099143_R1_H1_R1.H1
  intro k m hk _ hm h1 h2 n1 n2
  have m2 := hm.two_le
  have step : Nat.factorial m = m * Nat.factorial (m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have key : ∀ j : ℕ, j ∣ Nat.factorial m → ¬ j ∣ Nat.factorial (m-1) → m ∣ j := by
    intro j hj hn
    by_contra hmj
    have cp : j.Coprime m := (hm.coprime_iff_not_dvd.mpr hmj).symm
    rw [step] at hj
    exact hn (cp.dvd_of_dvd_mul_left hj)
  have a := key k h1 n1
  have b := key (k+6) h2 n2
  have d : m ∣ 6 := by simpa using Nat.dvd_sub b a
  have m6 : m ≤ 6 := Nat.le_of_dvd (by decide) d
  interval_cases m
  · have h := Nat.le_of_dvd (Nat.factorial_pos _) h2
    rw [show Nat.factorial 2 = 2 by rfl] at h
    omega
  · have h := Nat.le_of_dvd (Nat.factorial_pos _) h2
    rw [show Nat.factorial 3 = 6 by rfl] at h
    omega
  · exact absurd hm (by decide)
  · omega
  · exact absurd hm (by decide)
