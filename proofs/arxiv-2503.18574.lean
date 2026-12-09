import OMAStatements.S_arxiv_2503_18574

open OMA.S_arxiv_2503_18574

private lemma two_dvd_countUpTo : ∀ (m n : ℕ), 0 < n → (2 : ℤ) ∣ countUpTo m n := by
  intro m
  induction m with
  | zero =>
    intro n hn
    simp [countUpTo, hn.ne']
  | succ m ih =>
    intro n hn
    simp only [countUpTo]
    split_ifs
    · exact dvd_add (ih n hn) (dvd_mul_right 2 _)
    · exact ih n hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro h
  obtain ⟨c, _, hc_mod, hn⟩ := h 1 le_rfl
  have h1 := hn 1
  have hc_even : (2 : ℤ) ∣ c := by
    have h8 : (8 : ℤ) ∣ c := Int.modEq_zero_iff_dvd.mp hc_mod
    exact dvd_trans (by decide : (2 : ℤ) ∣ 8) h8
  have hmod_dvd : (2 ^ (7 * 1 + 12) : ℤ) ∣
      (overpartitionCount (2 ^ (1 + 4) * 1) -
        c * overpartitionCount (2 ^ (1 + 3) * 1) + c - 1) :=
    Int.modEq_zero_iff_dvd.mp h1
  have h2_dvd_all : (2 : ℤ) ∣
      (overpartitionCount (2 ^ (1 + 4) * 1) -
        c * overpartitionCount (2 ^ (1 + 3) * 1) + c - 1) :=
    dvd_trans (dvd_pow_self (2 : ℤ) (by decide)) hmod_dvd
  have hA : (2 : ℤ) ∣ overpartitionCount (2 ^ (1 + 4) * 1) :=
    two_dvd_countUpTo _ _ (by decide)
  have hB : (2 : ℤ) ∣ overpartitionCount (2 ^ (1 + 3) * 1) :=
    two_dvd_countUpTo _ _ (by decide)
  have h_even : (2 : ℤ) ∣
      (overpartitionCount (2 ^ (1 + 4) * 1) -
        c * overpartitionCount (2 ^ (1 + 3) * 1) + c) :=
    dvd_add (dvd_sub hA (dvd_mul_of_dvd_right hB c)) hc_even
  have h1_dvd : (2 : ℤ) ∣ (1 : ℤ) := by
    have hsub := dvd_sub h_even h2_dvd_all
    simpa using hsub
  omega
