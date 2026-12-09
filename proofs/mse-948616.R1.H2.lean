import OMAReductions.R_mse_948616_R1

/-!
# Non-squarefree obstruction for `a^(n-d) ≡ a (mod n)` (`mse-948616.R1.H2`)

If `d + 1` is not squarefree, there exists `r ≥ 2` with `r ^ 2 ∣ d + 1`.
For any proper multiple `n ≠ d + 1` of `d + 1` satisfying `Valid d n`, we have
`n ≥ 2 * (d + 1)`, so `n - d ≥ 2`, while `r ^ 2 ∣ n`. Evaluating the congruence
`a ^ (n - d) ≡ a [ZMOD n]` at `a = r` yields `r ^ 2 ∣ r - r ^ (n - d)` and hence
`r ^ 2 ∣ r`, contradicting `r ≥ 2`.
-/

theorem OMA.solution : OMA.R_mse_948616_R1.H2 := by
  intro d hnsq n hdvd hne hvalid
  rcases hdvd with ⟨k, rfl⟩
  have hk_ge2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · have hle := hvalid.1
      simp at hle
    · exact absurd (mul_one (d + 1)) hne
    · omega
  have hexp : 2 ≤ (d + 1) * k - d := by
    have : 2 * (d + 1) ≤ (d + 1) * k := by nlinarith
    omega
  rw [Squarefree] at hnsq
  push Not at hnsq
  obtain ⟨r, hrr, hnu⟩ := hnsq
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    simp at hrr
  have hr_ne1 : r ≠ 1 := by
    rintro rfl
    exact hnu isUnit_one
  have hr_ge2 : 2 ≤ r := by omega
  have hr2_n : r ^ 2 ∣ (d + 1) * k := by
    rw [sq]
    exact dvd_mul_of_dvd_left hrr k
  have hr2_n_int : ((r : ℤ) ^ 2) ∣ (((d + 1) * k : ℕ) : ℤ) := by
    have hcast : ((r ^ 2 : ℕ) : ℤ) ∣ (((d + 1) * k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hr2_n
    simpa [Nat.cast_pow] using hcast
  have hmod : (r : ℤ) ^ ((d + 1) * k - d) ≡ (r : ℤ) [ZMOD (((d + 1) * k : ℕ) : ℤ)] :=
    hvalid.2 (r : ℤ)
  have hsub : (((d + 1) * k : ℕ) : ℤ) ∣ (r : ℤ) - (r : ℤ) ^ ((d + 1) * k - d) :=
    Int.modEq_iff_dvd.mp hmod
  have hr2_sub : ((r : ℤ) ^ 2) ∣ (r : ℤ) - (r : ℤ) ^ ((d + 1) * k - d) :=
    dvd_trans hr2_n_int hsub
  have hr2_pow : ((r : ℤ) ^ 2) ∣ (r : ℤ) ^ ((d + 1) * k - d) :=
    pow_dvd_pow (r : ℤ) hexp
  have hr2_r_int : ((r : ℤ) ^ 2) ∣ (r : ℤ) := by
    simpa [sub_add_cancel] using dvd_add hr2_sub hr2_pow
  have hr2_r : r ^ 2 ∣ r := by
    apply Int.natCast_dvd_natCast.mp
    simpa [Nat.cast_pow] using hr2_r_int
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd (by omega) hr2_r
  nlinarith
