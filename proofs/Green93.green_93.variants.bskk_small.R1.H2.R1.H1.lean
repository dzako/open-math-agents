import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1

/-!
# Proof of Green93.green_93.variants.bskk_small.R1.H2.R1.H1

Analytic bound for the Fourier sum over `Finset.range Q` with `Q * R = 210`, `1 < Q`, `l < R`,
and `1 ≤ M ≤ 33`:
- `ζ = exp (I * (π / 105))` is a primitive 210th root of unity.
- For `m ∈ Ico 1 210`, `ζ ^ m ≠ 1` and `‖ζ ^ m‖ = 1`, so `‖1 + ζ ^ m‖ < 2` and hence
  `‖(∑ j ∈ range (M + 1), (ζ ^ m) ^ j) / (M + 1)‖ < 1`.
- Taking `c < 1` to be the maximum over `Ico 1 210`, at most one `k ∈ range Q` has
  `210 ∣ k * R + l * Q` (contributing `1`), while all other `k` contribute at most `c ^ s`.
- Choosing `γ = 1 / 2` and `s ≥ 2` large enough so `1 + 210 * c ^ s < √2 ≤ √Q = Q ^ (1 - 1/2)`.
-/

namespace OMA.P_Green93_green_93_variants_bskk_small_R1_H2_R1_H1

open Finset

private noncomputable def zeta : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))

private lemma zeta_norm : ‖zeta‖ = 1 := by
  rw [zeta, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 105)

private lemma zeta_pow_210 : zeta ^ 210 = 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  have h : ((210 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_pow_mod (n : ℕ) : zeta ^ n = zeta ^ (n % 210) := by
  conv_lhs => rw [← Nat.div_add_mod n 210]
  rw [pow_add, pow_mul, zeta_pow_210, one_pow, one_mul]

private lemma zeta_pow_ne_one {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 210) : zeta ^ m ≠ 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : ((m : ℂ) / 105) * (↑Real.pi * Complex.I) = (2 * (k : ℂ)) * (↑Real.pi * Complex.I) := by
    calc ((m : ℂ) / 105) * (↑Real.pi * Complex.I)
        = (m : ℂ) * (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) := by push_cast; ring
      _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      _ = (2 * (k : ℂ)) * (↑Real.pi * Complex.I) := by ring
  have h2 : (m : ℂ) / 105 = 2 * (k : ℂ) := mul_right_cancel₀ (mul_ne_zero hpi hI) h1
  have h3 : (m : ℤ) = 210 * k := by
    have h2' : (m : ℂ) = (210 * k : ℤ) := by
      push_cast
      linear_combination 105 * h2
    exact_mod_cast h2'
  omega

private lemma norm_one_add_lt_two {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : ‖1 + z‖ < 2 := by
  by_contra h
  push Not at h
  have hsq : (4 : ℝ) ≤ ‖1 + z‖ ^ 2 := by nlinarith
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at this
    nlinarith
  have h1z : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_eq_norm_sq (1 + z)
    rw [Complex.normSq_apply] at this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at this
    nlinarith
  rw [h1z] at hsq
  have hre : 1 ≤ z.re := by nlinarith
  have him : z.im = 0 := by nlinarith
  have hre1 : z.re = 1 := by nlinarith
  exact hne (Complex.ext hre1 him)

private lemma avg_norm_lt_one {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖(∑ j ∈ Finset.range (M + 1), z ^ j) / ((M + 1 : ℕ) : ℂ)‖ < 1 := by
  have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  rw [norm_div, Complex.norm_natCast, div_lt_one hMpos]
  have hsplit : Finset.range (M + 1) = {0, 1} ∪ Finset.Ico 2 (M + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      Finset.mem_range]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (M + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h01 : ∑ j ∈ ({0, 1} : Finset ℕ), z ^ j = 1 + z := by
    rw [Finset.sum_pair (by decide)]
    simp
  rw [h01]
  have htri : ‖1 + z + ∑ j ∈ Finset.Ico 2 (M + 1), z ^ j‖ ≤
      ‖1 + z‖ + ‖∑ j ∈ Finset.Ico 2 (M + 1), z ^ j‖ := norm_add_le _ _
  have htail : ‖∑ j ∈ Finset.Ico 2 (M + 1), z ^ j‖ ≤ (M - 1 : ℝ) := by
    calc ‖∑ j ∈ Finset.Ico 2 (M + 1), z ^ j‖
        ≤ ∑ j ∈ Finset.Ico 2 (M + 1), ‖z ^ j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Ico 2 (M + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_pow, hz, one_pow]
      _ = ((Finset.Ico 2 (M + 1)).card : ℝ) := by simp
      _ = (M - 1 : ℝ) := by
          rw [Nat.card_Ico]
          have : M + 1 - 2 = M - 1 := by omega
          rw [this, Nat.cast_sub hM]
          simp
  have h2 := norm_one_add_lt_two hz hne
  have hcast : ((M + 1 : ℕ) : ℝ) = 2 + (M - 1 : ℝ) := by
    push_cast
    ring
  linarith

theorem main : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H1 := by
  intro M hM1 _hM33
  let f : ℕ → ℝ := fun m =>
    ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ m) ^ j) / ((M + 1 : ℕ) : ℂ)‖
  have hne_ico : (Finset.Ico 1 210).Nonempty := ⟨1, by decide⟩
  let c : ℝ := (Finset.Ico 1 210).sup' hne_ico f
  have hc0 : 0 ≤ c :=
    le_trans (norm_nonneg _) (Finset.le_sup' f (show 1 ∈ Finset.Ico 1 210 by decide))
  have hc1 : c < 1 := by
    rw [Finset.sup'_lt_iff]
    intro m hm
    rw [Finset.mem_Ico] at hm
    exact avg_norm_lt_one hM1 (by rw [norm_pow, zeta_norm, one_pow]) (zeta_pow_ne_one hm.1 hm.2)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have hpos : (0 : ℝ) < (Real.sqrt 2 - 1) / 210 := by
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rcases (Metric.tendsto_atTop.mp htend) ((Real.sqrt 2 - 1) / 210) hpos with ⟨N, hN⟩
  let s : ℕ := max N 2
  refine ⟨s, le_trans (by decide : 1 ≤ 2) (le_max_right N 2), 1 / 2, le_rfl, ?_, ?_⟩
  · have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast le_max_right N 2
    linarith
  · intro Q R l hQR hQ1 hlR
    have hs_pow : c ^ s < (Real.sqrt 2 - 1) / 210 := by
      have h := hN s (le_max_left N 2)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hc0 s)] at h
      exact h
    let S0 := (Finset.range Q).filter (fun k => 210 ∣ k * R + l * Q)
    let S1 := (Finset.range Q).filter (fun k => ¬ 210 ∣ k * R + l * Q)
    have hsplit_sum :
        (∑ k ∈ Finset.range Q,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) =
        (∑ k ∈ S0,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) +
        (∑ k ∈ S1,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) := by
      simpa [S0, S1] using (Finset.sum_filter_add_sum_filter_not (Finset.range Q)
        (fun k => 210 ∣ k * R + l * Q)
        (fun k => ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s)).symm
    change (∑ k ∈ Finset.range Q,
      ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) < _
    rw [hsplit_sum]
    have hS0_card : S0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k1 hk1 k2 hk2
      simp only [S0, Finset.mem_filter, Finset.mem_range] at hk1 hk2
      have hRpos : 0 < R := by
        by_contra hR0
        have : R = 0 := by omega
        rw [this, mul_zero] at hQR
        omega
      have hdvd : (Q : ℤ) * (R : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) * (R : ℤ) := by
        have h1 : (210 : ℤ) ∣ (k1 : ℤ) * R + l * Q := Int.ofNat_dvd.mpr hk1.2
        have h2 : (210 : ℤ) ∣ (k2 : ℤ) * R + l * Q := Int.ofNat_dvd.mpr hk2.2
        have hQRz : (210 : ℤ) = (Q : ℤ) * (R : ℤ) := by exact_mod_cast hQR.symm
        rw [← hQRz]
        have heq : ((k1 : ℤ) - (k2 : ℤ)) * R = (k1 * R + l * Q) - (k2 * R + l * Q) := by ring
        rw [heq]
        exact Int.dvd_sub h1 h2
      have hdvdQ : (Q : ℤ) ∣ (k1 : ℤ) - (k2 : ℤ) :=
        Int.dvd_of_mul_dvd_mul_right (by positivity) hdvd
      rcases hdvdQ with ⟨t, ht⟩
      have hk1' : (k1 : ℤ) < Q := Int.ofNat_lt.mpr hk1.1
      have hk2' : (k2 : ℤ) < Q := Int.ofNat_lt.mpr hk2.1
      by_contra hne
      have h_abs : (Q : ℤ) * |t| = |(k1 : ℤ) - k2| := by
        rw [ht, abs_mul, abs_of_nonneg (Int.natCast_nonneg Q)]
      have ht_pos : 1 ≤ |t| := by
        by_cases ht0 : t = 0
        · subst ht0; simp at ht; omega
        · have := abs_pos.mpr ht0; omega
      have h_lt : |(k1 : ℤ) - k2| < Q := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      nlinarith
    have hterm_le_one : ∀ k : ℕ,
        ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s ≤ 1 := by
      intro k
      have h1 : ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ≤ 1 := by
        have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
        rw [norm_div, Complex.norm_natCast, div_le_one hMpos]
        calc ‖∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j‖
            ≤ ∑ j ∈ Finset.range (M + 1), ‖(zeta ^ (k * R + l * Q)) ^ j‖ := norm_sum_le _ _
          _ = ∑ _j ∈ Finset.range (M + 1), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_pow, norm_pow, zeta_norm, one_pow, one_pow]
          _ = ((M + 1 : ℕ) : ℝ) := by simp
      exact pow_le_one₀ (norm_nonneg _) h1
    have hS0_sum :
        (∑ k ∈ S0,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) ≤ 1 := by
      calc (∑ k ∈ S0,
            ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s)
          ≤ ∑ _k ∈ S0, (1 : ℝ) := Finset.sum_le_sum fun k _ => hterm_le_one k
        _ = (S0.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hS0_card
    have hS1_sum :
        (∑ k ∈ S1,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s) ≤
          210 * c ^ s := by
      have hterm_le_c : ∀ k ∈ S1,
          ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s ≤ c ^ s := by
        intro k hk
        simp only [S1, Finset.mem_filter, Finset.mem_range] at hk
        have hmod_pos : 1 ≤ (k * R + l * Q) % 210 := by
          have : (k * R + l * Q) % 210 ≠ 0 := fun h0 => hk.2 (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hmod_lt : (k * R + l * Q) % 210 < 210 := Nat.mod_lt _ (by decide)
        have hle : ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ≤ c := by
          rw [zeta_pow_mod]
          exact Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hmod_pos, hmod_lt⟩)
        exact pow_le_pow_left₀ (norm_nonneg _) hle s
      have hS1_card : S1.card ≤ 210 := by
        have hleQ : S1.card ≤ Q := by
          calc S1.card ≤ (Finset.range Q).card := Finset.card_filter_le _ _
            _ = Q := Finset.card_range Q
        have hQ210 : Q ≤ 210 := by
          have hRpos : 0 < R := by
            by_contra hR0
            have : R = 0 := by omega
            rw [this, mul_zero] at hQR
            omega
          nlinarith
        exact le_trans hleQ hQ210
      calc (∑ k ∈ S1,
            ‖(∑ j ∈ Finset.range (M + 1), (zeta ^ (k * R + l * Q)) ^ j) / ((M + 1 : ℕ) : ℂ)‖ ^ s)
          ≤ ∑ _k ∈ S1, c ^ s := Finset.sum_le_sum hterm_le_c
        _ = (S1.card : ℝ) * c ^ s := by simp
        _ ≤ 210 * c ^ s := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast hS1_card
            · exact pow_nonneg hc0 s
    have hsqrt : Real.sqrt 2 ≤ (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, ← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hQ1
    linarith

end OMA.P_Green93_green_93_variants_bskk_small_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H1 :=
  OMA.P_Green93_green_93_variants_bskk_small_R1_H2_R1_H1.main
