import OMAStatements.S_arxiv_2312_08842

open Finset

private lemma self_ratio_sum (n : ℕ) (f : Fin n → ℂ) (hf : Function.Injective f) :
    2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i / (f i - f j)) =
      (n : ℂ) * (n : ℂ) - (n : ℂ) := by
  have hrewrite : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, f i / (f i - f j) = ∑ j : Fin n, f i / (f i - f j) := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp
  simp_rw [hrewrite, two_mul]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hcomb :
      (∑ i : Fin n, ((∑ j : Fin n, f i / (f i - f j)) + ∑ j : Fin n, f j / (f j - f i))) =
        ∑ i : Fin n, ∑ j : Fin n, (1 - if i = j then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : f i - f j ≠ 0 := sub_ne_zero.mpr (hf.ne hij)
      have hne' : f j - f i ≠ 0 := sub_ne_zero.mpr (hf.ne (Ne.symm hij))
      simp only [hij, ↓reduceIte, sub_zero]
      field_simp [hne, hne']
      ring
  rw [hcomb]
  simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 hs_eq ht_eq
  dsimp only
  have hS : (1 / 2 : ℂ) * (∑ i, s i / (s i - 1)) + (d₀ : ℂ) * m +
      (∑ i, ∑ j, s i / (s i - t j)) -
      (∑ i, ∑ j ∈ Finset.univ.erase i, s i / (s i - s j)) = 0 := by
    have h1 : ∀ i : Fin d₀,
        (1 / 2 : ℂ) * (s i / (s i - 1)) + m +
          (∑ j, s i / (s i - t j)) -
          (∑ j ∈ Finset.univ.erase i, s i / (s i - s j)) = 0 := by
      intro i
      have hmul := congrArg (s i * ·) (hs_eq i)
      simp only [mul_zero, mul_sub, mul_add, Finset.mul_sum] at hmul
      have hsi : s i * (m / s i) = m := mul_div_cancel₀ m (hs0 i)
      have hsi1 : s i * ((1 / 2 : ℂ) / (s i - 1)) = (1 / 2 : ℂ) * (s i / (s i - 1)) := by ring
      have hst_i : ∀ j, s i * (1 / (s i - t j)) = s i / (s i - t j) := fun j => by ring
      have hss_i : ∀ j, s i * (1 / (s i - s j)) = s i / (s i - s j) := fun j => by ring
      simp_rw [hsi, hsi1, hst_i, hss_i] at hmul
      exact hmul
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hT : (d₁ : ℂ) * l + (∑ j, ∑ i, t j / (t j - s i)) -
      (∑ j, ∑ i ∈ Finset.univ.erase j, t j / (t j - t i)) = 0 := by
    have h2 : ∀ j : Fin d₁,
        l + (∑ i, t j / (t j - s i)) -
          (∑ i ∈ Finset.univ.erase j, t j / (t j - t i)) = 0 := by
      intro j
      have hmul := congrArg (t j * ·) (ht_eq j)
      simp only [mul_zero, mul_sub, mul_add, Finset.mul_sum] at hmul
      have htj : t j * (l / t j) = l := mul_div_cancel₀ l (ht0 j)
      have hts_j : ∀ i, t j * (1 / (t j - s i)) = t j / (t j - s i) := fun i => by ring
      have htt_j : ∀ i, t j * (1 / (t j - t i)) = t j / (t j - t i) := fun i => by ring
      simp_rw [htj, hts_j, htt_j] at hmul
      exact hmul
    have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h2 j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    exact hsum
  have hcross : (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) =
      (d₀ : ℂ) * (d₁ : ℂ) := by
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin d₀,
        (∑ j, s i / (s i - t j)) + (∑ j, t j / (t j - s i)) = (d₁ : ℂ) := by
      intro i
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin d₁, s i / (s i - t j) + t j / (t j - s i) = 1 := by
        intro j
        have hne : s i - t j ≠ 0 := sub_ne_zero.mpr (hst i j)
        have hne' : t j - s i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hst i j))
        field_simp [hne, hne']
        ring
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp
  have hselfS := self_ratio_sum d₀ s hs
  have hselfT := self_ratio_sum d₁ t ht
  linear_combination 2 * hS + 2 * hT - 2 * hcross + hselfS + hselfT
