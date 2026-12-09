import OMAStatements.S_mo_258499
import Mathlib

namespace OMA.S_mo_258499.Proof

open scoped BigOperators

/-!
Proof of `OMA.S_mo_258499.main`: exact risk decomposition between pooled and
selector-specific predictors via binomial moments and piecewise linearity of
absolute coin loss on `[0, 1]`.
-/

private lemma sum_binomialMass (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomialMass m j p = 1 := by
  have h := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [binomialMass]
  ring

private lemma sum_mul_binomialMass (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomialMass m j p * (j : ℝ) = (m : ℝ) * p := by
  cases m with
  | zero => simp [binomialMass]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        binomialMass (m + 1) (j + 1) p * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * binomialMass m j p := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      have hpow : m + 1 - (j + 1) = m - j := by omega
      dsimp only [binomialMass]
      rw [hpow, pow_succ]
      calc ((m + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j) * ((j + 1 : ℕ) : ℝ)
          = (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (p ^ j * p * (1 - p) ^ (m - j)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) * (p ^ j * p * (1 - p) ^ (m - j)) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by ring
    calc ∑ j ∈ Finset.range (m + 1), binomialMass (m + 1) (j + 1) p * ((j + 1 : ℕ) : ℝ)
        = ∑ j ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * p * binomialMass m j p :=
          Finset.sum_congr rfl hterm
      _ = ((m + 1 : ℕ) : ℝ) * p * ∑ j ∈ Finset.range (m + 1), binomialMass m j p := by
          rw [← Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * p := by rw [sum_binomialMass, mul_one]

private lemma trainingExpectation_affine (n k : ℕ) (p q a b c : ℝ) :
    trainingExpectation n k p q (fun j l => a + b * (j : ℝ) + c * (l : ℝ)) =
      a + b * ((k : ℝ) * p) + c * (((n - k : ℕ) : ℝ) * q) := by
  dsimp only [trainingExpectation]
  have h1 : ∀ j ∈ Finset.range (k + 1),
      (∑ l ∈ Finset.range (n - k + 1),
        binomialMass k j p * binomialMass (n - k) l q * (a + b * (j : ℝ) + c * (l : ℝ))) =
        binomialMass k j p * ((a + b * (j : ℝ)) + c * (((n - k : ℕ) : ℝ) * q)) := by
    intro j _
    have hsplit : ∀ l : ℕ,
        binomialMass k j p * binomialMass (n - k) l q * (a + b * (j : ℝ) + c * (l : ℝ)) =
          (binomialMass k j p * (a + b * (j : ℝ))) * binomialMass (n - k) l q +
            (binomialMass k j p * c) * (binomialMass (n - k) l q * (l : ℝ)) := by
      intro l; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_binomialMass, sum_mul_binomialMass]
    ring
  rw [Finset.sum_congr rfl h1]
  have hsplit2 : ∀ j : ℕ,
      binomialMass k j p * ((a + b * (j : ℝ)) + c * (((n - k : ℕ) : ℝ) * q)) =
        (a + c * (((n - k : ℕ) : ℝ) * q)) * binomialMass k j p +
          b * (binomialMass k j p * (j : ℝ)) := by
    intro j; ring
  simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_binomialMass, sum_mul_binomialMass]
  ring

private lemma trainingExpectation_congr (n k : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ Finset.range (k + 1), ∀ l ∈ Finset.range (n - k + 1), f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
  rw [h j hj l hl]

private lemma coinLoss_eq_of_mem_Icc (r x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    coinLoss r x = r + (1 - 2 * r) * x := by
  dsimp only [coinLoss]
  rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonneg hx0]
  ring

private lemma risk_diff_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q) ^ 2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
  set r : ℝ := z * p + (1 - z) * q
  have hpool :
      pooledRisk n k p q z =
        r + ((1 - 2 * r) / n) * ((k : ℝ) * p) +
          ((1 - 2 * r) / n) * (((n - k : ℕ) : ℝ) * q) := by
    rw [pooledRisk, trainingExpectation_congr n k p q _
      (fun j l => r + ((1 - 2 * r) / n) * (j : ℝ) + ((1 - 2 * r) / n) * (l : ℝ))]
    · exact trainingExpectation_affine n k p q r ((1 - 2 * r) / n) ((1 - 2 * r) / n)
    · intro j hj l hl
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hl_le : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hdiv0 : 0 ≤ ((j + l : ℕ) : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hdiv1 : ((j + l : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast (show j + l ≤ n by omega)
      rw [coinLoss_eq_of_mem_Icc _ _ hdiv0 hdiv1]
      push_cast
      ring
  have hsel :
      selectorRisk n k p q z =
        (z * p + (1 - z) * q) + (z * (1 - 2 * p) / k) * ((k : ℝ) * p) +
          ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) * q) := by
    rw [selectorRisk, trainingExpectation_congr n k p q _
      (fun j l => (z * p + (1 - z) * q) +
        (z * (1 - 2 * p) / k) * (j : ℝ) +
        ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (l : ℝ))]
    · exact trainingExpectation_affine n k p q (z * p + (1 - z) * q)
        (z * (1 - 2 * p) / k) ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ))
    · intro j hj l hl
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hl_le : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hj0 : 0 ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hj1 : (j : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hj_le)
      have hl0 : 0 ≤ (l : ℝ) / ((n - k : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hnk_pos.le
      have hl1 : (l : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hnk_pos).mpr (Nat.cast_le.mpr hl_le)
      rw [coinLoss_eq_of_mem_Icc _ _ hj0 hj1, coinLoss_eq_of_mem_Icc _ _ hl0 hl1]
      ring
  rw [hpool, hsel, hnk_cast]
  have hnk_sub_ne : (n : ℝ) - k ≠ 0 := by
    rw [← hnk_cast]
    exact hnk_pos.ne'
  field_simp [hn_pos.ne', hk_pos.ne', hnk_sub_ne]
  dsimp only [r]
  ring

private lemma main_proof :
    (∀ (n k : ℕ), 0 < k → k < n → ∀ (p q z : ℝ),
      p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      pooledRisk n k p q z - selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q)^2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q))) ∧
    ∀ (n k : ℕ), 0 < k → k < n →
      ((∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        pooledRisk n k p q (1 / 2) < selectorRisk n k p q (1 / 2)) ↔ 2 * k ≠ n) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        selectorRisk n k p q (1 / 2) < pooledRisk n k p q (1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro n k hk hkn p q z _ _ _
    exact risk_diff_eq n k hk hkn p q z
  · intro n k hk hkn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hk hkn)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨p, _, q, _, hlt⟩ heq
      have hd := risk_diff_eq n k hk hkn p q (1 / 2)
      have hkn_eq : (k : ℝ) / n - 1 / 2 = 0 := by
        have hnat : (2 : ℝ) * k = n := by exact_mod_cast heq
        field_simp [hn_pos.ne']
        linarith
      rw [hkn_eq, zero_mul, zero_mul, add_zero] at hd
      have hsq : 0 ≤ 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (p - q) ^ 2 := by positivity
      linarith
    · intro hne
      set ε : ℝ := 1 / (4 * (n : ℝ))
      have hε_pos : 0 < ε := by positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hε_le : ε ≤ 1 / 4 := by
        dsimp only [ε]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨ε, ⟨hε_pos.le, by linarith⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have hd := risk_diff_eq n k hk hkn ε 0 (1 / 2)
        have hkn_le : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast (show 2 * k + 1 ≤ n by omega)
        have hgap : (1 / 2 : ℝ) - (k : ℝ) / n ≥ 2 * ε := by
          dsimp only [ε]
          rw [ge_iff_le, ← sub_nonneg]
          have : (1 / 2 : ℝ) - (k : ℝ) / n - 2 * (1 / (4 * (n : ℝ))) =
              ((n : ℝ) - (2 * k + 1)) / (2 * n) := by
            field_simp [hn_pos.ne']
            ring
          rw [this]
          exact div_nonneg (by linarith) (by positivity)
        have hdiff_neg : pooledRisk n k ε 0 (1 / 2) - selectorRisk n k ε 0 (1 / 2) < 0 := by
          rw [hd]
          have hcalc : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (ε - 0) ^ 2 +
              ((k : ℝ) / n - 1 / 2) * (ε - 0) * (1 - 2 * ((1 / 2) * ε + (1 - 1 / 2) * 0)) =
              ε * ((1 / 2) * ε - ((1 / 2) - (k : ℝ) / n) * (1 - ε)) := by ring
          rw [hcalc]
          refine mul_neg_of_pos_of_neg hε_pos ?_
          nlinarith
        linarith
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
        have hd := risk_diff_eq n k hk hkn 1 (1 - ε) (1 / 2)
        have hkn_ge : (n + 1 : ℝ) ≤ 2 * k := by exact_mod_cast (show n + 1 ≤ 2 * k by omega)
        have hgap : (k : ℝ) / n - 1 / 2 ≥ 2 * ε := by
          dsimp only [ε]
          rw [ge_iff_le, ← sub_nonneg]
          have : (k : ℝ) / n - 1 / 2 - 2 * (1 / (4 * (n : ℝ))) =
              ((2 * k : ℝ) - (n + 1)) / (2 * n) := by
            field_simp [hn_pos.ne']
            ring
          rw [this]
          exact div_nonneg (by linarith) (by positivity)
        have hdiff_neg :
            pooledRisk n k 1 (1 - ε) (1 / 2) - selectorRisk n k 1 (1 - ε) (1 / 2) < 0 := by
          rw [hd]
          have hcalc : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - (1 - ε)) ^ 2 +
              ((k : ℝ) / n - 1 / 2) * (1 - (1 - ε)) *
                (1 - 2 * ((1 / 2) * 1 + (1 - 1 / 2) * (1 - ε))) =
              ε * ((1 / 2) * ε - ((k : ℝ) / n - 1 / 2) * (1 - ε)) := by ring
          rw [hcalc]
          refine mul_neg_of_pos_of_neg hε_pos ?_
          nlinarith
        linarith
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hd := risk_diff_eq n k hk hkn 1 0 (1 / 2)
      norm_num at hd
      linarith

end OMA.S_mo_258499.Proof

theorem OMA.solution : type_of% @OMA.S_mo_258499.main :=
  OMA.S_mo_258499.Proof.main_proof
