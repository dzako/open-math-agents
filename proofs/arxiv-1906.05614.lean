import OMAStatements.S_arxiv_1906_05614

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

open scoped BigOperators
open Filter OMA.S_arxiv_1906_05614

private def emptyMatrix : Matrix (Fin 0) (Fin 2) ℤ := 0

private def emptySystem : ∀ _ : Fin 2, Matrix (Fin 0) (Fin 2) ℤ :=
  fun _ => emptyMatrix

private theorem emptyRowRank {W : Type} [Fintype W] (M : Matrix (Fin 0) W ℤ) :
    rationalRank M = 0 := by
  unfold rationalRank
  have h := Matrix.rank_le_card_height (M.map fun a => (a : ℚ))
  simpa using h

private theorem emptyMatrix_isRado : IsRadoMatrix emptyMatrix := by
  refine ⟨le_rfl, emptyRowRank _, ⟨fun j => ⟨j.val + 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · intro j k h
    apply Fin.ext
    have he := congrArg Subtype.val h
    dsimp at he
    omega
  · intro i
    exact Fin.elim0 i
  · intro q _ color
    let a : PositiveNat := ⟨1, Nat.one_pos⟩
    exact ⟨color a, fun _ => a, fun i => Fin.elim0 i, fun _ => rfl⟩

private theorem twoColumnCard (W : Finset (Fin 2)) (h : 2 ≤ W.card) : W.card = 2 := by
  have hle : W.card ≤ 2 := by simpa using Finset.card_le_univ W
  exact le_antisymm hle h

private theorem emptyMatrix_dimension (W : Finset (Fin 2)) :
    projectedDimension emptyMatrix W = W.card := by
  simp [projectedDimension, emptyRowRank]

private theorem emptyMatrix_density : density emptyMatrix = 1 := by
  unfold density
  have h : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = ((W.card : ℝ) - 1) / (projectedDimension emptyMatrix W - 1)} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      norm_num [emptyMatrix_dimension, twoColumnCard W hW]
    · rintro rfl
      exact ⟨Finset.univ, by simp, by norm_num [emptyMatrix_dimension]⟩
  rw [h, csSup_singleton]

private theorem emptyMatrix_asymmetricDensity : asymmetricDensity emptyMatrix emptyMatrix = 1 := by
  unfold asymmetricDensity
  have h : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = (W.card : ℝ) / (projectedDimension emptyMatrix W - 1 +
        (density emptyMatrix)⁻¹)} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      norm_num [emptyMatrix_dimension, twoColumnCard W hW, emptyMatrix_density]
    · rintro rfl
      exact ⟨Finset.univ, by simp, by norm_num [emptyMatrix_dimension, emptyMatrix_density]⟩
  rw [h, csSup_singleton]

private theorem emptySample_fails (n : ℕ) :
    ¬ HasAsymmetricRadoProperty emptySystem (∅ : Finset (Fin n)) := by
  intro h
  obtain ⟨_, x, _⟩ := h (fun _ => 0)
  exact Finset.notMem_empty _ (x 0).property

private theorem sum_sample_weights (n : ℕ) (p : ℝ) :
    (∑ X : Finset (Fin n), p ^ X.card * (1 - p) ^ (n - X.card)) = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Fin n => p) (fun _ => 1 - p) Finset.univ
  simpa [Finset.card_sdiff] using h.symm

private theorem probability_le_one_sub_empty (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    radoProbability emptySystem n p.val ≤ 1 - (1 - p.val) ^ n := by
  classical
  let weight (X : Finset (Fin n)) := p.val ^ X.card * (1 - p.val) ^ (n - X.card)
  have hweight (X : Finset (Fin n)) : 0 ≤ weight X :=
    mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _)
  have hempty : weight ∅ = (1 - p.val) ^ n := by simp [weight]
  apply le_sub_iff_add_le.mpr
  calc
    radoProbability emptySystem n p.val + (1 - p.val) ^ n =
        ∑ X : Finset (Fin n), ((if HasAsymmetricRadoProperty emptySystem X then weight X else 0) +
          (if X = ∅ then weight X else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hempty]
      rfl
    _ ≤ ∑ X : Finset (Fin n), weight X := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hX : X = ∅
      · subst X
        simp [emptySample_fails]
      · by_cases hr : HasAsymmetricRadoProperty emptySystem X <;> simp [hX, hr, hweight X]
    _ = 1 := sum_sample_weights n p.val

/-- The two zero-row matrices give exponent `-1`, while the empty sample has uniformly
positive probability at any fixed positive multiple of this scale. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := by
  intro h
  obtain ⟨c, C, hc, hcC, hbound⟩ :=
    h 0 (fun _ => 0) (fun _ => 2) emptySystem (fun _ => emptyMatrix_isRado)
      (fun _ _ _ => le_rfl)
  have hC : 0 < C := hc.trans hcC
  let D := 2 * C
  have hD : 0 < D := by dsimp [D]; positivity
  let p (n : ℕ) : Set.Icc (0 : ℝ) 1 := ⟨D / ((n : ℝ) + D), by
    constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, D ≤ (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge D
    exact eventually_atTop.mpr ⟨N, fun n hn => hN.trans (Nat.cast_le.mpr hn)⟩
  have hexponent : -(asymmetricDensity (emptySystem 0) (emptySystem 1))⁻¹ = (-1 : ℝ) := by
    change -(asymmetricDensity emptyMatrix emptyMatrix)⁻¹ = _
    rw [emptyMatrix_asymmetricDensity, inv_one]
  have hupper : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-1 : ℝ) ≤ (p n).val := by
    filter_upwards [hlarge] with n hnD
    have hn : (0 : ℝ) < n := hD.trans_le hnD
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    change C / (n : ℝ) ≤ D / ((n : ℝ) + D)
    apply (div_le_div_iff₀ hn (by positivity)).mpr
    have hm := mul_nonneg hC.le (sub_nonneg.mpr hnD)
    dsimp [D] at hm ⊢
    nlinarith
  have hlimit : Tendsto (fun n => radoProbability emptySystem n (p n).val) atTop (nhds 1) := by
    apply (hbound p).1
    rwa [hexponent]
  have hlosing : ∀ᶠ n : ℕ in atTop,
      radoProbability emptySystem n (p n).val ≤ 1 - Real.exp (-D) := by
    filter_upwards [hlarge] with n hnD
    have hn : (0 : ℝ) < n := hD.trans_le hnD
    have hbase : Real.exp (-(D / (n : ℝ))) ≤ 1 - (p n).val := by
      rw [Real.exp_neg]
      have he : 1 + D / (n : ℝ) ≤ Real.exp (D / (n : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (D / (n : ℝ))
      calc
        _ ≤ (1 + D / (n : ℝ))⁻¹ := inv_anti₀ (by positivity) he
        _ = _ := by
          change (1 + D / (n : ℝ))⁻¹ = 1 - D / ((n : ℝ) + D)
          field_simp
          ring
    have hpow : Real.exp (-D) ≤ (1 - (p n).val) ^ n := by
      calc
        Real.exp (-D) = Real.exp (-(D / (n : ℝ))) ^ n := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hbase n
    exact (probability_le_one_sub_empty n (p n)).trans (sub_le_sub_left hpow 1)
  have hcontra := le_of_tendsto_of_tendsto hlimit tendsto_const_nhds hlosing
  linarith [Real.exp_pos (-D)]
