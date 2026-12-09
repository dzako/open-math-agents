import OMAStatements.S_arxiv_2404_11550
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α hsum ε hε
  have hx1 : ∀ m : ℕ, (1 : ℝ) ≤ (m : ℝ) + 1 := fun m => by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hx0 : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by linarith [hx1 m]
  constructor
  · set β := α + ε / 2
    have hs := hsum β (by simp only [β]; linarith)
    have ht1 : Filter.Tendsto (fun m : ℕ => ‖A m‖ / ((m : ℝ) + 1) ^ β) Filter.atTop (nhds 0) :=
      hs.tendsto_atTop_zero
    have hgrow : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-(ε / 2))) Filter.atTop
        (nhds 0) := (tendsto_rpow_neg_atTop (by linarith)).comp hgrow
    rw [Asymptotics.isLittleO_iff_tendsto]
    · have := ht1.mul ht2
      rw [mul_zero] at this
      refine this.congr (fun m => ?_)
      have h0 := hx0 m
      have e : ((m : ℝ) + 1) ^ (α + ε) = ((m : ℝ) + 1) ^ β * ((m : ℝ) + 1) ^ (ε / 2) := by
        rw [← Real.rpow_add h0]; congr 1; simp only [β]; ring
      rw [e, Real.rpow_neg h0.le]
      have : 0 < ((m : ℝ) + 1) ^ β := Real.rpow_pos_of_pos h0 _
      have : 0 < ((m : ℝ) + 1) ^ (ε / 2) := Real.rpow_pos_of_pos h0 _
      field_simp
    · intro m hm
      exact absurd hm (Real.rpow_pos_of_pos (hx0 m) _).ne'
  · set β := α + ε
    have hs := hsum β (by simp only [β]; linarith)
    set S := ∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β
    have hnn : ∀ m : ℕ, 0 ≤ ‖A m‖ / ((m : ℝ) + 1) ^ β := fun m =>
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hx0 m).le _)
    apply Asymptotics.IsBigO.of_bound S
    filter_upwards with N
    have hpos : 0 ≤ ((N : ℝ) + 1) ^ max 0 β := Real.rpow_nonneg (hx0 N).le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos,
      abs_of_nonneg (Finset.sum_nonneg (fun m _ => norm_nonneg _))]
    calc ∑ m ∈ Finset.range N, ‖A m‖
        = ∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ β * ((m : ℝ) + 1) ^ β := by
          apply Finset.sum_congr rfl
          intro m _
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hx0 m) _).ne']
      _ ≤ ∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ β * ((N : ℝ) + 1) ^ max 0 β := by
          apply Finset.sum_le_sum
          intro m hm
          apply mul_le_mul_of_nonneg_left _ (hnn m)
          have hmN : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
            have := Finset.mem_range.1 hm
            have : (m : ℝ) ≤ N := by exact_mod_cast this.le
            linarith
          calc ((m : ℝ) + 1) ^ β ≤ ((m : ℝ) + 1) ^ max 0 β :=
                Real.rpow_le_rpow_of_exponent_le (hx1 m) (le_max_right _ _)
            _ ≤ ((N : ℝ) + 1) ^ max 0 β :=
                Real.rpow_le_rpow (hx0 m).le hmN (le_max_left _ _)
      _ = (∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
          rw [Finset.sum_mul]
      _ ≤ S * ((N : ℝ) + 1) ^ max 0 β := by
          apply mul_le_mul_of_nonneg_right _ hpos
          exact hs.sum_le_tsum _ (fun m _ => hnn m)
