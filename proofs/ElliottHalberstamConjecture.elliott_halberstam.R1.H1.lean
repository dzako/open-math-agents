import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h θ hθ A hA
  have h1θ_pos : (0 : ℝ) < 1 - θ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - θ))
  have hθ_le : θ ≤ 1 - 1 / ((k : ℝ) + 2) := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv : 1 / ((k : ℝ) + 2) < 1 - θ := by
      rw [div_lt_iff₀ hk2_pos]
      have h1 : 1 < (1 - θ) * (k : ℝ) := by
        have := (div_lt_iff₀ h1θ_pos).mp hk
        linarith
      nlinarith
    linarith
  set m : ℕ := Nat.ceil A
  have hAm : A ≤ (m : ℝ) := Nat.le_ceil A
  obtain ⟨X₀, hX₀⟩ := h k m
  have hE_nonneg : ∀ x q : ℕ, 1 ≤ q → 0 ≤ ElliottHalberstamConjecture.E x q := by
    intro x q hq
    unfold ElliottHalberstamConjecture.E
    haveI : NeZero q := ⟨by omega⟩
    exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (1 : (ZMod q)ˣ) (abs_nonneg _)
  have hlog_gt1 : ∀ x : ℕ, 2 < x → 1 < Real.log (x : ℝ) := by
    intro x hx
    have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 3 ≤ x)
    have hexp : Real.exp 1 < (x : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact hexp
  set S : Finset ℕ := Finset.Ico 3 X₀
  let f : ℕ → ℝ := fun y =>
    (∑ q ∈ Finset.Icc 1 ⌊(y : ℝ) ^ θ⌋₊, ElliottHalberstamConjecture.E y q) *
      (Real.log (y : ℝ) ^ A / (y : ℝ))
  have hf_nn : ∀ y ∈ S, 0 ≤ f y := by
    intro y hy
    have hy3 : 2 < y := by have := (Finset.mem_Ico.mp hy).1; omega
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊(y : ℝ) ^ θ⌋₊, ElliottHalberstamConjecture.E y q :=
      Finset.sum_nonneg fun q hq => hE_nonneg y q (Finset.mem_Icc.mp hq).1
    have hlog_pos : 0 < Real.log (y : ℝ) := lt_trans zero_lt_one (hlog_gt1 y hy3)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    dsimp only [f]
    exact mul_nonneg hsum_nn (div_nonneg (Real.rpow_nonneg hlog_pos.le A) hy_pos.le)
  set C : ℝ := 1 + ∑ y ∈ S, f y
  have hC_ge1 : 1 ≤ C := by
    have : 0 ≤ ∑ y ∈ S, f y := Finset.sum_nonneg hf_nn
    linarith
  refine ⟨C, by linarith, fun x hx => ?_⟩
  have hlog1 : 1 < Real.log (x : ℝ) := hlog_gt1 x hx
  have hlog_pos : 0 < Real.log (x : ℝ) := lt_trans zero_lt_one hlog1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogA_pos : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hlog_pos A
  by_cases hge : X₀ ≤ x
  · have hpow_le : (x : ℝ) ^ θ ≤ (x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) hθ_le
    have hfl_le : ⌊(x : ℝ) ^ θ⌋₊ ≤ ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊ :=
      Nat.floor_mono hpow_le
    have hsub : Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊ ⊆ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊ := by
      intro q hq; rw [Finset.mem_Icc] at hq ⊢; omega
    have hsum1 : ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstamConjecture.E x q ≤
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, ElliottHalberstamConjecture.E x q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hE_nonneg x q (Finset.mem_Icc.mp hq).1
    have hsum2 := hX₀ x hge
    have hlog_le : Real.log (x : ℝ) ^ A ≤ Real.log (x : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog1.le hAm
    have hdiv_le : (x : ℝ) / Real.log (x : ℝ) ^ m ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
      div_le_div_of_nonneg_left hx_pos.le hlogA_pos hlog_le
    have hC_le : (x : ℝ) / Real.log (x : ℝ) ^ A ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A := by
      apply div_le_div_of_nonneg_right _ hlogA_pos.le
      nlinarith
    linarith
  · have hxS : x ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hfx_le : f x ≤ C := by
      have h1 : f x ≤ ∑ y ∈ S, f y := Finset.single_le_sum hf_nn hxS
      linarith
    dsimp only [f] at hfx_le
    have hmul := mul_le_mul_of_nonneg_right hfx_le (div_nonneg hx_pos.le hlogA_pos.le)
    have hcancel : (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstamConjecture.E x q) *
        (Real.log (x : ℝ) ^ A / (x : ℝ)) * ((x : ℝ) / Real.log (x : ℝ) ^ A) =
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstamConjecture.E x q := by
      field_simp [hx_pos.ne', hlogA_pos.ne']
    rw [hcancel] at hmul
    have hrhs : C * ((x : ℝ) / Real.log (x : ℝ) ^ A) = C * (x : ℝ) / Real.log (x : ℝ) ^ A := by ring
    linarith
