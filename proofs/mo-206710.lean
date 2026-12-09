import OMAStatements.S_mo_206710
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma bl206710_gauss : HasSubgaussianMGF id (1 : ℝ≥0) (gaussianReal 0 1) :=
  ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
   fun t => by rw [mgf_id_gaussianReal]; simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hX hind v ε δ hε hδ hv
  have hXm : ∀ i j, AEMeasurable (X i j) P := fun i j =>
    aemeasurable_of_map_neZero (by rw [hX i j]; infer_instance)
  have hsub : ∀ i j, HasSubgaussianMGF (X i j) 1 P := fun i j =>
    (HasSubgaussianMGF.id_map_iff (hXm i j)).mp (by rw [hX i j]; exact bl206710_gauss)
  set cv : ℝ := ∑ j, v j ^ 2 with hcv
  have hcv0 : 0 ≤ cv := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  set c : ℝ≥0 := ∑ j, (⟨v j ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) with hc
  have hcc : (c : ℝ) = cv := by
    rw [hc, hcv, NNReal.coe_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact mul_one (v j ^ 2)
  have hrow : ∀ i, HasSubgaussianMGF (fun ω => ∑ j, X i j ω * v j) c P := by
    intro i
    have h1 : iIndepFun (fun j : Fin m => X i j) P :=
      hind.precomp (g := fun j : Fin m => (i, j)) (fun a b h => (Prod.ext_iff.mp h).2)
    have h2 : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P :=
      h1.comp (fun j x => v j * x) (fun j => measurable_const_mul (v j))
    have h3 := HasSubgaussianMGF.sum_of_iIndepFun h2
      (c := fun j => (⟨v j ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0)) (s := Finset.univ)
      (fun j _ => (hsub i j).const_mul (v j))
    refine h3.congr (ae_of_all _ fun ω => ?_)
    simp only
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  -- the right-hand side is nonnegative
  have hRHS : 0 ≤ 2 * (n : ℝ) * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by positivity
  rcases eq_or_lt_of_le hcv0 with hzero | hpos
  · -- v = 0: the event is empty
    have hvz : ∀ j, v j = 0 := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hzero.symm j
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    have hempty : {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp only [hvz, mul_zero, Finset.sum_const_zero, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      norm_num
      exact hδ
    rw [hempty, measureReal_empty]
    exact hRHS
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hempty : {ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hδ
    rw [hempty, measureReal_empty]
    exact hRHS
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := δ / Real.sqrt n with ha
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have ha0 : 0 ≤ a := div_nonneg hδ.le hsqn.le
  have ha2 : a ^ 2 = δ ^ 2 / n := by
    rw [ha, div_pow, Real.sq_sqrt hnR.le]
  -- one tail bound
  have hcvle : cv ≤ ε ^ 2 := by
    have := Real.sqrt_le_sqrt (le_refl cv)
    calc cv = Real.sqrt cv ^ 2 := (Real.sq_sqrt hcv0).symm
      _ ≤ ε ^ 2 := by
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _) hv
  have hexp : Real.exp (-a ^ 2 / (2 * (c : ℝ))) ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    apply Real.exp_le_exp.mpr
    rw [hcc, ha2]
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff, div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
    nlinarith
  have htail : ∀ i, P.real {ω | a ≤ ∑ j, X i j ω * v j} +
      P.real {ω | a ≤ -∑ j, X i j ω * v j} ≤ 2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    intro i
    have t1 := (hrow i).measure_ge_le ha0
    have t2 := (hrow i).neg.measure_ge_le ha0
    simp only [Pi.neg_apply] at t2
    linarith
  -- union bound
  have hsubset : {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ⊆
      ⋃ i, ({ω | a ≤ ∑ j, X i j ω * v j} ∪ {ω | a ≤ -∑ j, X i j ω * v j}) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or,
      not_le] at hcon
    have hsq : ∀ i, (∑ j, X i j ω * v j) ^ 2 < δ ^ 2 / n := by
      intro i
      rw [← ha2]
      have h1 := (hcon i).1
      have h2 := (hcon i).2
      nlinarith
    have hsum : ∑ i, (∑ j, X i j ω * v j) ^ 2 < δ ^ 2 := by
      calc ∑ i, (∑ j, X i j ω * v j) ^ 2 < ∑ _i : Fin n, δ ^ 2 / n := by
            apply Finset.sum_lt_sum_of_nonempty
            · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            · intro i _; exact hsq i
        _ = δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hω' : δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2) := hω
    have : Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2) < δ := by
      rw [Real.sqrt_lt' hδ]
      exact hsum
    linarith
  calc P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)}
      ≤ P.real (⋃ i, ({ω | a ≤ ∑ j, X i j ω * v j} ∪ {ω | a ≤ -∑ j, X i j ω * v j})) :=
        measureReal_mono hsubset
    _ ≤ ∑ i, P.real ({ω | a ≤ ∑ j, X i j ω * v j} ∪ {ω | a ≤ -∑ j, X i j ω * v j}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (measureReal_union_le _ _).trans (htail i)
    _ = 2 * (n : ℝ) * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
