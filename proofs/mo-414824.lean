import OMAStatements.S_mo_414824
import Mathlib

open MeasureTheory OMA.S_mo_414824 in
theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf hfa hsep
  let u : X → (Fin k → ℝ) := fun x i => dist (f x) (a i)
  have hdist : ∀ x y, dist (u x) (u y) = dist (f x) (f y) := by
    intro x y
    apply le_antisymm
    · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      rw [Real.dist_eq]
      exact abs_dist_sub_le _ _ _
    · obtain ⟨i, hi⟩ := hfa y
      have h := dist_le_pi_dist (u x) (u y) i
      have e1 : u y i = 0 := by simp [u, hi]
      have e2 : u x i = dist (f x) (f y) := by simp [u, hi]
      rw [Real.dist_eq, e1, e2, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact h
  set M : ℝ := ∑ j, ∑ l, dist (a j) (a l) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  have hMle : ∀ j l, dist (a j) (a l) ≤ M := by
    intro j l
    calc dist (a j) (a l) ≤ ∑ l', dist (a j) (a l') :=
          Finset.single_le_sum (f := fun l' => dist (a j) (a l')) (fun _ _ => dist_nonneg)
            (Finset.mem_univ l)
      _ ≤ M := Finset.single_le_sum (f := fun j' => ∑ l', dist (a j') (a l'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ j)
  have hfM : ∀ x y, dist (f x) (f y) ≤ M := by
    intro x y
    obtain ⟨j, hj⟩ := hfa x
    obtain ⟨l, hl⟩ := hfa y
    rw [hj, hl]; exact hMle j l
  have hum : ∀ i, Measurable fun x => u x i := fun i =>
    (continuous_id.dist continuous_const).measurable.comp hf
  refine ⟨u, fun p => f (Classical.choose p.2), measurable_pi_lambda _ hum, fun i => ?_,
    hdist, ?_, fun x => ?_⟩
  · refine ⟨Integrable.of_bound (hum i).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => ?_), fun _ => M / δ ^ s, integrable_const _,
      fun _ => div_nonneg hM0 (Real.rpow_nonneg hδ.le _), ∅, measure_empty, fun x _ y _ => ?_⟩
    · obtain ⟨j, hj⟩ := hfa x
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      show dist (f x) (a i) ≤ M
      rw [hj]; exact hMle j i
    · have h1 : dist (u x i) (u y i) ≤ dist (f x) (f y) := by
        rw [Real.dist_eq]; exact abs_dist_sub_le _ _ _
      by_cases hxy : f x = f y
      · rw [hxy, dist_self] at h1
        have : 0 ≤ (M / δ ^ s + M / δ ^ s) * dist x y ^ s :=
          mul_nonneg (by have := div_nonneg hM0 (Real.rpow_nonneg hδ.le s); linarith)
            (Real.rpow_nonneg dist_nonneg _)
        linarith
      · have hd := hsep x y hxy
        have hpow : δ ^ s ≤ dist x y ^ s := Real.rpow_le_rpow hδ.le hd hs.le
        have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
        have : M ≤ (M / δ ^ s + M / δ ^ s) * dist x y ^ s := by
          calc M ≤ (M / δ ^ s + M / δ ^ s) * δ ^ s := by
                field_simp; linarith
            _ ≤ (M / δ ^ s + M / δ ^ s) * dist x y ^ s :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith [hfM x y]
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have hp := Classical.choose_spec p.2
    have hq := Classical.choose_spec q.2
    have := hdist (Classical.choose p.2) (Classical.choose q.2)
    rw [hp, hq] at this
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, ← this]
  · have hx := Classical.choose_spec (Set.rangeFactorization u x).2
    have : dist (f (Classical.choose (Set.rangeFactorization u x).2)) (f x) = 0 := by
      rw [← hdist, hx]; exact dist_self _
    exact dist_eq_zero.1 this
