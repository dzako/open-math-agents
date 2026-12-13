import OMAReductions.R_arxiv_2508_16152_R3

open OMA.R_arxiv_2508_16152_R3

theorem OMA.solution : OMA.R_arxiv_2508_16152_R3.H1 := by
  intro F G H r K hK hz bound x hx
  have sub : Set.Icc 0 x ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right hx.2
  have left : (0 : ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx.1⟩
  have right : x ∈ Set.Icc 0 x := ⟨hx.1, le_rfl⟩
  have inner (y : ℝ) (hy : y ∈ Set.Icc 0 x) : ‖G y‖ ≤ K * x := by
    have est := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := H) (C := K)
      (fun z hz' => (bound z (sub hz')).2.1.hasDerivWithinAt)
      (fun z hz' => by rw [Real.norm_eq_abs]; exact (bound z (sub hz')).2.2)
      left hy
    rw [hz, sub_zero, sub_zero, Real.norm_eq_abs y, abs_of_nonneg hy.1] at est
    exact est.trans (mul_le_mul_of_nonneg_left hy.2 hK)
  have est := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := G) (C := K * x)
    (fun z hz' => (bound z (sub hz')).1.hasDerivWithinAt) inner left right
  rwa [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1,
    mul_assoc, ← sq] at est
