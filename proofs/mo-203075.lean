import OMAStatements.S_mo_203075

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hV
  constructor
  · obtain ⟨t, htV, hspan, hind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    have htop : affineSpan ℝ V = ⊤ := by
      by_contra hne
      have h0 := Measure.addHaar_affineSubspace (volume : Measure (EuclideanSpace ℝ (Fin d))) _ hne
      have hsub : convexHull ℝ V ⊆ (affineSpan ℝ V : Set _) :=
        convexHull_subset_affineSpan V
      have := measure_mono (μ := volume) hsub
      rw [h0] at this
      exact (lt_irrefl _ (lt_of_lt_of_le hV this))
    refine ⟨t, htV, ⟨Subtype.val, hind, ?_⟩, rfl⟩
    simp only [Subtype.range_coe_subtype, setOf_mem_eq]
    rw [hspan, htop]
  · intro ι _ b hb
    haveI := b.nonempty
    set S := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hr : 0 < OMA.S_mo_203075.simplexRadius b := by
      unfold OMA.S_mo_203075.simplexRadius
      positivity
    refine ⟨hr, ?_⟩
    refine subset_trans ?_ (convexHull_mono hb)
    intro x hx
    rw [b.convexHull_eq_nonneg_coord]
    intro i
    rw [Metric.mem_closedBall] at hx
    set c := Finset.univ.centroid ℝ b
    have hc : b.coord i c = ((Fintype.card ι : ℝ))⁻¹ := by
      rw [b.coord_apply_centroid (Finset.mem_univ i)]; simp
    have hlin : b.coord i x - b.coord i c = (b.coord i).linear (x - c) := by
      rw [← vsub_eq_sub, ← AffineMap.linearMap_vsub]; rfl
    set L := LinearMap.toContinuousLinearMap (b.coord i).linear
    have hL : (b.coord i).linear (x - c) = L (x - c) := rfl
    have h1 : |L (x - c)| ≤ ‖L‖ * ‖x - c‖ := by
      have := L.le_opNorm (x - c); rwa [Real.norm_eq_abs] at this
    have hLS : ‖L‖ ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have hxc : ‖x - c‖ ≤ ((Fintype.card ι : ℝ) * (1 + S))⁻¹ := by
      rw [← dist_eq_norm]; exact hx
    have h2 : ‖L‖ * ‖x - c‖ ≤ ((Fintype.card ι : ℝ))⁻¹ := by
      calc ‖L‖ * ‖x - c‖ ≤ (1 + S) * ((Fintype.card ι : ℝ) * (1 + S))⁻¹ := by
            apply mul_le_mul (by linarith) hxc (norm_nonneg _) (by linarith)
        _ = ((Fintype.card ι : ℝ))⁻¹ := by
            field_simp
    have h3 := neg_abs_le (L (x - c))
    linarith
