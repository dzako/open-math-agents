import OMAStatements.S_mo_278171

open OMA.S_mo_278171 Set

private theorem convexWeights_iff {n : ℕ} (p : Fin n → ℝ × ℝ)
    (s : Set (Fin n)) (q : ℝ × ℝ) :
    HasConvexWeights p s q ↔ q ∈ convexHull ℝ (p '' s) := by
  classical
  constructor
  · rintro ⟨w, hw, hz, h₁, hq⟩
    let t := Finset.univ.filter (fun i : Fin n => i ∈ s)
    have hsub : t ⊆ Finset.univ := Finset.subset_univ _
    have hzero (i : Fin n) (hi : i ∈ Finset.univ) (hit : i ∉ t) : w i = 0 :=
      hz i (fun his => hit (Finset.mem_filter.mpr ⟨hi, his⟩))
    have hsum : ∑ i ∈ t, w i = 1 :=
      (Finset.sum_subset hsub hzero).trans h₁
    have hsumq : ∑ i ∈ t, w i • p i = q := by
      calc
        _ = ∑ i, w i • p i := Finset.sum_subset hsub (fun i hi hit => by simp [hzero i hi hit])
        _ = q := hq
    rw [← hsumq]
    refine (convex_convexHull ℝ (p '' s)).sum_mem (fun i _ => hw i) hsum ?_
    intro i hi
    exact subset_convexHull ℝ (p '' s) ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · intro hq
    let W : Set (ℝ × ℝ) := {x | HasConvexWeights p s x}
    change q ∈ W
    refine convexHull_min ?_ ?_ hq
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, by simp, by simp [ite_smul]⟩
      · intro j
        change 0 ≤ if j = i then (1 : ℝ) else 0
        split <;> norm_num
      · intro j hj
        change (if j = i then (1 : ℝ) else 0) = 0
        apply if_neg
        intro h
        subst j
        exact hj hi
    · intro x hx y hy a b ha hb hab
      obtain ⟨u, hu, huz, hu₁, hux⟩ := hx
      obtain ⟨v, hv, hvz, hv₁, hvy⟩ := hy
      refine ⟨fun i => a * u i + b * v i, ?_, ?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
      · intro i hi
        simp [huz i hi, hvz i hi]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu₁, hv₁, hab]
      · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hux, hvy]

private theorem convexVertices_iff {n : ℕ} (p : Fin n → ℝ × ℝ) :
    ConvexIndependent ℝ p ↔ ∀ i, ¬ HasConvexWeights p (univ \ {i}) (p i) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  constructor
  · intro h i hi
    exact h i univ ((convexWeights_iff p _ _).mp hi)
  · intro h i s hi
    have hsub : p '' (s \ {i}) ⊆ p '' (univ \ {i}) := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, ⟨mem_univ _, hj.2⟩, rfl⟩
    exact h i ((convexWeights_iff p _ _).mpr (convexHull_mono hsub hi))

private theorem convexHull_containsSquare_iff {n : ℕ} (p : Fin n → ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
        HasConvexWeights p univ (u, v) := by
  constructor
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    let ε := r / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    have habs (u : ℝ) (hu : u ∈ ({-ε, ε} : Set ℝ)) : |u| = ε := by
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> simp [abs_of_pos hε]
    refine ⟨ε, hε, fun u hu v hv => (convexWeights_iff p _ _).mpr ?_⟩
    rw [image_univ]
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hhalf : ε < r := by dsimp [ε]; linarith
    simpa [Real.dist_eq, habs u hu, habs v hv] using And.intro hhalf hhalf
  · rintro ⟨ε, hε, h⟩
    let T : Set ℝ := {-ε, ε}
    have hcorners : T ×ˢ T ⊆ convexHull ℝ (range p) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [← image_univ]
      exact (convexWeights_iff p _ _).mp (h u hu v hv)
    have hTc : convexHull ℝ T = Icc (-ε) ε := by
      change convexHull ℝ ({-ε, ε} : Set ℝ) = Icc (-ε) ε
      rw [convexHull_pair, segment_eq_Icc (by linarith)]
    have hsq := convexHull_min hcorners (convex_convexHull ℝ (range p))
    rw [convexHull_prod, hTc] at hsq
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨ε, hε, fun x hx => hsq ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
    have hx₁ : |x.1| < ε := by simpa [Real.dist_eq] using hx.1
    have hx₂ : |x.2| < ε := by simpa [Real.dist_eq] using hx.2
    exact ⟨⟨(abs_lt.mp hx₁).1.le, (abs_lt.mp hx₁).2.le⟩,
           ⟨(abs_lt.mp hx₂).1.le, (abs_lt.mp hx₂).2.le⟩⟩

/-- Both requirements amount to finite tests of membership in convex hulls. -/
theorem OMA.solution : type_of% @OMA.S_mo_278171.main := by
  intro n r θ
  let p := fun i : Fin n => polarPoint (r i) (θ i)
  exact (convexVertices_iff p).and (convexHull_containsSquare_iff p)
