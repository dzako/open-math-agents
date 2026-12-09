import OMAStatements.S_arxiv_2205_12582

open Set MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace DisproofAux

open OMA.S_arxiv_2205_12582

private lemma inner_basis (i : Fin 3) (x : Ambient 2) :
    ⟪basis (n := 2) i, x⟫ = x i := by
  simp [basis, EuclideanSpace.inner_single_left]

private lemma basis_inner (i : Fin 3) (x : Ambient 2) :
    ⟪x, basis (n := 2) i⟫ = x i := by
  rw [real_inner_comm, inner_basis]

private lemma basis_apply (i j : Fin 3) :
    (basis (n := 2) i) j = if i = j then (1 : ℝ) else 0 := by
  simp [basis, eq_comm]

private lemma norm_basis (i : Fin 3) : ‖basis (n := 2) i‖ = 1 := by
  simp [basis]

private lemma grad_of_fderiv {g : Ambient 2 → ℝ} {x : Ambient 2} {L : Ambient 2 →L[ℝ] ℝ}
    (hL : HasFDerivAt g L x) :
    gradient g x = (InnerProductSpace.toDual ℝ (Ambient 2)).symm L := by
  simp [gradient, hL.fderiv]

private lemma symm_innerSL (v : Ambient 2) :
    (InnerProductSpace.toDual ℝ (Ambient 2)).symm (innerSL ℝ v) = v := by
  rw [(InnerProductSpace.toDual ℝ (Ambient 2)).symm_apply_eq]
  ext w
  simp

private lemma fin_last_two : (Fin.last 2 : Fin 3) = 2 := rfl

private noncomputable def diskSurface (c : ℝ) : Surface 2 where
  neighborhood := {x : Ambient 2 | 0 < height (n := 2) x}
  open_neighborhood := isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last 2)).continuous
  positive_height := fun _ hx => hx
  level := fun x => ⟪basis (n := 2) 0, x⟫ - c
  cut := fun x => 1 - (⟪basis (n := 2) 1, x⟫ ^ 2 + (⟪basis (n := 2) 2, x⟫ - 2) ^ 2)
  smooth_level := ((innerSL ℝ (basis (n := 2) 0)).contDiff.sub contDiff_const).contDiffOn
  smooth_cut := by
    refine (contDiff_const.sub ?_).contDiffOn
    exact (((innerSL ℝ (basis (n := 2) 1)).contDiff.pow 2).add
      (((innerSL ℝ (basis (n := 2) 2)).contDiff.sub contDiff_const).pow 2))
  regular_level := by
    intro x _ _
    have hL : HasFDerivAt (fun y : Ambient 2 => ⟪basis (n := 2) 0, y⟫ - c)
        (innerSL ℝ (basis (n := 2) 0)) x :=
      (innerSL ℝ (basis (n := 2) 0)).hasFDerivAt.sub_const c
    rw [grad_of_fderiv hL, symm_innerSL]
    intro hzero
    have h1 := norm_basis 0
    rw [hzero, norm_zero] at h1
    norm_num at h1
  regular_boundary := by
    intro x _ _ hcut a b hab
    have hL1 : HasFDerivAt (fun y : Ambient 2 => ⟪basis (n := 2) 0, y⟫ - c)
        (innerSL ℝ (basis (n := 2) 0)) x :=
      (innerSL ℝ (basis (n := 2) 0)).hasFDerivAt.sub_const c
    have hg1 : gradient (fun y : Ambient 2 => ⟪basis (n := 2) 0, y⟫ - c) x = basis (n := 2) 0 := by
      rw [grad_of_fderiv hL1, symm_innerSL]
    have h1f : HasFDerivAt (fun y : Ambient 2 => ⟪basis (n := 2) 1, y⟫ ^ 2)
        ((2 * ⟪basis (n := 2) 1, x⟫) • innerSL ℝ (basis (n := 2) 1)) x := by
      simpa [pow_two, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        ((innerSL ℝ (basis (n := 2) 1)).hasFDerivAt.pow 2)
    have h2f : HasFDerivAt (fun y : Ambient 2 => (⟪basis (n := 2) 2, y⟫ - 2) ^ 2)
        ((2 * (⟪basis (n := 2) 2, x⟫ - 2)) • innerSL ℝ (basis (n := 2) 2)) x := by
      simpa [pow_two, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        (((innerSL ℝ (basis (n := 2) 2)).hasFDerivAt.sub_const 2).pow 2)
    have hL2 : HasFDerivAt (fun y : Ambient 2 =>
        1 - (⟪basis (n := 2) 1, y⟫ ^ 2 + (⟪basis (n := 2) 2, y⟫ - 2) ^ 2))
        (-(((2 * ⟪basis (n := 2) 1, x⟫) • innerSL ℝ (basis (n := 2) 1)) +
          ((2 * (⟪basis (n := 2) 2, x⟫ - 2)) • innerSL ℝ (basis (n := 2) 2)))) x := by
      have hsub := (hasFDerivAt_const (1 : ℝ) x).sub (h1f.add h2f)
      simp only [zero_sub] at hsub
      exact hsub
    have hg2 : gradient (fun y : Ambient 2 =>
        1 - (⟪basis (n := 2) 1, y⟫ ^ 2 + (⟪basis (n := 2) 2, y⟫ - 2) ^ 2)) x =
        -((2 * x 1) • basis (n := 2) 1 + (2 * (x 2 - 2)) • basis (n := 2) 2) := by
      rw [grad_of_fderiv hL2, map_neg, map_add, map_smul, map_smul,
        symm_innerSL, symm_innerSL, inner_basis, inner_basis]
    rw [hg1, hg2] at hab
    have hc0 := congr_arg (fun v : Ambient 2 => v 0) hab
    have hc1 := congr_arg (fun v : Ambient 2 => v 1) hab
    have hc2 := congr_arg (fun v : Ambient 2 => v 2) hab
    simp [basis_apply] at hc0 hc1 hc2
    have hsq : x 1 ^ 2 + (x 2 - 2) ^ 2 = 1 := by
      have := hcut
      simp [inner_basis] at this
      linarith
    refine ⟨hc0, ?_⟩
    rcases hc1 with rfl | h1
    · rfl
    · rcases hc2 with rfl | h2
      · rfl
      · rw [h1, h2] at hsq
        norm_num at hsq
  compact_surface := by
    let S : Set (Ambient 2) := {x | x 0 = c ∧ x 1 ^ 2 + (x 2 - 2) ^ 2 ≤ 1}
    have hEq : {x ∈ {x : Ambient 2 | 0 < height (n := 2) x} |
        ⟪basis (n := 2) 0, x⟫ - c = 0 ∧
        0 ≤ 1 - (⟪basis (n := 2) 1, x⟫ ^ 2 + (⟪basis (n := 2) 2, x⟫ - 2) ^ 2)} = S := by
      ext x
      simp only [S, mem_ofPred_eq, height, fin_last_two, inner_basis, sub_eq_zero, sub_nonneg]
      constructor
      · rintro ⟨_, hx0, hle⟩
        exact ⟨hx0, hle⟩
      · rintro ⟨hx0, hle⟩
        have h2 : (x 2 - 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
        have hx2 : 1 ≤ x 2 := by nlinarith
        exact ⟨by linarith, hx0, hle⟩
    rw [hEq]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Ambient 2) (|c| + 4)) ?_ ?_
    · have h1 : IsClosed {x : Ambient 2 | x 0 = c} :=
        isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const
      have h2 : IsClosed {x : Ambient 2 | x 1 ^ 2 + (x 2 - 2) ^ 2 ≤ 1} :=
        isClosed_le (((EuclideanSpace.proj 1).continuous.pow 2).add
          (((EuclideanSpace.proj 2).continuous.sub continuous_const).pow 2)) continuous_const
      exact h1.inter h2
    · intro x ⟨hx0, hle⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 2 - 2)]
      have h2 : (x 2 - 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
      have hsq : ‖x‖ ^ 2 ≤ (|c| + 4) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hx0sq : x 0 ^ 2 = c ^ 2 := by rw [hx0]
        have hx2sq : x 2 ^ 2 ≤ 9 := by nlinarith
        nlinarith [abs_nonneg c, sq_abs c]
      exact le_of_sq_le_sq hsq (by positivity)

private lemma mem_carrier_iff (c : ℝ) (x : Ambient 2) :
    x ∈ carrier (diskSurface c) ↔ x 0 = c ∧ x 1 ^ 2 + (x 2 - 2) ^ 2 ≤ 1 := by
  simp only [carrier, diskSurface, mem_ofPred_eq, height, fin_last_two, inner_basis, sub_eq_zero,
    sub_nonneg]
  constructor
  · rintro ⟨_, h0, hle⟩
    exact ⟨h0, hle⟩
  · rintro ⟨h0, hle⟩
    have h2 : (x 2 - 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
    exact ⟨by nlinarith, h0, hle⟩

private lemma mem_boundary_iff (c : ℝ) (x : Ambient 2) :
    x ∈ boundary (diskSurface c) ↔ x 0 = c ∧ x 1 ^ 2 + (x 2 - 2) ^ 2 = 1 := by
  simp only [boundary, diskSurface, mem_ofPred_eq, height, fin_last_two, inner_basis, sub_eq_zero]
  constructor
  · rintro ⟨_, h0, hcut⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, heq⟩
    have h2 : (x 2 - 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
    exact ⟨by nlinarith, h0, by linarith⟩

private lemma carrier_height_bounds {c : ℝ} {x : Ambient 2}
    (hx : x ∈ carrier (diskSurface c)) :
    1 ≤ height (n := 2) x ∧ height (n := 2) x ≤ 3 := by
  rw [mem_carrier_iff] at hx
  have h2 : (x 2 - 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  simp only [height, fin_last_two]
  constructor <;> nlinarith

private lemma normal_diskSurface (c : ℝ) (x : Ambient 2) :
    normal (diskSurface c) x = basis (n := 2) 0 := by
  have hL : HasFDerivAt (diskSurface c).level (innerSL ℝ (basis (n := 2) 0)) x :=
    (innerSL ℝ (basis (n := 2) 0)).hasFDerivAt.sub_const c
  have hg : gradient (diskSurface c).level x = basis (n := 2) 0 := by
    rw [grad_of_fderiv hL, symm_innerSL]
  simp [normal, hg, norm_basis]

private lemma mean_diskSurface (c : ℝ) (x : Ambient 2) :
    mean (diskSurface c) x = 0 := by
  have hnorm : normal (diskSurface c) = fun _ => basis (n := 2) 0 := funext (normal_diskSurface c)
  have hht : height (n := 2) (basis (n := 2) 0) = 0 := by
    simp [height, fin_last_two, basis_apply]
  simp [mean, hnorm, hht]

private lemma tangentGrad_const_one (c : ℝ) (x : Ambient 2) :
    tangentGradSize (diskSurface c) (fun _ => (1 : ℝ)) x = 0 := by
  simp [tangentGradSize]

private lemma normalDeriv_const_one (c : ℝ) (x : Ambient 2) :
    normalDerivative (diskSurface c) (fun _ => (1 : ℝ)) x = x 0 := by
  have hht : height (n := 2) (basis (n := 2) 0) = 0 := by
    simp [height, fin_last_two, basis_apply]
  simp [normalDerivative, normal_diskSurface, basis_inner, hht]

private noncomputable def diskEmbed : EuclideanSpace ℝ (Fin 2) → Ambient 2 :=
  fun u => WithLp.toLp 2 ![0, u 0, 2 + u 1]

private lemma diskEmbed_isometry : Isometry diskEmbed := by
  refine Isometry.of_dist_eq fun u v => ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp [diskEmbed, Real.dist_eq, sq_abs]

private lemma diskEmbed_image :
    diskEmbed '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = carrier (diskSurface 0) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_carrier_iff]
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu
    refine ⟨rfl, ?_⟩
    simpa [diskEmbed] using hu
  · intro hx
    rw [mem_carrier_iff] at hx
    refine ⟨WithLp.toLp 2 ![x 1, x 2 - 2], ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa using hx.2
    · ext i
      fin_cases i
      · exact hx.1.symm
      · rfl
      · simp [diskEmbed]

private lemma shift_isometry (c : ℝ) :
    Isometry (fun x : Ambient 2 => c • basis (n := 2) 0 + x) :=
  isometry_add_left (c • basis (n := 2) 0)

private lemma shift_carrier (c : ℝ) :
    (fun x : Ambient 2 => c • basis (n := 2) 0 + x) '' carrier (diskSurface 0) =
      carrier (diskSurface c) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_carrier_iff] at hx ⊢
    simp [basis_apply, hx.1, hx.2]
  · intro hy
    rw [mem_carrier_iff] at hy
    refine ⟨(-c) • basis (n := 2) 0 + y, ?_, ?_⟩
    · rw [mem_carrier_iff]
      simp [basis_apply, hy.1, hy.2]
    · ext i; simp

private lemma shift_boundary (c : ℝ) :
    (fun x : Ambient 2 => c • basis (n := 2) 0 + x) '' boundary (diskSurface 0) =
      boundary (diskSurface c) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_boundary_iff] at hx ⊢
    simp [basis_apply, hx.1, hx.2]
  · intro hy
    rw [mem_boundary_iff] at hy
    refine ⟨(-c) • basis (n := 2) 0 + y, ?_, ?_⟩
    · rw [mem_boundary_iff]
      simp [basis_apply, hy.1, hy.2]
    · ext i; simp

private lemma hausdorff_carrier_pos_lt_top (c : ℝ) :
    0 < μHE[2] (carrier (diskSurface c)) ∧ μHE[2] (carrier (diskSurface c)) < ⊤ := by
  have hshift : μHE[2] (carrier (diskSurface c)) = μHE[2] (carrier (diskSurface 0)) := by
    rw [← shift_carrier c, (shift_isometry c).euclideanHausdorffMeasure_image]
  rw [hshift, ← diskEmbed_image, diskEmbed_isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  exact ⟨Metric.measure_closedBall_pos volume 0 one_pos,
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top⟩

private noncomputable def circleCurve (t : ℝ) : Ambient 2 :=
  WithLp.toLp 2 ![0, Real.cos t, 2 + Real.sin t]

private lemma circleCurve_lipschitz : LipschitzWith 2 circleCurve := by
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  have hcos : |Real.cos t - Real.cos s| ≤ |t - s| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul t s
  have hsin : |Real.sin t - Real.sin s| ≤ |t - s| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t s
  have h1 : (Real.cos t - Real.cos s) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs (Real.cos t - Real.cos s), ← sq_abs (t - s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  have h2 : (Real.sin t - Real.sin s) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs (Real.sin t - Real.sin s), ← sq_abs (t - s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  simp only [circleCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.dist_eq, sub_self, abs_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add, sq_abs]
  norm_num
  nlinarith [sq_nonneg (t - s)]

private lemma boundary_subset_circleCurve :
    boundary (diskSurface 0) ⊆ circleCurve '' Set.Icc (-4 : ℝ) 4 := by
  intro x hx
  rw [mem_boundary_iff] at hx
  let z : ℂ := ⟨x 1, x 2 - 2⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : z.re * z.re + z.im * z.im = 1 := by simpa [z, sq] using hx.2
    rw [this, Real.sqrt_one]
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  refine ⟨Complex.arg z, ⟨?_, ?_⟩, ?_⟩
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_lt_four]
  · linarith [Complex.arg_le_pi z, Real.pi_lt_four]
  · have hcos : Real.cos (Complex.arg z) = x 1 := by
      simpa [z, hz] using Complex.cos_arg hz0
    have hsin : Real.sin (Complex.arg z) = x 2 - 2 := by
      simpa [z, hz] using Complex.sin_arg z
    ext i
    fin_cases i
    · exact hx.1.symm
    · exact hcos
    · simp [circleCurve, hsin]

private lemma hausdorff_Icc_lt_top :
    (μH[(1 : ℝ)] : Measure ℝ) (Set.Icc (-4 : ℝ) 4) < ⊤ := by
  let p : (Fin 1 → ℝ) → ℝ := fun f => f 0
  have hp : Isometry p := by
    refine Isometry.of_dist_eq fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, Pi.norm_def]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i; fin_cases i; simp
    rw [huniv, Finset.sup_singleton]
    simp [p]
  have himg : p '' Set.univ.pi (fun _ : Fin 1 => Set.Icc (-4 : ℝ) 4) = Set.Icc (-4 : ℝ) 4 := by
    ext t
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf 0 (mem_univ 0)
    · intro ht
      exact ⟨fun _ => t, fun _ _ => ht, rfl⟩
  rw [← himg, hp.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hpi : (μH[(1 : ℝ)] : Measure (Fin 1 → ℝ)) = volume := by
    simpa only [Fintype.card_fin, Nat.cast_one] using
      (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 1))
  rw [hpi]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

private lemma hausdorff_boundary_lt_top (c : ℝ) :
    μHE[1] (boundary (diskSurface c)) < ⊤ := by
  have hshift : μHE[1] (boundary (diskSurface c)) = μHE[1] (boundary (diskSurface 0)) := by
    rw [← shift_boundary c, (shift_isometry c).euclideanHausdorffMeasure_image]
  rw [hshift]
  refine lt_of_le_of_lt (measure_mono boundary_subset_circleCurve) ?_
  rw [Measure.euclideanHausdorffMeasure_def 1, Measure.smul_apply]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  have hlip : (μH[(↑(1 : ℕ) : ℝ)] : Measure (Ambient 2)) (circleCurve '' Set.Icc (-4 : ℝ) 4) ≤
      ↑(2 : ℝ≥0) ^ (1 : ℝ) * (μH[(1 : ℝ)] : Measure ℝ) (Set.Icc (-4 : ℝ) 4) := by
    simpa only [Nat.cast_one] using
      (circleCurve_lipschitz.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)
        (Set.Icc (-4 : ℝ) 4))
  refine lt_of_le_of_lt hlip ?_
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hausdorff_Icc_lt_top

end DisproofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := by
  classical
  intro hmain
  obtain ⟨C, hC, hbound⟩ := hmain 2 le_rfl
  let V : ℝ≥0∞ := μHE[2] (OMA.S_arxiv_2205_12582.carrier (DisproofAux.diskSurface 0))
  have hV_pos : 0 < V := (DisproofAux.hausdorff_carrier_pos_lt_top 0).1
  have hV_lt : V < ⊤ := (DisproofAux.hausdorff_carrier_pos_lt_top 0).2
  have hV_real_pos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  let L : ℝ≥0∞ := μHE[1] (OMA.S_arxiv_2205_12582.boundary (DisproofAux.diskSurface 0))
  have hL_lt : L < ⊤ := DisproofAux.hausdorff_boundary_lt_top 0
  let A_low : ℝ := (1 / 9 : ℝ) * V.toReal
  have hA_low_pos : 0 < A_low := by positivity
  let c : ℝ := (L.toReal + 1) / A_low
  have hc_pos : 0 < c := by positivity
  let M := DisproofAux.diskSurface c
  have hIneq := hbound M (fun _ => 1) contDiffOn_const (fun _ _ => zero_lt_one)
  have hRHS_nonneg :
      0 ≤ C * (∫ x, (1 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) ∂OMA.S_arxiv_2205_12582.area M) ^
        (((2 : ℝ) - 1) / (2 : ℝ)) := by
    refine mul_nonneg hC.le (Real.rpow_nonneg ?_ _)
    exact MeasureTheory.integral_nonneg fun _ => by norm_num
  have hcar_meas : MeasurableSet (OMA.S_arxiv_2205_12582.carrier M) := by
    have h1 : IsClosed (OMA.S_arxiv_2205_12582.carrier M) := by
      have : OMA.S_arxiv_2205_12582.carrier M =
          {x : OMA.S_arxiv_2205_12582.Ambient 2 | x 0 = c ∧ x 1 ^ 2 + (x 2 - 2) ^ 2 ≤ 1} := by
        ext x; exact DisproofAux.mem_carrier_iff c x
      rw [this]
      exact (isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj 1).continuous.pow 2).add
          (((EuclideanSpace.proj 2).continuous.sub continuous_const).pow 2)) continuous_const)
    exact h1.measurableSet
  have hbd_meas : MeasurableSet (OMA.S_arxiv_2205_12582.boundary M) := by
    have : OMA.S_arxiv_2205_12582.boundary M =
        {x : OMA.S_arxiv_2205_12582.Ambient 2 | x 0 = c ∧ x 1 ^ 2 + (x 2 - 2) ^ 2 = 1} := by
      ext x; exact DisproofAux.mem_boundary_iff c x
    rw [this]
    exact ((isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_eq (((EuclideanSpace.proj 1).continuous.pow 2).add
        (((EuclideanSpace.proj 2).continuous.sub continuous_const).pow 2))
        continuous_const)).measurableSet
  have hcar_eq_V : μHE[2] (OMA.S_arxiv_2205_12582.carrier M) = V := by
    change μHE[2] (OMA.S_arxiv_2205_12582.carrier (DisproofAux.diskSurface c)) = V
    rw [← DisproofAux.shift_carrier c, (DisproofAux.shift_isometry c).euclideanHausdorffMeasure_image]
  have hbd_eq_L : μHE[1] (OMA.S_arxiv_2205_12582.boundary M) = L := by
    change μHE[1] (OMA.S_arxiv_2205_12582.boundary (DisproofAux.diskSurface c)) = L
    rw [← DisproofAux.shift_boundary c, (DisproofAux.shift_isometry c).euclideanHausdorffMeasure_image]
  have harea_univ_eq :
      (OMA.S_arxiv_2205_12582.area M) Set.univ =
        ∫⁻ x in OMA.S_arxiv_2205_12582.carrier M, OMA.S_arxiv_2205_12582.density 2 x ∂μHE[2] := by
    rw [OMA.S_arxiv_2205_12582.area, Measure.restrict_apply_univ,
      withDensity_apply _ hcar_meas]
  have harea_ge : ENNReal.ofReal (1 / 9 : ℝ) * V ≤ (OMA.S_arxiv_2205_12582.area M) Set.univ := by
    rw [harea_univ_eq, ← hcar_eq_V]
    calc ENNReal.ofReal (1 / 9 : ℝ) * μHE[2] (OMA.S_arxiv_2205_12582.carrier M)
        = ∫⁻ _ in OMA.S_arxiv_2205_12582.carrier M, ENNReal.ofReal (1 / 9 : ℝ) ∂μHE[2] := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in OMA.S_arxiv_2205_12582.carrier M, OMA.S_arxiv_2205_12582.density 2 x ∂μHE[2] := by
            refine lintegral_mono_ae ?_
            refine ae_restrict_of_forall_mem hcar_meas fun x hx => ?_
            have hht := DisproofAux.carrier_height_bounds hx
            simp only [OMA.S_arxiv_2205_12582.density]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 : (OMA.S_arxiv_2205_12582.height (n := 2) x) ^ 2 ≤ 9 := by nlinarith
            have h3pos : 0 < (OMA.S_arxiv_2205_12582.height (n := 2) x) ^ 2 := by nlinarith
            rw [inv_pow, one_div]
            exact (inv_anti₀ h3pos h3).trans_eq' rfl
  have harea_le : (OMA.S_arxiv_2205_12582.area M) Set.univ ≤ V := by
    rw [harea_univ_eq, ← hcar_eq_V]
    calc ∫⁻ x in OMA.S_arxiv_2205_12582.carrier M, OMA.S_arxiv_2205_12582.density 2 x ∂μHE[2]
        ≤ ∫⁻ _ in OMA.S_arxiv_2205_12582.carrier M, (1 : ℝ≥0∞) ∂μHE[2] := by
            refine lintegral_mono_ae ?_
            refine ae_restrict_of_forall_mem hcar_meas fun x hx => ?_
            have hht := DisproofAux.carrier_height_bounds hx
            simp only [OMA.S_arxiv_2205_12582.density]
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 1 ≤ OMA.S_arxiv_2205_12582.height (n := 2) x := hht.1
            have hinv : (OMA.S_arxiv_2205_12582.height (n := 2) x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
            nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ OMA.S_arxiv_2205_12582.height (n := 2) x)]
      _ = μHE[2] (OMA.S_arxiv_2205_12582.carrier M) := by simp
  have harea_lt : (OMA.S_arxiv_2205_12582.area M) Set.univ < ⊤ := lt_of_le_of_lt harea_le hV_lt
  have harea_real_ge : A_low ≤ (OMA.S_arxiv_2205_12582.area M).real Set.univ := by
    have hto : (ENNReal.ofReal (1 / 9 : ℝ) * V).toReal ≤
        ((OMA.S_arxiv_2205_12582.area M) Set.univ).toReal :=
      ENNReal.toReal_mono harea_lt.ne harea_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
  have hbd_univ_eq :
      (OMA.S_arxiv_2205_12582.boundaryArea M) Set.univ =
        ∫⁻ x in OMA.S_arxiv_2205_12582.boundary M,
          OMA.S_arxiv_2205_12582.density 1 x ∂μHE[1] := by
    rw [OMA.S_arxiv_2205_12582.boundaryArea, Measure.restrict_apply_univ,
      withDensity_apply _ hbd_meas]
  have hbd_le : (OMA.S_arxiv_2205_12582.boundaryArea M) Set.univ ≤ L := by
    rw [hbd_univ_eq, ← hbd_eq_L]
    calc ∫⁻ x in OMA.S_arxiv_2205_12582.boundary M, OMA.S_arxiv_2205_12582.density 1 x ∂μHE[1]
        ≤ ∫⁻ _ in OMA.S_arxiv_2205_12582.boundary M, (1 : ℝ≥0∞) ∂μHE[1] := by
            refine lintegral_mono_ae ?_
            refine ae_restrict_of_forall_mem hbd_meas fun x hx => ?_
            have hht := DisproofAux.carrier_height_bounds (by
              rw [DisproofAux.mem_carrier_iff]; rw [DisproofAux.mem_boundary_iff] at hx
              exact ⟨hx.1, hx.2.le⟩)
            simp only [OMA.S_arxiv_2205_12582.density, pow_one]
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hht.1)
      _ = μHE[1] (OMA.S_arxiv_2205_12582.boundary M) := by simp
  have hbd_real_le : (OMA.S_arxiv_2205_12582.boundaryArea M).real Set.univ ≤ L.toReal :=
    ENNReal.toReal_mono hL_lt.ne hbd_le
  have hmain_int :
      (∫ x, OMA.S_arxiv_2205_12582.radial x *
          Real.sqrt ((1 : ℝ) ^ 2 * OMA.S_arxiv_2205_12582.mean M x ^ 2 +
            OMA.S_arxiv_2205_12582.tangentGradSize M (fun _ => 1) x ^ 2) -
          OMA.S_arxiv_2205_12582.normalDerivative M (fun _ => 1) x
        ∂OMA.S_arxiv_2205_12582.area M) =
        -c * (OMA.S_arxiv_2205_12582.area M).real Set.univ := by
    have hae : ∀ᵐ x ∂OMA.S_arxiv_2205_12582.area M,
        OMA.S_arxiv_2205_12582.radial x *
          Real.sqrt ((1 : ℝ) ^ 2 * OMA.S_arxiv_2205_12582.mean M x ^ 2 +
            OMA.S_arxiv_2205_12582.tangentGradSize M (fun _ => 1) x ^ 2) -
          OMA.S_arxiv_2205_12582.normalDerivative M (fun _ => 1) x = -c := by
      rw [OMA.S_arxiv_2205_12582.area]
      refine ae_restrict_of_forall_mem hcar_meas fun x hx => ?_
      have hx0 : x 0 = c := (DisproofAux.mem_carrier_iff c x).mp hx |>.1
      rw [DisproofAux.mean_diskSurface, DisproofAux.tangentGrad_const_one,
        DisproofAux.normalDeriv_const_one, hx0]
      simp
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
  have hbd_int :
      (∫ _ : OMA.S_arxiv_2205_12582.Ambient 2, (1 : ℝ) ∂OMA.S_arxiv_2205_12582.boundaryArea M) =
        (OMA.S_arxiv_2205_12582.boundaryArea M).real Set.univ := by
    simp [integral_const]
  have hlhs_eq : OMA.S_arxiv_2205_12582.lhs M (fun _ => 1) =
      -c * (OMA.S_arxiv_2205_12582.area M).real Set.univ +
        (OMA.S_arxiv_2205_12582.boundaryArea M).real Set.univ := by
    rw [OMA.S_arxiv_2205_12582.lhs, hmain_int, hbd_int]
  have hlhs_neg : OMA.S_arxiv_2205_12582.lhs M (fun _ => 1) ≤ -1 := by
    rw [hlhs_eq]
    have hmul : c * A_low ≤ c * (OMA.S_arxiv_2205_12582.area M).real Set.univ :=
      mul_le_mul_of_nonneg_left harea_real_ge hc_pos.le
    have hcA : c * A_low = L.toReal + 1 := by
      dsimp [c]
      field_simp [hA_low_pos.ne']
    linarith
  linarith
