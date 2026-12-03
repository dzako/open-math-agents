import OMAStatements.S_mo_383826

namespace OMA.P_mo_383826

open OMA.S_mo_383826
open scoped ContDiff

/-! ### Part 1: Refutation of Question 1 via `X₀(x, y) = (x^2 + y^2, 0)` -/

private def X₀ (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 0) ^ 2 + (p 1) ^ 2, 0]

private lemma X₀_contDiff : ContDiff ℝ ∞ X₀ := by
  refine contDiff_pi.mpr fun k => ?_
  fin_cases k
  · simp only [X₀]
    exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)
  · simp only [X₀]
    exact contDiff_const

private lemma fderiv_X₀ (p v : Fin 2 → ℝ) :
    fderiv ℝ X₀ p v = ![2 * p 0 * v 0 + 2 * p 1 * v 1, 0] := by
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => (q 0) ^ 2 + (q 1) ^ 2)
      ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
       (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
    have hq0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    have hq1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
    have hadd := (hq0.fun_mul hq0).fun_add (hq1.fun_mul hq1)
    have hadd' : HasFDerivAt (fun q : Fin 2 → ℝ => (q 0) ^ 2 + (q 1) ^ 2)
        ((p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
          p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
         (p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 +
          p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) p := by
      simpa only [sq] using hadd
    convert hadd' using 1
    ext w
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun _ : Fin 2 → ℝ => (0 : ℝ)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_const 0 p
  have hpi : HasFDerivAt X₀
      (ContinuousLinearMap.pi fun k : Fin 2 =>
        match k with
        | ⟨0, _⟩ => (2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
            (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
        | ⟨1, _⟩ => 0) p := by
    refine hasFDerivAt_pi.mpr fun k => ?_
    fin_cases k
    · exact h0
    · exact h1
  rw [hpi.fderiv]
  ext k
  fin_cases k <;> simp [ContinuousLinearMap.pi_apply]

private lemma metric_det_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (p : Fin 2 → ℝ) : 0 < (g p).det := by
  have hsymm := hg.2.1 p
  have hpos := hg.2.2 p
  have h00 : 0 < g p 0 0 := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have h := hpos ![1, 0] hv
    simpa [riemannianInner, Fin.sum_univ_two] using h
  have h11 : 0 < g p 1 1 := by
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    have h := hpos ![0, 1] hv
    simpa [riemannianInner, Fin.sum_univ_two] using h
  have hv : (![g p 1 1, -g p 0 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this; linarith
  have hq := hpos ![g p 1 1, -g p 0 1] hv
  simp only [riemannianInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hsymm 1 0] at hq
  rw [Matrix.det_fin_two, hsymm 1 0]
  nlinarith

private lemma christoffel_continuous {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (k i j : Fin 2) :
    Continuous (fun p => christoffel g p k i j) := by
  have hginv_cont : ∀ a b : Fin 2, Continuous (fun p => (g p)⁻¹ a b) := by
    intro a b
    have hdet_ne : ∀ p, (g p).det ≠ 0 := fun p => (metric_det_pos hg p).ne'
    have hdet_cont : Continuous (fun p => (g p).det) := by
      simp_rw [Matrix.det_fin_two]
      exact (((hg.1 0 0).continuous.mul (hg.1 1 1).continuous).sub
        ((hg.1 0 1).continuous.mul (hg.1 1 0).continuous))
    have hadj_cont : Continuous (fun p => (g p).adjugate a b) := by
      simp_rw [Matrix.adjugate_fin_two]
      fin_cases a <;> fin_cases b
      · exact (hg.1 1 1).continuous
      · exact (hg.1 0 1).continuous.neg
      · exact (hg.1 1 0).continuous.neg
      · exact (hg.1 0 0).continuous
    have heq : (fun p => (g p)⁻¹ a b) = fun p => (g p).det⁻¹ * (g p).adjugate a b := by
      ext p; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cont.inv₀ hdet_ne).mul hadj_cont
  have hd_cont : ∀ a b c : Fin 2, Continuous (fun p => fderiv ℝ (fun q => g q a b) p (Pi.single c (1 : ℝ))) :=
    fun a b c => ((hg.1 a b).continuous_fderiv (by simp)).clm_apply continuous_const
  unfold christoffel
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => ?_)
  exact (hginv_cont k l).mul (((hd_cont l j i).add (hd_cont i l j)).sub (hd_cont i j l))

private lemma not_question1 :
    ¬ (∀ X : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ ∞ X →
        ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
          IsSmoothRiemannianMetric g ∧
          ∃ V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ),
            IsGlobalOrthonormalFrame g V ∧ MapsFrameToSasakianOrth g X V) := by
  intro hQ1
  obtain ⟨g, hg, V, hV_frame, hV_orth⟩ := hQ1 X₀ X₀_contDiff
  have hprod_zero : ∀ u : Fin 2 → ℝ,
      (u 0 * V 0 0 0 + u 1 * V 0 0 1) * (u 0 * V 1 0 0 + u 1 * V 1 0 1) = 0 := by
    intro u
    -- For `t > 0`, consider `p = t • u` and divide `g_p(∇_{V 0} X₀, ∇_{V 1} X₀) = 0` by `t^2`
    let W : Fin 2 → ℝ → (Fin 2 → ℝ) := fun a t k =>
      (if k = 0 then 2 * (u 0 * V a (t • u) 0 + u 1 * V a (t • u) 1) else 0) +
      t * ((u 0) ^ 2 + (u 1) ^ 2) * ∑ i : Fin 2, christoffel g (t • u) k i 0 * V a (t • u) i
    have hcov_eq : ∀ a : Fin 2, ∀ t : ℝ, covDeriv g X₀ (t • u) (V a (t • u)) = t • W a t := by
      intro a t
      ext k
      fin_cases k
      · change fderiv ℝ X₀ (t • u) (V a (t • u)) 0 +
            ∑ i : Fin 2, ∑ j : Fin 2, christoffel g (t • u) 0 i j * V a (t • u) i * X₀ (t • u) j =
            t * W a t 0
        simp only [fderiv_X₀, X₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero, W, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        ring
      · change fderiv ℝ X₀ (t • u) (V a (t • u)) 1 +
            ∑ i : Fin 2, ∑ j : Fin 2, christoffel g (t • u) 1 i j * V a (t • u) i * X₀ (t • u) j =
            t * W a t 1
        simp only [fderiv_X₀, X₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero, W, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
          zero_add, Pi.smul_apply, smul_eq_mul]
        ring
    let F : ℝ → ℝ := fun t => riemannianInner g (t • u) (W 0 t) (W 1 t)
    have hW_orth : ∀ t : ℝ, t ≠ 0 → F t = 0 := by
      intro t ht
      have h0 := hV_orth (t • u) 0 1 (by decide)
      have h1 := hV_frame.2 (t • u) 0 1
      simp only [sasakianInnerDX, h1, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        zero_add, hcov_eq] at h0
      have hscale : riemannianInner g (t • u) (t • W 0 t) (t • W 1 t) = t ^ 2 * F t := by
        simp only [F, riemannianInner, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        ring
      rw [hscale] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 ht)
    have hW_cont : ∀ a : Fin 2, ∀ k : Fin 2, Continuous (fun t : ℝ => W a t k) := by
      intro a k
      have hV_c : ∀ j : Fin 2, Continuous (fun t : ℝ => V a (t • u) j) := fun j =>
        (continuous_apply j).comp ((hV_frame.1 a).continuous.comp (continuous_id.smul continuous_const))
      have hΓ_c : ∀ i : Fin 2, Continuous (fun t : ℝ => christoffel g (t • u) k i 0) := fun i =>
        (christoffel_continuous hg k i 0).comp (continuous_id.smul continuous_const)
      dsimp only [W]
      refine Continuous.add ?_ ?_
      · split_ifs
        · exact continuous_const.mul ((continuous_const.mul (hV_c 0)).add (continuous_const.mul (hV_c 1)))
        · exact continuous_const
      · exact (continuous_id.mul continuous_const).mul
          (continuous_finsetSum Finset.univ fun i _ => (hΓ_c i).mul (hV_c i))
    have hF_cont : Continuous F := by
      change Continuous (fun t => ∑ i : Fin 2, ∑ j : Fin 2, g (t • u) i j * W 0 t i * W 1 t j)
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      exact (((hg.1 i j).continuous.comp (continuous_id.smul continuous_const)).mul
        (hW_cont 0 i)).mul (hW_cont 1 j)
    have hval0 : F 0 = 0 := by
      have htend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (F 0)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact hF_cont.continuousAt.tendsto.comp h1
      have hzero : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr fun n => (hW_orth _ (by positivity)).symm
      exact tendsto_nhds_unique htend hzero
    dsimp only [F] at hval0
    simp only [zero_smul, riemannianInner, Fin.sum_univ_two, W, zero_mul, add_zero, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_zero] at hval0
    have hfactor : g 0 0 0 * ((u 0 * V 0 0 0 + u 1 * V 0 0 1) * (u 0 * V 1 0 0 + u 1 * V 1 0 1)) = 0 := by
      linarith
    have hg00 : 0 < g 0 0 0 := by
      have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
      have h := hg.2.2 0 ![1, 0] hv
      simpa [riemannianInner, Fin.sum_univ_two] using h
    exact (mul_eq_zero.mp hfactor).resolve_left hg00.ne'
  have hV0_ne : V 0 0 ≠ 0 := by
    intro h0
    have h := hV_frame.2 0 0 0
    simp [h0, riemannianInner] at h
  have hV1_ne : V 1 0 ≠ 0 := by
    intro h0
    have h := hV_frame.2 0 1 1
    simp [h0, riemannianInner] at h
  have hsq0 : 0 < (V 0 0 0) ^ 2 + (V 0 0 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : V 0 0 0 = 0 := by nlinarith [sq_nonneg (V 0 0 0), sq_nonneg (V 0 0 1)]
    have h1 : V 0 0 1 = 0 := by nlinarith [sq_nonneg (V 0 0 0), sq_nonneg (V 0 0 1)]
    exact hV0_ne (funext fun i => by fin_cases i <;> assumption)
  have hsq1 : 0 < (V 1 0 0) ^ 2 + (V 1 0 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : V 1 0 0 = 0 := by nlinarith [sq_nonneg (V 1 0 0), sq_nonneg (V 1 0 1)]
    have h1 : V 1 0 1 = 0 := by nlinarith [sq_nonneg (V 1 0 0), sq_nonneg (V 1 0 1)]
    exact hV1_ne (funext fun i => by fin_cases i <;> assumption)
  have hdot : V 0 0 0 * V 1 0 0 + V 0 0 1 * V 1 0 1 = 0 := by
    have h := hprod_zero (V 0 0)
    have h1 : V 0 0 0 * V 0 0 0 + V 0 0 1 * V 0 0 1 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp h).resolve_left h1
  have hsum := hprod_zero (V 0 0 + V 1 0)
  simp only [Pi.add_apply] at hsum
  have hpos_prod : 0 < ((V 0 0 0 + V 1 0 0) * V 0 0 0 + (V 0 0 1 + V 1 0 1) * V 0 0 1) *
      ((V 0 0 0 + V 1 0 0) * V 1 0 0 + (V 0 0 1 + V 1 0 1) * V 1 0 1) := by
    have ha : (V 0 0 0 + V 1 0 0) * V 0 0 0 + (V 0 0 1 + V 1 0 1) * V 0 0 1 =
        (V 0 0 0) ^ 2 + (V 0 0 1) ^ 2 := by linarith
    have hb : (V 0 0 0 + V 1 0 0) * V 1 0 0 + (V 0 0 1 + V 1 0 1) * V 1 0 1 =
        (V 1 0 0) ^ 2 + (V 1 0 1) ^ 2 := by linarith
    rw [ha, hb]
    exact mul_pos hsq0 hsq1
  linarith

/-! ### Part 2: Refutation of Question 2 via non-vanishing `X₁(x, y) = (1 + x^2 + y^2, x + y)` -/

private def X₁ (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + (p 0) ^ 2 + (p 1) ^ 2, p 0 + p 1]

private lemma X₁_contDiff : ContDiff ℝ ∞ X₁ := by
  refine contDiff_pi.mpr fun k => ?_
  fin_cases k
  · simp only [X₁]
    exact (contDiff_const.add ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2)).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)
  · simp only [X₁]
    exact (contDiff_apply ℝ ℝ (0 : Fin 2)).add (contDiff_apply ℝ ℝ (1 : Fin 2))

private lemma X₁_ne_zero (p : Fin 2 → ℝ) : X₁ p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [X₁, Matrix.cons_val_zero, Pi.zero_apply] at h0
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

private lemma fderiv_X₁ (p v : Fin 2 → ℝ) :
    fderiv ℝ X₁ p v = ![2 * p 0 * v 0 + 2 * p 1 * v 1, v 0 + v 1] := by
  have hq0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hq1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => 1 + (q 0) ^ 2 + (q 1) ^ 2)
      ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
       (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
    have hadd := ((hasFDerivAt_const (1 : ℝ) p).fun_add (hq0.fun_mul hq0)).fun_add (hq1.fun_mul hq1)
    have hadd' : HasFDerivAt (fun q : Fin 2 → ℝ => 1 + (q 0) ^ 2 + (q 1) ^ 2)
        ((0 + (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
          p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) +
         (p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 +
          p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) p := by
      simpa only [sq] using hadd
    convert hadd' using 1
    ext w
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0 + q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
    hq0.add hq1
  have hpi : HasFDerivAt X₁
      (ContinuousLinearMap.pi fun k : Fin 2 =>
        match k with
        | ⟨0, _⟩ => (2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
            (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
        | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
    refine hasFDerivAt_pi.mpr fun k => ?_
    fin_cases k
    · exact h0
    · exact h1
  rw [hpi.fderiv]
  ext k
  fin_cases k <;> simp [ContinuousLinearMap.pi_apply]

private lemma christoffel_eucl (p : Fin 2 → ℝ) (k i j : Fin 2) :
    christoffel (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p k i j = 0 := by
  simp [christoffel]

private lemma abs_arg_lt_pi_div_four {z : ℂ} (hre : 0 < z.re) (him : |z.im| < z.re) :
    |z.arg| < Real.pi / 4 := by
  have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg (by intro h; simp [h] at hre)
  have hsin : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hre)
  have hcos_pos : 0 < Real.cos z.arg := by rw [hcos]; exact div_pos hre hnorm_pos
  have harg_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hneg_le : Real.pi / 2 ≤ -z.arg := by linarith
      have hneg_lt : -z.arg ≤ Real.pi + Real.pi / 2 := by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      have hcn : Real.cos (-z.arg) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hneg_le hneg_lt
      rw [Real.cos_neg] at hcn
      linarith
    · by_contra hle
      push Not at hle
      have hcn : Real.cos z.arg ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Complex.arg_le_pi z, Real.pi_pos])
      linarith
  have htan : |Real.tan z.arg| < 1 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos, div_div_div_cancel_right₀ hnorm_pos.ne',
      abs_div, abs_of_pos hre]
    exact (div_lt_one hre).mpr him
  rw [abs_lt] at htan ⊢
  constructor
  · by_contra hle
    push Not at hle
    have htan_le : Real.tan z.arg ≤ Real.tan (-(Real.pi / 4)) :=
      Real.strictMonoOn_tan.monotoneOn harg_mem
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    rw [Real.tan_neg, Real.tan_pi_div_four] at htan_le
    linarith
  · by_contra hle
    push Not at hle
    have htan_ge : Real.tan (Real.pi / 4) ≤ Real.tan z.arg :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_mem hle
    rw [Real.tan_pi_div_four] at htan_ge
    linarith

private lemma eq_of_exp_I_eq_of_abs_sub_lt_two_pi {a b : ℝ}
    (hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I))
    (hlt : |a - b| < 2 * Real.pi) : a = b := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hreal : a - b = (k : ℝ) * (2 * Real.pi) := by
    have h1 : ((a - b : ℝ) : ℂ) * Complex.I = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      push_cast
      linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have habs_k : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_abs : |k| < 1 := by exact_mod_cast habs_k
    have := abs_lt.mp hk_abs
    omega
  rw [hk0] at hreal
  simp at hreal
  linarith

private lemma not_question2 :
    ¬ (∀ X : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ ∞ X → (∀ p, X p ≠ 0) →
        ∃ V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ),
          IsGlobalOrthonormalFrame (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) V ∧
          MapsFrameToSasakianOrth (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) X V) := by
  intro hQ2
  obtain ⟨V, hV_frame, hV_orth⟩ := hQ2 X₁ X₁_contDiff X₁_ne_zero
  -- Define the circle `γ(θ) = (1/2 + (1/4) cos θ, -1/2 + (1/4) sin θ)` around `(1/2, -1/2)`
  let γ : ℝ → (Fin 2 → ℝ) := fun θ => ![1 / 2 + Real.cos θ / 4, -(1 / 2) + Real.sin θ / 4]
  let z : ℝ → ℂ := fun θ => ⟨V 0 (γ θ) 0, V 0 (γ θ) 1⟩
  let q : ℝ → ℂ := fun θ => 1 + (⟨1 / 8, 1 / 8⟩ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℝ → ℂ := fun θ =>
    ⟨2 * ((γ θ 0) ^ 2 - (γ θ 1) ^ 2), 4 * (γ θ 0) * (γ θ 1) + 1⟩
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · change Continuous (fun θ : ℝ => 1 / 2 + Real.cos θ / 4)
      exact continuous_const.add (Real.continuous_cos.div_const 4)
    · change Continuous (fun θ : ℝ => -(1 / 2) + Real.sin θ / 4)
      exact continuous_const.add (Real.continuous_sin.div_const 4)
  have hz_cont : Continuous z := by
    have h0 : Continuous (fun θ => V 0 (γ θ) 0) :=
      (continuous_apply 0).comp ((hV_frame.1 0).continuous.comp hγ_cont)
    have h1 : Continuous (fun θ => V 0 (γ θ) 1) :=
      (continuous_apply 1).comp ((hV_frame.1 0).continuous.comp hγ_cont)
    have hsum : Continuous (fun θ => (V 0 (γ θ) 0 : ℂ) + (V 0 (γ θ) 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
    exact hsum.congr fun θ => by apply Complex.ext <;> simp [z]
  have hz_norm : ∀ θ : ℝ, ‖z θ‖ = 1 := by
    intro θ
    have h00 : V 0 (γ θ) 0 * V 0 (γ θ) 0 + V 0 (γ θ) 1 * V 0 (γ θ) 1 = 1 := by
      simpa [riemannianInner, Fin.sum_univ_two] using hV_frame.2 (γ θ) 0 0
    have hsq : ‖z θ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [z]
      linarith
    nlinarith [norm_nonneg (z θ)]
  have hz_per : ∀ θ : ℝ, z (θ + 2 * Real.pi) = z θ := by
    intro θ
    have hγp : γ (θ + 2 * Real.pi) = γ θ := by
      ext k; fin_cases k <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [z, hγp]
  -- Exact identity `w θ = ((1 - I) / 2) * exp(i θ) * q θ`
  have hw_eq : ∀ θ : ℝ, w θ = (⟨1 / 2, -(1 / 2)⟩ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * q θ := by
    intro θ
    apply Complex.ext
    · simp only [w, q, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    · simp only [w, q, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
  have hq_re : ∀ θ : ℝ, 3 / 4 ≤ (q θ).re := by
    intro θ
    simp only [q, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith [Real.neg_one_le_cos θ, Real.sin_le_one θ]
  have hq_im : ∀ θ : ℝ, |(q θ).im| ≤ 1 / 4 := by
    intro θ
    simp only [q, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, Real.neg_one_le_sin θ, Real.sin_le_one θ]
  have hq_ne : ∀ θ : ℝ, q θ ≠ 0 := fun θ h => by
    have := hq_re θ; rw [h] at this; simp at this; linarith
  have hw_ne : ∀ θ : ℝ, w θ ≠ 0 := by
    intro θ
    rw [hw_eq θ]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (hq_ne θ)
    intro h
    have := congrArg Complex.re h
    norm_num at this
  -- Orthogonality of `DX₁(V 0), DX₁(V 1)` forces `Im (w θ * star (z θ ^ 2)) = 0`
  have him_zero : ∀ θ : ℝ, (w θ * starRingEnd ℂ (z θ ^ 2)).im = 0 := by
    intro θ
    set p := γ θ
    have h00 : V 0 p 0 * V 0 p 0 + V 0 p 1 * V 0 p 1 = 1 := by
      simpa [riemannianInner, Fin.sum_univ_two] using hV_frame.2 p 0 0
    have h11 : V 1 p 0 * V 1 p 0 + V 1 p 1 * V 1 p 1 = 1 := by
      simpa [riemannianInner, Fin.sum_univ_two] using hV_frame.2 p 1 1
    have h01 : V 0 p 0 * V 1 p 0 + V 0 p 1 * V 1 p 1 = 0 := by
      simpa [riemannianInner, Fin.sum_univ_two] using hV_frame.2 p 0 1
    have horth : (V 0 p 0 * V 1 p 0 + V 0 p 1 * V 1 p 1) +
        ((2 * p 0 * V 0 p 0 + 2 * p 1 * V 0 p 1) * (2 * p 0 * V 1 p 0 + 2 * p 1 * V 1 p 1) +
         (V 0 p 0 + V 0 p 1) * (V 1 p 0 + V 1 p 1)) = 0 := by
      simpa [sasakianInnerDX, riemannianInner, covDeriv, christoffel_eucl, fderiv_X₁,
        Fin.sum_univ_two] using hV_orth p 0 1 (by decide)
    -- Let `σ = V 0 p 0 * V 1 p 1 - V 0 p 1 * V 1 p 0`; then `σ^2 = 1`, `V 1 p 0 = -σ * V 0 p 1`, `V 1 p 1 = σ * V 0 p 0`
    let σ : ℝ := V 0 p 0 * V 1 p 1 - V 0 p 1 * V 1 p 0
    have hσ_sq : σ ^ 2 = 1 := by
      have : σ ^ 2 + (V 0 p 0 * V 1 p 0 + V 0 p 1 * V 1 p 1) ^ 2 =
          (V 0 p 0 * V 0 p 0 + V 0 p 1 * V 0 p 1) * (V 1 p 0 * V 1 p 0 + V 1 p 1 * V 1 p 1) := by
        dsimp only [σ]; ring
      nlinarith
    have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ_sq; norm_num at hσ_sq
    have hV1_0 : V 1 p 0 = -σ * V 0 p 1 := by
      have : V 1 p 0 * (V 0 p 0 * V 0 p 0 + V 0 p 1 * V 0 p 1) =
          V 0 p 0 * (V 0 p 0 * V 1 p 0 + V 0 p 1 * V 1 p 1) - σ * V 0 p 1 := by
        dsimp only [σ]; ring
      nlinarith
    have hV1_1 : V 1 p 1 = σ * V 0 p 0 := by
      have : V 1 p 1 * (V 0 p 0 * V 0 p 0 + V 0 p 1 * V 0 p 1) =
          V 0 p 1 * (V 0 p 0 * V 1 p 0 + V 0 p 1 * V 1 p 1) + σ * V 0 p 0 := by
        dsimp only [σ]; ring
      nlinarith
    have hgoal_eq : (w θ * starRingEnd ℂ (z θ ^ 2)).im =
        (4 * (p 0) * (p 1) + 1) * ((V 0 p 0) ^ 2 - (V 0 p 1) ^ 2) -
        2 * ((p 0) ^ 2 - (p 1) ^ 2) * (2 * V 0 p 0 * V 0 p 1) := by
      simp only [w, z, p, sq, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re]
      ring
    rw [hgoal_eq]
    have hrel : σ * ((4 * (p 0) * (p 1) + 1) * ((V 0 p 0) ^ 2 - (V 0 p 1) ^ 2) -
        2 * ((p 0) ^ 2 - (p 1) ^ 2) * (2 * V 0 p 0 * V 0 p 1)) = 0 := by
      rw [hV1_0, hV1_1] at horth
      linarith
    exact (mul_eq_zero.mp hrel).resolve_left hσ_ne
  -- Consequently `r(θ) := Re (w θ * conj(z θ ^ 2))` is continuous, non-vanishing, hence constant sign `ε`
  let r : ℝ → ℝ := fun θ => (w θ * starRingEnd ℂ (z θ ^ 2)).re
  have hr_cont : Continuous r := by
    have hw_c : Continuous w := by
      rw [funext hw_eq]
      refine (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).mul ?_
      exact continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))
    exact Complex.continuous_re.comp (hw_c.mul (Complex.continuous_conj.comp (hz_cont.pow 2)))
  have hr_ne : ∀ θ : ℝ, r θ ≠ 0 := by
    intro θ h0
    have hprod : w θ * starRingEnd ℂ (z θ ^ 2) = 0 := by
      apply Complex.ext
      · exact h0
      · exact him_zero θ
    have hz_ne : z θ ≠ 0 := by intro h; have := hz_norm θ; simp [h] at this
    have hconj_ne : starRingEnd ℂ (z θ ^ 2) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (pow_ne_zero 2 hz_ne)
    exact (mul_eq_zero.mp hprod).elim (hw_ne θ) hconj_ne
  have hr_sign : (∀ θ : ℝ, 0 < r θ) ∨ (∀ θ : ℝ, r θ < 0) := by
    by_cases h0 : 0 < r 0
    · left
      intro θ
      by_contra hle
      push Not at hle
      have hlt : r θ < 0 := lt_of_le_of_ne hle (hr_ne θ)
      rcases le_total 0 θ with h0θ | hθ0
      · have h0mem : (0 : ℝ) ∈ Set.Icc (r θ) (r 0) := ⟨hlt.le, h0.le⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0θ hr_cont.continuousOn h0mem
        exact hr_ne c hc
      · have h0mem : (0 : ℝ) ∈ Set.Icc (r θ) (r 0) := ⟨hlt.le, h0.le⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc hθ0 hr_cont.continuousOn h0mem
        exact hr_ne c hc
    · right
      push Not at h0
      have h0lt : r 0 < 0 := lt_of_le_of_ne h0 (hr_ne 0)
      intro θ
      by_contra hge
      push Not at hge
      have hgt : 0 < r θ := lt_of_le_of_ne hge (hr_ne θ).symm
      rcases le_total 0 θ with h0θ | hθ0
      · have h0mem : (0 : ℝ) ∈ Set.Icc (r 0) (r θ) := ⟨h0lt.le, hgt.le⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0θ hr_cont.continuousOn h0mem
        exact hr_ne c hc
      · have h0mem : (0 : ℝ) ∈ Set.Icc (r 0) (r θ) := ⟨h0lt.le, hgt.le⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hθ0 hr_cont.continuousOn h0mem
        exact hr_ne c hc
  -- Therefore `(z θ₂ / z θ₁)^2 = exp(i (θ₂ - θ₁)) * exp(i (arg(q θ₂) - arg(q θ₁)))` for ALL `θ₁, θ₂`!
  have hz_sq_ratio : ∀ θ₁ θ₂ : ℝ,
      (z θ₂ / z θ₁) ^ 2 =
        Complex.exp ((((θ₂ - θ₁) + ((q θ₂).arg - (q θ₁).arg) : ℝ) : ℂ) * Complex.I) := by
    have hdir : ∀ θ : ℝ, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ t : ℝ, z t ^ 2 = (ε : ℂ) * (w t / (‖w t‖ : ℂ)) := by
      intro _
      rcases hr_sign with hpos | hneg
      · refine ⟨1, Or.inl rfl, fun t => ?_⟩
        have hmul : w t * starRingEnd ℂ (z t ^ 2) = (r t : ℂ) := by
          apply Complex.ext
          · simp [r]
          · simpa using him_zero t
        have hnorm_eq : r t = ‖w t‖ := by
          have h1 : ‖w t * starRingEnd ℂ (z t ^ 2)‖ = ‖(r t : ℂ)‖ := congrArg norm hmul
          rw [norm_mul, Complex.norm_conj, norm_pow, hz_norm t, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos t)] at h1
          exact h1.symm
        have hmul_z : (z t ^ 2) * starRingEnd ℂ (z t ^ 2) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz_norm t]; simp
        have hstep : w t = (‖w t‖ : ℂ) * z t ^ 2 := by
          calc w t = w t * (starRingEnd ℂ (z t ^ 2) * z t ^ 2) := by
                  rw [mul_comm (starRingEnd ℂ (z t ^ 2)), hmul_z, mul_one]
            _ = (w t * starRingEnd ℂ (z t ^ 2)) * z t ^ 2 := by ring
            _ = (‖w t‖ : ℂ) * z t ^ 2 := by rw [hmul, hnorm_eq]
        have hwn : (‖w t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne t))
        calc z t ^ 2 = ((‖w t‖ : ℂ) * z t ^ 2) / (‖w t‖ : ℂ) := (mul_div_cancel_left₀ _ hwn).symm
          _ = w t / (‖w t‖ : ℂ) := by rw [← hstep]
          _ = ((1 : ℝ) : ℂ) * (w t / (‖w t‖ : ℂ)) := by simp
      · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
        have hmul : w t * starRingEnd ℂ (z t ^ 2) = (r t : ℂ) := by
          apply Complex.ext
          · simp [r]
          · simpa using him_zero t
        have hnorm_eq : -r t = ‖w t‖ := by
          have h1 : ‖w t * starRingEnd ℂ (z t ^ 2)‖ = ‖(r t : ℂ)‖ := congrArg norm hmul
          rw [norm_mul, Complex.norm_conj, norm_pow, hz_norm t, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (hneg t)] at h1
          exact h1.symm
        have hmul_z : (z t ^ 2) * starRingEnd ℂ (z t ^ 2) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz_norm t]; simp
        have hstep : w t = -(‖w t‖ : ℂ) * z t ^ 2 := by
          calc w t = w t * (starRingEnd ℂ (z t ^ 2) * z t ^ 2) := by
                  rw [mul_comm (starRingEnd ℂ (z t ^ 2)), hmul_z, mul_one]
            _ = (w t * starRingEnd ℂ (z t ^ 2)) * z t ^ 2 := by ring
            _ = (r t : ℂ) * z t ^ 2 := by rw [hmul]
            _ = -(‖w t‖ : ℂ) * z t ^ 2 := by rw [← hnorm_eq]; push_cast; ring
        have hwn : (‖w t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne t))
        calc z t ^ 2 = -((-(‖w t‖ : ℂ) * z t ^ 2) / (‖w t‖ : ℂ)) := by field_simp [hwn]
          _ = -(w t / (‖w t‖ : ℂ)) := by rw [← hstep]
          _ = ((-1 : ℝ) : ℂ) * (w t / (‖w t‖ : ℂ)) := by push_cast; ring
    obtain ⟨ε, hε, hdir_eq⟩ := hdir 0
    have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hunit_w : ∀ t : ℝ, w t / (‖w t‖ : ℂ) =
        ((⟨1 / 2, -(1 / 2)⟩ : ℂ) / (‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ : ℂ)) *
        Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (((q t).arg : ℂ) * Complex.I) := by
      intro t
      have hq_polar : q t = (‖q t‖ : ℂ) * Complex.exp (((q t).arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (q t)).symm
      have hnorm_exp : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      have hnw : ‖w t‖ = ‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ * ‖q t‖ := by
        rw [hw_eq t, norm_mul, norm_mul, hnorm_exp, mul_one]
      have hqn : (‖q t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne t))
      have hcn : (‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h => ?_)
        have := congrArg Complex.re h; norm_num at this
      rw [hnw, Complex.ofReal_mul]
      conv_lhs => arg 1; rw [hw_eq t, hq_polar]
      field_simp [hqn, hcn]
    intro θ₁ θ₂
    have hnum_ne : (⟨1 / 2, -(1 / 2)⟩ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    have hcn_ne : (‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnum_ne)
    rw [div_pow, hdir_eq θ₂, hdir_eq θ₁, hunit_w θ₂, hunit_w θ₁]
    have hexp_ne1 := Complex.exp_ne_zero ((θ₁ : ℂ) * Complex.I)
    have hexp_ne2 := Complex.exp_ne_zero (((q θ₁).arg : ℂ) * Complex.I)
    have hsimp :
        ((ε : ℂ) * (((⟨1 / 2, -(1 / 2)⟩ : ℂ) / (‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ : ℂ)) *
          Complex.exp ((θ₂ : ℂ) * Complex.I) * Complex.exp (((q θ₂).arg : ℂ) * Complex.I))) /
        ((ε : ℂ) * (((⟨1 / 2, -(1 / 2)⟩ : ℂ) / (‖(⟨1 / 2, -(1 / 2)⟩ : ℂ)‖ : ℂ)) *
          Complex.exp ((θ₁ : ℂ) * Complex.I) * Complex.exp (((q θ₁).arg : ℂ) * Complex.I))) =
        (Complex.exp ((θ₂ : ℂ) * Complex.I) / Complex.exp ((θ₁ : ℂ) * Complex.I)) *
        (Complex.exp (((q θ₂).arg : ℂ) * Complex.I) / Complex.exp (((q θ₁).arg : ℂ) * Complex.I)) := by
      field_simp [hε_ne, hnum_ne, hcn_ne, hexp_ne1, hexp_ne2]
    rw [hsimp, ← Complex.exp_sub, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- Uniform continuity of `z` on `[0, 2π]` yields `N ≥ 12` with `‖z(t_{k+1}) - z(t_k)‖ < 1/2`
  have huc : UniformContinuousOn z (Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hz_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 2) (by norm_num)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.pi / δ)
  let N : ℕ := max N0 12
  have hN_ge12 : 12 ≤ N := le_max_right N0 12
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have hN_gt : 2 * Real.pi / δ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 12)
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_pos] at hN_gt
    linarith
  let t : ℕ → ℝ := fun k => (k : ℝ) * (2 * Real.pi / (N : ℝ))
  let α : ℕ → ℝ := fun k => (z (t (k + 1)) / z (t k)).arg
  have hstep_eq : ∀ k < N, 2 * α k = 2 * Real.pi / (N : ℝ) + ((q (t (k + 1))).arg - (q (t k)).arg) := by
    intro k hk
    have htk_mem : t k ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      dsimp [t]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
      calc (k : ℝ) * (2 * Real.pi / (N : ℝ)) ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    have htk1_mem : t (k + 1) ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      dsimp [t]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      calc ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)) ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hk1_le (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    have hdist_t : dist (t (k + 1)) (t k) < δ := by
      rw [Real.dist_eq]
      have hdiff : t (k + 1) - t k = 2 * Real.pi / (N : ℝ) := by
        dsimp [t]; push_cast; ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact hstep_lt
    have hdist_z : ‖z (t (k + 1)) - z (t k)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hδ (t (k + 1)) htk1_mem (t k) htk_mem hdist_t
    set u := z (t (k + 1)) / z (t k)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, hz_norm]
    have hu_sub : ‖u - 1‖ < 1 / 2 := by
      have hz_ne : z (t k) ≠ 0 := by intro h; have := hz_norm (t k); simp [h] at this
      have heq : u - 1 = (z (t (k + 1)) - z (t k)) / z (t k) := by
        dsimp [u]; field_simp [hz_ne]
      rw [heq, norm_div, hz_norm, div_one]
      exact hdist_z
    have hu_re : 1 / 2 < u.re := by
      have h1 : |u.re - 1| ≤ ‖u - 1‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (u - 1)
      linarith [(abs_le.mp h1).1]
    have hu_im : |u.im| < 1 / 2 := by
      have h1 : |u.im| ≤ ‖u - 1‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (u - 1)
      linarith
    have hα_bd : |α k| < Real.pi / 4 :=
      abs_arg_lt_pi_div_four (by linarith) (by linarith)
    have hq_bd : ∀ θ : ℝ, |(q θ).arg| < Real.pi / 4 := fun θ =>
      abs_arg_lt_pi_div_four (by linarith [hq_re θ]) (by linarith [hq_re θ, hq_im θ])
    have hexp_u : Complex.exp ((α k : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hexp_2 : Complex.exp (((2 * α k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi / (N : ℝ) + ((q (t (k + 1))).arg - (q (t k)).arg) : ℝ) : ℂ) * Complex.I) := by
      have h1 : Complex.exp (((2 * α k : ℝ) : ℂ) * Complex.I) = u ^ 2 := by
        rw [← hexp_u, sq, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1]
      have hdiff : t (k + 1) - t k = 2 * Real.pi / (N : ℝ) := by
        dsimp [t]; push_cast; ring
      simpa [u, hdiff] using hz_sq_ratio (t k) (t (k + 1))
    refine eq_of_exp_I_eq_of_abs_sub_lt_two_pi hexp_2 ?_
    have hstep_pos : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
    have hN12 : 2 * Real.pi / (N : ℝ) ≤ Real.pi / 6 := by
      have h12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge12
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 6)]
      nlinarith [Real.pi_pos]
    have h1 := abs_lt.mp hα_bd
    have h2 := abs_lt.mp (hq_bd (t (k + 1)))
    have h3 := abs_lt.mp (hq_bd (t k))
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  -- Summing `hstep_eq` over `k = 0 .. N - 1` yields `∑ α k = π`
  have hsum_α : ∑ k ∈ Finset.range N, α k = Real.pi := by
    have h2sum : 2 * ∑ k ∈ Finset.range N, α k =
        ∑ k ∈ Finset.range N, (2 * Real.pi / (N : ℝ) + ((q (t (k + 1))).arg - (q (t k)).arg)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => hstep_eq k (Finset.mem_range.mp hk)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_pos.ne', Finset.sum_range_sub (fun k => (q (t k)).arg)] at h2sum
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t N = 2 * Real.pi := by
      dsimp [t]; exact mul_div_cancel₀ _ hN_pos.ne'
    have hq_per : q (2 * Real.pi) = q 0 := by
      simp [q, Complex.exp_two_pi_mul_I]
    rw [htN, ht0, hq_per, sub_self, add_zero] at h2sum
    linarith
  -- Yet `exp(i ∑ α k) = ∏ (z(t_{k+1}) / z(t_k)) = z(2π) / z(0) = 1`, contradicting `exp(i π) = -1`!
  have hprod : Complex.exp (((∑ k ∈ Finset.range N, α k : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 : Complex.exp (((∑ k ∈ Finset.range N, α k : ℝ) : ℂ) * Complex.I) =
        ∏ k ∈ Finset.range N, Complex.exp ((α k : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [h1]
    have hterm : ∀ k ∈ Finset.range N, Complex.exp ((α k : ℂ) * Complex.I) = z (t (k + 1)) / z (t k) := by
      intro k _
      have hu_norm : ‖z (t (k + 1)) / z (t k)‖ = 1 := by simp [hz_norm]
      have h := Complex.norm_mul_exp_arg_mul_I (z (t (k + 1)) / z (t k))
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hz0_ne : z 0 ≠ 0 := by intro h; have := hz_norm 0; simp [h] at this
    have ht0 : t 0 = 0 := by simp [t]
    have htele : ∀ n : ℕ, ∏ k ∈ Finset.range n, (z (t (k + 1)) / z (t k)) = z (t n) / z (t 0) := by
      intro n
      induction n with
      | zero => rw [Finset.prod_range_zero, ht0, div_self hz0_ne]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        have hzm : z (t m) ≠ 0 := by intro h; have := hz_norm (t m); simp [h] at this
        have hzt0 : z (t 0) ≠ 0 := by rwa [ht0]
        field_simp [hzm, hzt0]
    rw [Finset.prod_congr rfl hterm, htele N]
    have htN : t N = 2 * Real.pi := by dsimp [t]; exact mul_div_cancel₀ _ hN_pos.ne'
    rw [htN, ht0, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hz_per 0, div_self hz0_ne]
  rw [hsum_α, Complex.exp_pi_mul_I] at hprod
  norm_num at hprod

theorem main_disproof : ¬ (type_of% @OMA.S_mo_383826.main) := by
  intro h
  exact h.elim not_question1 not_question2

end OMA.P_mo_383826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383826.main) :=
  OMA.P_mo_383826.main_disproof
