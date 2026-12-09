import OMAStatements.S_mo_261275

/-!
# Proof for MathOverflow 261275

Proves `OMA.S_mo_261275.main`: the centered partial sums `bridge n (fun i => μ + σ * x i)` depend
linearly on `x` via `A := bridgeMatrix n σ` (cancelling `μ`), map the product standard normal
measure to `multivariateGaussian 0 (A * Aᵀ)`, and by sign symmetry of standard normal coordinates
equate the lower-orthant probability for `-a` to the upper-orthant probability for `a`.
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

private lemma bridge_eq_mulVec (n : ℕ) (μ σ : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k =
      (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x) k := by
  dsimp [OMA.S_mo_261275.bridge, OMA.S_mo_261275.bridgeMatrix, mulVec, dotProduct]
  have hcard1 : (∑ i : Fin (n + 1), if i ≤ k then (1 : ℝ) else 0) = (k.val : ℝ) + 1 := by
    have hfilt : (Finset.univ.filter (· ≤ k)) = Finset.Iic k := by
      ext i
      simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic]
    push_cast
    rfl
  have hcard2 : (∑ _ : Fin (n + 1), (1 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
    simp
  have hsum_ite : (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) =
      ((k.val : ℝ) + 1) * μ + ∑ i : Fin (n + 1), (if i ≤ k then (1 : ℝ) else 0) * (σ * x i) := by
    have hsplit : (∑ i : Fin (n + 1), if i ≤ k then μ + σ * x i else 0) =
        ∑ i : Fin (n + 1),
          ((if i ≤ k then (1 : ℝ) else 0) * μ + (if i ≤ k then (1 : ℝ) else 0) * (σ * x i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hcard1]
  have hsum_all : (∑ i : Fin (n + 1), (μ + σ * x i)) =
      ((n + 1 : ℕ) : ℝ) * μ + ∑ i : Fin (n + 1), σ * x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum_ite, hsum_all]
  have hcancel :
      ((k.val : ℝ) + 1) * μ - ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * μ) =
        0 := by
    field_simp [hn0]
    ring
  have hrhs :
      (∑ i : Fin (n + 1), σ * ((if i ≤ k then (1 : ℝ) else 0) -
          ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) * x i) =
        (∑ i : Fin (n + 1), (if i ≤ k then (1 : ℝ) else 0) * (σ * x i)) -
          ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), σ * x i := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrhs]
  linarith

private lemma map_bridgeMatrix_eq_multivariateGaussian (n : ℕ) (σ : ℝ) :
    (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)).map
        (fun x => WithLp.toLp 2 (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (OMA.S_mo_261275.bridgeMatrix n σ * (OMA.S_mo_261275.bridgeMatrix n σ)ᵀ) := by
  set A := OMA.S_mo_261275.bridgeMatrix n σ
  have hcomp :
      (fun x : Fin (n + 1) → ℝ => WithLp.toLp 2 (A *ᵥ x)) =
        (toEuclideanCLM (𝕜 := ℝ) A) ∘ (WithLp.toLp 2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  apply Measure.ext_of_charFun
  ext t
  have hS : (A * Aᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose A
  rw [charFun_multivariateGaussian hS t]
  rw [charFun_apply, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪toEuclideanCLM (𝕜 := ℝ) A x, t⟫ = ⟪x, toEuclideanCLM (𝕜 := ℝ) Aᵀ t⟫ := by
    intro x
    calc
      ⟪toEuclideanCLM (𝕜 := ℝ) A x, t⟫ = ⟪t, toEuclideanCLM (𝕜 := ℝ) A x⟫ :=
        real_inner_comm _ _
      _ = t.ofLp ⬝ᵥ A *ᵥ x.ofLp := inner_toEuclideanCLM A t x
      _ = (t.ofLp ᵥ* A) ⬝ᵥ x.ofLp := by rw [dotProduct_mulVec]
      _ = (Aᵀ *ᵥ t.ofLp) ⬝ᵥ x.ofLp := by rw [← vecMul_transpose, transpose_transpose]
      _ = x.ofLp ⬝ᵥ Aᵀ *ᵥ t.ofLp := dotProduct_comm _ _
      _ = ⟪x, toEuclideanCLM (𝕜 := ℝ) Aᵀ t⟫ := (inner_toEuclideanCLM Aᵀ x t).symm
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian]
  have hnorm : ‖toEuclideanCLM (𝕜 := ℝ) Aᵀ t‖ ^ 2 = t.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ t.ofLp := by
    calc
      ‖toEuclideanCLM (𝕜 := ℝ) Aᵀ t‖ ^ 2
          = ⟪toEuclideanCLM (𝕜 := ℝ) Aᵀ t, toEuclideanCLM (𝕜 := ℝ) Aᵀ t⟫ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = (Aᵀ *ᵥ t.ofLp) ⬝ᵥ (Aᵀ *ᵥ t.ofLp) := inner_toEuclideanCLM Aᵀ _ t
      _ = ((Aᵀ *ᵥ t.ofLp) ᵥ* Aᵀ) ⬝ᵥ t.ofLp := by rw [dotProduct_mulVec]
      _ = ((A * Aᵀ) *ᵥ t.ofLp) ⬝ᵥ t.ofLp := by
        rw [vecMul_transpose A (Aᵀ *ᵥ t.ofLp), ← mulVec_mulVec]
      _ = t.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ t.ofLp := dotProduct_comm _ _
  rw [← Complex.ofReal_pow, hnorm]
  simp [inner_zero_right, neg_div]

/-- Exact multivariate Gaussian representation for centered normal partial-sum extremes. -/
theorem OMA.solution : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a
  dsimp only
  set P := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
  set A := OMA.S_mo_261275.bridgeMatrix n σ
  set G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + 1))) (A * Aᵀ)
  let φ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun x => WithLp.toLp 2 (A *ᵥ x)
  have hφ_meas : Measurable φ := by fun_prop
  have hmap : P.map φ = G := map_bridgeMatrix_eq_multivariateGaussian n σ
  have hmeas_le : ∀ b : ℝ, MeasurableSet {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ b} := by
    intro b
    have hs : {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ b} =
        ⋂ k : Fin (n + 1), {z : EuclideanSpace ℝ (Fin (n + 1)) | z k ≤ b} := by
      ext z; simp
    rw [hs]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  have hfirst : ∀ b : ℝ, P {x | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ b} =
      G {z | ∀ k, z k ≤ b} := by
    intro b
    have hpre : {x | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ b} =
        φ ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, z k ≤ b} := by
      ext x
      simp [φ, A, bridge_eq_mulVec]
    rw [hpre, ← Measure.map_apply hφ_meas (hmeas_le b), hmap]
  refine ⟨hfirst a, ?_⟩
  have hneg_pres : P.map Neg.neg = P := by
    have hfn : (Neg.neg : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) = (fun x i => -x i) := rfl
    rw [hfn, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
    simp [gaussianReal_map_neg, P]
  have hmeas_ge : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ k, a ≤ (A *ᵥ x) k} := by
    have hs : {x : Fin (n + 1) → ℝ | ∀ k, a ≤ (A *ᵥ x) k} =
        ⋂ k : Fin (n + 1), {x : Fin (n + 1) → ℝ | a ≤ (A *ᵥ x) k} := by
      ext x; simp
    rw [hs]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have heq1 : {x | ∀ k, a ≤ OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k} =
      {x : Fin (n + 1) → ℝ | ∀ k, a ≤ (A *ᵥ x) k} := by
    ext x
    simp [A, bridge_eq_mulVec]
  have heq2 : Neg.neg ⁻¹' {x : Fin (n + 1) → ℝ | ∀ k, a ≤ (A *ᵥ x) k} =
      {x | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ -a} := by
    ext x
    simp [A, bridge_eq_mulVec, mulVec_neg, le_neg]
  rw [heq1, ← hneg_pres, Measure.map_apply measurable_neg hmeas_ge, heq2]
  exact hfirst (-a)
