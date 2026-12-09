import OMAStatements.S_mo_307223
import Mathlib

/-!
# Proof of MO 307223: Invertible measures are strictly dense in M(𝕋)

Credit: @Andyi955

Given `μ ∈ M(𝕋)`, a finite set `F ⊆ L¹(𝕋)`, and `ε > 0`:
1. Convolve `μ` with the Fejér kernel `K_N` (which is nonnegative, integrates to `1`, and has
   finite Fourier support `[-N, N]`), choosing `N` large enough that
   `‖μ * (K_N - δ₀) * f‖_{TV} < ε / 2` for all `f ∈ F` (using density of trigonometric polynomials
   in `L¹(𝕋)` via `span_fourierLp_closure_eq_top`).
2. Since `p = μ * K_N` is a finite trigonometric polynomial with Fourier coefficients `a_k`
   supported on `[-N, N]`, pick a small nonzero `λ ∈ ℂ` avoiding `{-a_k : |k| ≤ N}` such that
   `‖λ‖ * ‖f‖_{L¹} < ε / 2` for all `f ∈ F`.
3. Then `ν = λ δ₀ + p` has the explicit finite trigonometric polynomial inverse
   `ρ = λ⁻¹ δ₀ + ∑_{|k| ≤ N} ((λ + a_k)⁻¹ - λ⁻¹) e_k`, and `‖(ν - μ) * f‖_{TV} < ε` for all `f ∈ F`.
-/

namespace MO307223Proof

open MeasureTheory
open scoped ENNReal NNReal BigOperators

private abbrev 𝕋 := AddCircle (1 : ℝ)

private noncomputable abbrev mulB : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private lemma mulB_apply (a b : ℂ) : mulB a b = a * b := rfl

private lemma mulB_flip : mulB.flip = mulB := by
  ext a b
  exact mul_comm b a

private lemma opNorm_mulB_le : ‖mulB‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  simp

private lemma opENorm_mulB_le : ‖mulB‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  calc
    ENNReal.ofReal ‖mulB‖ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal opNorm_mulB_le
    _ = 1 := ENNReal.ofReal_one

private lemma isFiniteMeasure_variation (μ : ComplexMeasure 𝕋) :
    IsFiniteMeasure μ.variation := by
  have hle : μ.variation ≤ (ComplexMeasure.re μ).totalVariation +
      (ComplexMeasure.im μ).totalVariation := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s _
    have hnorm : ‖μ s‖ ≤ |(μ s).re| + |(μ s).im| := Complex.norm_le_abs_re_add_abs_im (μ s)
    have hre : ComplexMeasure.re μ s = (μ s).re := by
      change Complex.reCLM (μ s) = (μ s).re
      rfl
    have him : ComplexMeasure.im μ s = (μ s).im := by
      change Complex.imCLM (μ s) = (μ s).im
      rfl
    have hen : ‖μ s‖ₑ ≤ ‖ComplexMeasure.re μ s‖ₑ + ‖ComplexMeasure.im μ s‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hre, him]
      exact hnorm
    calc
      ‖μ s‖ₑ ≤ ‖ComplexMeasure.re μ s‖ₑ + ‖ComplexMeasure.im μ s‖ₑ := hen
      _ ≤ (ComplexMeasure.re μ).totalVariation s + (ComplexMeasure.im μ).totalVariation s :=
        add_le_add (SignedMeasure.enorm_le_totalVariation _ _)
          (SignedMeasure.enorm_le_totalVariation _ _)
      _ = ((ComplexMeasure.re μ).totalVariation + (ComplexMeasure.im μ).totalVariation) s := rfl
  exact isFiniteMeasure_of_le _ hle

private lemma hasProd_mulB (μ ν : ComplexMeasure 𝕋) :
    VectorMeasure.HasProd μ ν mulB := by
  have := isFiniteMeasure_variation μ
  infer_instance

private lemma haar_eq : OMA.S_mo_307223.haar = @AddCircle.haarAddCircle 1 ⟨one_pos⟩ := rfl

private lemma isProbabilityMeasure_haar : IsProbabilityMeasure OMA.S_mo_307223.haar := by
  rw [haar_eq]
  infer_instance

private lemma isAddHaarMeasure_haar : Measure.IsAddHaarMeasure OMA.S_mo_307223.haar := by
  rw [haar_eq]
  infer_instance

/-! ### VectorMeasure.map and VectorMeasure.prod algebraic identities -/

private lemma map_add_vm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ₁ ρ₂ : ComplexMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    (ρ₁ + ρ₂).map φ = ρ₁.map φ + ρ₂.map φ := by
  ext s hs
  simp [VectorMeasure.map_apply _ hφ hs]

private lemma map_sub_vm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ₁ ρ₂ : ComplexMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    (ρ₁ - ρ₂).map φ = ρ₁.map φ - ρ₂.map φ := by
  ext s hs
  simp [VectorMeasure.map_apply _ hφ hs]

private lemma map_smul_vm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℂ) (ρ : ComplexMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    (c • ρ).map φ = c • (ρ.map φ) := by
  ext s hs
  simp [VectorMeasure.map_apply _ hφ hs]

private lemma map_zero_vm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : X → Y) :
    (0 : ComplexMeasure X).map φ = 0 := by
  ext s _
  simp

private lemma map_map_vm {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (ρ : ComplexMeasure X) {φ : X → Y} {ψ : Y → Z}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (ρ.map φ).map ψ = ρ.map (ψ ∘ φ) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hψ hs, VectorMeasure.map_apply _ hφ (hψ hs),
    VectorMeasure.map_apply _ (hψ.comp hφ) hs]
  rfl

private lemma vm_smul_zero (c : ℂ) : c • (0 : ComplexMeasure 𝕋) = 0 := by
  ext s _
  simp

private lemma vm_zero_smul (μ : ComplexMeasure 𝕋) : (0 : ℂ) • μ = 0 := by
  ext s _
  simp

private lemma vm_one_smul (μ : ComplexMeasure 𝕋) : (1 : ℂ) • μ = μ := by
  ext s _
  simp

private lemma vm_add_smul (a b : ℂ) (μ : ComplexMeasure 𝕋) :
    (a + b) • μ = a • μ + b • μ := by
  ext s _
  simp [add_mul]

private lemma vm_sub_smul (a b : ℂ) (μ : ComplexMeasure 𝕋) :
    (a - b) • μ = a • μ - b • μ := by
  ext s _
  simp [sub_mul]

private lemma prod_add_left (μ₁ μ₂ ν : ComplexMeasure 𝕋) :
    (μ₁ + μ₂).prod ν mulB = μ₁.prod ν mulB + μ₂.prod ν mulB := by
  have := hasProd_mulB μ₁ ν
  have := hasProd_mulB μ₂ ν
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp

private lemma prod_add_right (μ ν₁ ν₂ : ComplexMeasure 𝕋) :
    μ.prod (ν₁ + ν₂) mulB = μ.prod ν₁ mulB + μ.prod ν₂ mulB := by
  have := hasProd_mulB μ ν₁
  have := hasProd_mulB μ ν₂
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp [mul_add]

private lemma prod_sub_left (μ₁ μ₂ ν : ComplexMeasure 𝕋) :
    (μ₁ - μ₂).prod ν mulB = μ₁.prod ν mulB - μ₂.prod ν mulB := by
  have := hasProd_mulB μ₁ ν
  have := hasProd_mulB μ₂ ν
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp

private lemma prod_sub_right (μ ν₁ ν₂ : ComplexMeasure 𝕋) :
    μ.prod (ν₁ - ν₂) mulB = μ.prod ν₁ mulB - μ.prod ν₂ mulB := by
  have := hasProd_mulB μ ν₁
  have := hasProd_mulB μ ν₂
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp [mul_sub]

private lemma prod_smul_left (c : ℂ) (μ ν : ComplexMeasure 𝕋) :
    (c • μ).prod ν mulB = c • (μ.prod ν mulB) := by
  have := hasProd_mulB μ ν
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp [mul_assoc]

private lemma prod_smul_right (c : ℂ) (μ ν : ComplexMeasure 𝕋) :
    μ.prod (c • ν) mulB = c • (μ.prod ν mulB) := by
  have := hasProd_mulB μ ν
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp
  ring

private lemma prod_zero_left (ν : ComplexMeasure 𝕋) :
    (0 : ComplexMeasure 𝕋).prod ν mulB = 0 := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp

private lemma prod_zero_right (μ : ComplexMeasure 𝕋) :
    μ.prod (0 : ComplexMeasure 𝕋) mulB = 0 := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => ?_
  simp

private lemma prod_swap_eq (μ ν : ComplexMeasure 𝕋) :
    (μ.prod ν mulB).map Prod.swap = ν.prod μ mulB := by
  have := hasProd_mulB μ ν
  symm
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht => ?_
  rw [VectorMeasure.map_apply _ measurable_swap (hs.prod ht)]
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [hpre, VectorMeasure.prod_apply]
  simp [mul_comm]

private lemma measurable_add_circle : Measurable (fun p : 𝕋 × 𝕋 => p.1 + p.2) :=
  continuous_add.measurable

/-! ### Convolution algebra laws -/

private lemma measureConv_add_left (μ₁ μ₂ ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv (μ₁ + μ₂) ν =
      OMA.S_mo_307223.measureConv μ₁ ν + OMA.S_mo_307223.measureConv μ₂ ν := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_add_left, map_add_vm _ _ measurable_add_circle]

private lemma measureConv_add_right (μ ν₁ ν₂ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ (ν₁ + ν₂) =
      OMA.S_mo_307223.measureConv μ ν₁ + OMA.S_mo_307223.measureConv μ ν₂ := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_add_right, map_add_vm _ _ measurable_add_circle]

private lemma measureConv_sub_left (μ₁ μ₂ ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv (μ₁ - μ₂) ν =
      OMA.S_mo_307223.measureConv μ₁ ν - OMA.S_mo_307223.measureConv μ₂ ν := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_sub_left, map_sub_vm _ _ measurable_add_circle]

private lemma measureConv_sub_right (μ ν₁ ν₂ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ (ν₁ - ν₂) =
      OMA.S_mo_307223.measureConv μ ν₁ - OMA.S_mo_307223.measureConv μ ν₂ := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_sub_right, map_sub_vm _ _ measurable_add_circle]

private lemma measureConv_smul_left (c : ℂ) (μ ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv (c • μ) ν = c • OMA.S_mo_307223.measureConv μ ν := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_smul_left, map_smul_vm _ _ measurable_add_circle]

private lemma measureConv_smul_right (c : ℂ) (μ ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ (c • ν) = c • OMA.S_mo_307223.measureConv μ ν := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_smul_right, map_smul_vm _ _ measurable_add_circle]

private lemma measureConv_zero_left (ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv 0 ν = 0 := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_zero_left, map_zero_vm]

private lemma measureConv_zero_right (μ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ 0 = 0 := by
  unfold OMA.S_mo_307223.measureConv
  rw [prod_zero_right, map_zero_vm]

private lemma measureConv_finsetSum_left {ι : Type*} (s : Finset ι)
    (μ : ι → ComplexMeasure 𝕋) (ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv (∑ i ∈ s, μ i) ν =
      ∑ i ∈ s, OMA.S_mo_307223.measureConv (μ i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measureConv_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, measureConv_add_left, ih]

private lemma measureConv_finsetSum_right {ι : Type*} (s : Finset ι)
    (μ : ComplexMeasure 𝕋) (ν : ι → ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ (∑ i ∈ s, ν i) =
      ∑ i ∈ s, OMA.S_mo_307223.measureConv μ (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measureConv_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, measureConv_add_right, ih]

private lemma measureConv_comm (μ ν : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ ν = OMA.S_mo_307223.measureConv ν μ := by
  unfold OMA.S_mo_307223.measureConv
  rw [← prod_swap_eq μ ν, map_map_vm _ measurable_swap measurable_add_circle]
  have hfun : (fun p : 𝕋 × 𝕋 => p.1 + p.2) ∘ Prod.swap = (fun p : 𝕋 × 𝕋 => p.1 + p.2) := by
    ext p
    exact add_comm p.2 p.1
  rw [hfun]

private lemma measureConv_diracZero_left (μ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv OMA.S_mo_307223.diracZero μ = μ := by
  have := isFiniteMeasure_variation OMA.S_mo_307223.diracZero
  ext s hs
  unfold OMA.S_mo_307223.measureConv OMA.S_mo_307223.diracZero
  rw [VectorMeasure.map_apply _ measurable_add_circle hs]
  rw [VectorMeasure.prod_apply_eq_integral (measurable_add_circle hs)]
  rw [VectorMeasure.integral_dirac]
  have hpre : Prod.mk (0 : 𝕋) ⁻¹' ((fun p : 𝕋 × 𝕋 => p.1 + p.2) ⁻¹' s) = s := by
    ext y
    simp
  rw [hpre]
  simp

private lemma measureConv_diracZero_right (μ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv μ OMA.S_mo_307223.diracZero = μ := by
  rw [measureConv_comm, measureConv_diracZero_left]

private lemma prod_map_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ComplexMeasure X) (ν : ComplexMeasure Z)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {φ : X → Y} (hφ : Measurable φ) :
    (μ.map φ).prod ν mulB = (μ.prod ν mulB).map (Prod.map φ id) := by
  have _ : IsFiniteMeasure (μ.map φ).variation :=
    isFiniteMeasure_of_le (μ.variation.map φ) (VectorMeasure.variation_map_le (μ := μ) (φ := φ))
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht => ?_
  rw [VectorMeasure.map_apply _ (hφ.prodMap measurable_id) (hs.prod ht)]
  have hpre : Prod.map φ id ⁻¹' (s ×ˢ t) = (φ ⁻¹' s) ×ˢ t := by
    ext ⟨x, z⟩
    simp
  rw [hpre, VectorMeasure.prod_apply, VectorMeasure.map_apply _ hφ hs]

private lemma prod_map_right {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ComplexMeasure X) (ν : ComplexMeasure Y)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {φ : Y → Z} (hφ : Measurable φ) :
    μ.prod (ν.map φ) mulB = (μ.prod ν mulB).map (Prod.map id φ) := by
  have _ : IsFiniteMeasure (ν.map φ).variation :=
    isFiniteMeasure_of_le (ν.variation.map φ) (VectorMeasure.variation_map_le (μ := ν) (φ := φ))
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht => ?_
  rw [VectorMeasure.map_apply _ (measurable_id.prodMap hφ) (hs.prod ht)]
  have hpre : Prod.map id φ ⁻¹' (s ×ˢ t) = s ×ˢ (φ ⁻¹' t) := by
    ext ⟨x, y⟩
    simp
  rw [hpre, VectorMeasure.prod_apply, VectorMeasure.map_apply _ hφ ht]

private lemma prod_assoc_eq (μ ν ρ : ComplexMeasure 𝕋) :
    ((μ.prod ν mulB).prod ρ mulB).map MeasurableEquiv.prodAssoc =
      μ.prod (ν.prod ρ mulB) mulB := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation ν
  have := isFiniteMeasure_variation ρ
  symm
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s U hs hU => ?_
  have hme : Measurable (MeasurableEquiv.prodAssoc : (𝕋 × 𝕋) × 𝕋 → 𝕋 × (𝕋 × 𝕋)) :=
    MeasurableEquiv.prodAssoc.measurable
  let M₁ : ComplexMeasure (𝕋 × 𝕋) :=
    ((((μ.prod ν mulB).prod ρ mulB).map MeasurableEquiv.prodAssoc).restrict (s ×ˢ Set.univ)).map
      Prod.snd
  let M₂ : ComplexMeasure (𝕋 × 𝕋) := (μ s) • (ν.prod ρ mulB)
  have hM : M₁ = M₂ := by
    apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
    · change ((((μ.prod ν mulB).prod ρ mulB).map MeasurableEquiv.prodAssoc).restrict
          (s ×ˢ Set.univ)).map Prod.snd Set.univ = (μ s) • (ν.prod ρ mulB) Set.univ
      rw [VectorMeasure.map_apply _ measurable_snd MeasurableSet.univ,
        Set.preimage_univ,
        VectorMeasure.restrict_apply _ (hs.prod MeasurableSet.univ) MeasurableSet.univ,
        Set.univ_inter,
        VectorMeasure.map_apply _ hme (hs.prod MeasurableSet.univ)]
      have hpre : MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ (Set.univ : Set (𝕋 × 𝕋))) =
          (s ×ˢ Set.univ) ×ˢ Set.univ := by
        ext ⟨⟨x, y⟩, z⟩
        simp [MeasurableEquiv.prodAssoc, Equiv.prodAssoc]
      rw [hpre, VectorMeasure.prod_apply, VectorMeasure.prod_apply,
        ← Set.univ_prod_univ, VectorMeasure.prod_apply]
      simp [mul_assoc]
    · rintro - ⟨t, ht, u, hu, rfl⟩
      change MeasurableSet t at ht
      change MeasurableSet u at hu
      change ((((μ.prod ν mulB).prod ρ mulB).map MeasurableEquiv.prodAssoc).restrict
          (s ×ˢ Set.univ)).map Prod.snd (t ×ˢ u) = (μ s) • (ν.prod ρ mulB) (t ×ˢ u)
      rw [VectorMeasure.map_apply _ measurable_snd (ht.prod hu),
        VectorMeasure.restrict_apply _ (hs.prod MeasurableSet.univ)
          (measurable_snd (ht.prod hu))]
      have hinter : Prod.snd ⁻¹' (t ×ˢ u) ∩ (s ×ˢ Set.univ) = s ×ˢ (t ×ˢ u) := by
        ext ⟨x, ⟨y, z⟩⟩
        simp [and_comm]
      rw [hinter, VectorMeasure.map_apply _ hme (hs.prod (ht.prod hu))]
      have hpre : MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ (t ×ˢ u)) = (s ×ˢ t) ×ˢ u := by
        ext ⟨⟨x, y⟩, z⟩
        simp [MeasurableEquiv.prodAssoc, Equiv.prodAssoc, and_assoc]
      rw [hpre, VectorMeasure.prod_apply, VectorMeasure.prod_apply, VectorMeasure.prod_apply]
      simp [mul_assoc]
  have hval := congrArg (fun M : ComplexMeasure (𝕋 × 𝕋) => M U) hM
  dsimp only [M₁, M₂] at hval
  rw [VectorMeasure.map_apply _ measurable_snd hU,
    VectorMeasure.restrict_apply _ (hs.prod MeasurableSet.univ) (measurable_snd hU)] at hval
  have hinter : Prod.snd ⁻¹' U ∩ (s ×ˢ Set.univ) = s ×ˢ U := by
    ext ⟨x, yz⟩
    simp [and_comm]
  rw [hinter] at hval
  simpa using hval

private lemma measureConv_assoc (μ ν ρ : ComplexMeasure 𝕋) :
    OMA.S_mo_307223.measureConv (OMA.S_mo_307223.measureConv μ ν) ρ =
      OMA.S_mo_307223.measureConv μ (OMA.S_mo_307223.measureConv ν ρ) := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation ν
  have := isFiniteMeasure_variation ρ
  unfold OMA.S_mo_307223.measureConv
  rw [prod_map_left (μ.prod ν mulB) ρ measurable_add_circle,
    prod_map_right μ (ν.prod ρ mulB) measurable_add_circle,
    ← prod_assoc_eq μ ν ρ,
    map_map_vm _ (measurable_add_circle.prodMap measurable_id) measurable_add_circle,
    map_map_vm _ MeasurableEquiv.prodAssoc.measurable (measurable_id.prodMap measurable_add_circle),
    map_map_vm _ ((measurable_id.prodMap measurable_add_circle).comp
      MeasurableEquiv.prodAssoc.measurable) measurable_add_circle]
  congr 1
  ext ⟨⟨x, y⟩, z⟩
  exact add_assoc x y z

/-! ### Total variation bounds -/

private lemma variation_measureConv_le (μ ν : ComplexMeasure 𝕋) :
    (OMA.S_mo_307223.measureConv μ ν).variation Set.univ ≤
      μ.variation Set.univ * ν.variation Set.univ := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation ν
  unfold OMA.S_mo_307223.measureConv
  calc
    ((μ.prod ν mulB).map (fun p : 𝕋 × 𝕋 => p.1 + p.2)).variation Set.univ
        ≤ ((μ.prod ν mulB).variation.map (fun p : 𝕋 × 𝕋 => p.1 + p.2)) Set.univ :=
      VectorMeasure.variation_map_le Set.univ
    _ = (μ.prod ν mulB).variation Set.univ := by
      rw [Measure.map_apply measurable_add_circle MeasurableSet.univ, Set.preimage_univ]
    _ ≤ (‖mulB‖ₑ • (μ.variation.prod ν.variation)) Set.univ :=
      VectorMeasure.variation_prod_le Set.univ
    _ = ‖mulB‖ₑ * (μ.variation.prod ν.variation Set.univ) := rfl
    _ ≤ 1 * (μ.variation.prod ν.variation Set.univ) := by
      gcongr
      exact opENorm_mulB_le
    _ = μ.variation Set.univ * ν.variation Set.univ := by
      rw [one_mul, ← Set.univ_prod_univ, Measure.prod_prod]

private lemma variation_diracZero_le :
    OMA.S_mo_307223.diracZero.variation Set.univ ≤ 1 := by
  unfold OMA.S_mo_307223.diracZero
  rw [VectorMeasure.variation_dirac]
  simp

private lemma variation_smul_le (c : ℂ) (μ : ComplexMeasure 𝕋) :
    (c • μ).variation Set.univ ≤ ‖c‖ₑ * μ.variation Set.univ := by
  have hle : (c • μ).variation ≤ ‖c‖ₑ • μ.variation := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro s _
    calc
      ‖(c • μ) s‖ₑ = ‖c‖ₑ * ‖μ s‖ₑ := enorm_smul c (μ s)
      _ ≤ ‖c‖ₑ * μ.variation s := by gcongr; exact VectorMeasure.enorm_measure_le_variation μ s
  exact hle Set.univ

private lemma variation_add_le_univ (μ ν : ComplexMeasure 𝕋) :
    (μ + ν).variation Set.univ ≤ μ.variation Set.univ + ν.variation Set.univ :=
  VectorMeasure.variation_add_le (μ := μ) (ν := ν) Set.univ

private lemma variation_sub_le_univ (μ ν : ComplexMeasure 𝕋) :
    (μ - ν).variation Set.univ ≤ μ.variation Set.univ + ν.variation Set.univ := by
  rw [sub_eq_add_neg]
  calc
    (μ + -ν).variation Set.univ ≤ μ.variation Set.univ + (-ν).variation Set.univ :=
      variation_add_le_univ μ (-ν)
    _ = μ.variation Set.univ + ν.variation Set.univ := by rw [VectorMeasure.variation_neg]

private lemma variation_finsetSum_le {ι : Type*} (s : Finset ι) (μ : ι → ComplexMeasure 𝕋) :
    (∑ i ∈ s, μ i).variation Set.univ ≤ ∑ i ∈ s, (μ i).variation Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : ComplexMeasure 𝕋).variation Set.univ = 0 := by
      rw [VectorMeasure.variation_zero, Measure.coe_zero, Pi.zero_apply]
    rw [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (variation_add_le_univ _ _).trans (add_le_add le_rfl ih)

private lemma variation_withDensityᵥ_univ {f : 𝕋 → ℂ} (hf : Integrable f OMA.S_mo_307223.haar) :
    (OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ =
      ∫⁻ x, ‖f x‖ₑ ∂OMA.S_mo_307223.haar := by
  rw [Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

/-! ### Fourier characters and convolution eigenfunctions -/

private noncomputable def fourierChar (k : ℤ) : 𝕋 → ℂ :=
  fun x => fourier (T := (1 : ℝ)) k x

private lemma continuous_fourierChar (k : ℤ) : Continuous (fourierChar k) :=
  (fourier (T := (1 : ℝ)) k).continuous

private lemma norm_fourierChar (k : ℤ) (x : 𝕋) : ‖fourierChar k x‖ = 1 := by
  rw [fourierChar, fourier_apply]
  exact Circle.norm_coe _

private lemma enorm_fourierChar (k : ℤ) (x : 𝕋) : ‖fourierChar k x‖ₑ = 1 := by
  rw [← ofReal_norm, norm_fourierChar, ENNReal.ofReal_one]

private lemma integrable_fourierChar (k : ℤ) :
    Integrable (fourierChar k) OMA.S_mo_307223.haar := by
  have := isProbabilityMeasure_haar
  exact (continuous_fourierChar k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma fourierChar_sub (k : ℤ) (x y : 𝕋) :
    fourierChar k (x - y) = fourierChar (-k) y * fourierChar k x := by
  unfold fourierChar
  simp only [fourier_apply]
  have h1 : k • (x - y) = (-k) • y + k • x := by
    rw [smul_sub, neg_smul, sub_eq_neg_add]
  rw [h1, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourierChar_add_index (m n : ℤ) (x : 𝕋) :
    fourierChar (m + n) x = fourierChar m x * fourierChar n x :=
  fourier_add

private lemma fourierChar_neg_index (k : ℤ) (x : 𝕋) :
    fourierChar (-k) x = starRingEnd ℂ (fourierChar k x) :=
  fourier_neg

private lemma integral_fourierChar (k : ℤ) :
    ∫ x, fourierChar k x ∂OMA.S_mo_307223.haar = if k = 0 then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have h := orthonormal_iff_ite.mp (@orthonormal_fourier 1 ⟨one_pos⟩) 0 k
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
    (fourier 0) (fourier k)] at h
  simp only [fourier_zero, map_one, mul_one, eq_comm (a := (0 : ℤ))] at h
  simpa [haar_eq, fourierChar] using h

private noncomputable def fourierMeasure (k : ℤ) : ComplexMeasure 𝕋 :=
  OMA.S_mo_307223.haar.withDensityᵥ (fourierChar k)

private lemma variation_fourierMeasure (k : ℤ) :
    (fourierMeasure k).variation = OMA.S_mo_307223.haar := by
  unfold fourierMeasure
  rw [Measure.variation_withDensityᵥ (integrable_fourierChar k)]
  simp_rw [enorm_fourierChar]
  exact withDensity_one

private lemma variation_fourierMeasure_univ (k : ℤ) :
    (fourierMeasure k).variation Set.univ = 1 := by
  have := isProbabilityMeasure_haar
  rw [variation_fourierMeasure, measure_univ]

private noncomputable def fourierCoeffMeasure (μ : ComplexMeasure 𝕋) (k : ℤ) : ℂ :=
  ∫ᵛ y, fourierChar (-k) y ∂[mulB; μ]

private lemma integral_mul_const_right (μ : ComplexMeasure 𝕋) (f : 𝕋 → ℂ) (c : ℂ) :
    ∫ᵛ x, f x * c ∂[mulB; μ] = (∫ᵛ x, f x ∂[mulB; μ]) * c := by
  rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun]
  have hsmul : ∀ (a : ℂ) (s : Set 𝕋) (x : ℂ),
      (μ.transpose mulB) s (a • x) = a • (μ.transpose mulB) s x := by
    intro a s x
    change mulB (a * x) (μ s) = a * mulB x (μ s)
    simp [mul_assoc]
  have h := setToFun_smul (dominatedFinMeasAdditive_cbmApplyMeasure μ mulB) hsmul c f
  have hfun : (fun x => f x * c) = c • f := by
    ext x
    simp [mul_comm]
  rw [hfun, h, smul_eq_mul, mul_comm]

private lemma measureConv_fourierMeasure (μ : ComplexMeasure 𝕋) (k : ℤ) :
    OMA.S_mo_307223.measureConv μ (fourierMeasure k) =
      fourierCoeffMeasure μ k • fourierMeasure k := by
  have := isFiniteMeasure_variation μ
  have := isAddHaarMeasure_haar
  have := isProbabilityMeasure_haar
  ext E hE
  unfold OMA.S_mo_307223.measureConv
  rw [VectorMeasure.map_apply _ measurable_add_circle hE,
    VectorMeasure.prod_apply_eq_integral (measurable_add_circle hE),
    mulB_flip]
  have hinner : ∀ y : 𝕋,
      fourierMeasure k (Prod.mk y ⁻¹' ((fun p : 𝕋 × 𝕋 => p.1 + p.2) ⁻¹' E)) =
        fourierChar (-k) y * fourierMeasure k E := by
    intro y
    have hpre : Prod.mk y ⁻¹' ((fun p : 𝕋 × 𝕋 => p.1 + p.2) ⁻¹' E) =
        (fun z => y + z) ⁻¹' E := rfl
    rw [hpre]
    have hE' : MeasurableSet ((fun z => y + z) ⁻¹' E) := measurable_const_add y hE
    unfold fourierMeasure
    rw [withDensityᵥ_apply (integrable_fourierChar k) hE',
      withDensityᵥ_apply (integrable_fourierChar k) hE]
    rw [← integral_indicator hE', ← integral_indicator hE]
    have hshift := integral_add_left_eq_self (μ := OMA.S_mo_307223.haar)
      (fun x => E.indicator (fun t => fourierChar k (t - y)) x) y
    have heq1 : (fun z => ((fun w => y + w) ⁻¹' E).indicator (fourierChar k) z) =
        (fun z => E.indicator (fun t => fourierChar k (t - y)) (y + z)) := by
      ext z
      by_cases hz : y + z ∈ E
      · simp [hz, add_sub_cancel_left]
      · simp [hz]
    rw [heq1, hshift]
    have heq2 : (fun x => E.indicator (fun t => fourierChar k (t - y)) x) =
        (fun x => fourierChar (-k) y * E.indicator (fourierChar k) x) := by
      ext x
      by_cases hx : x ∈ E
      · simp [hx, fourierChar_sub]
      · simp [hx]
    rw [heq2, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const_right]
  rfl

private lemma integral_fourierMeasure_eq (m : ℤ) (g : 𝕋 → ℂ)
    (hg : Integrable g OMA.S_mo_307223.haar) :
    ∫ᵛ y, g y ∂[mulB; fourierMeasure m] =
      ∫ y, g y * fourierChar m y ∂OMA.S_mo_307223.haar := by
  have := isProbabilityMeasure_haar
  have hvar : (fourierMeasure m).variation = OMA.S_mo_307223.haar := variation_fourierMeasure m
  obtain ⟨F, hF_tendsto, hF_mem⟩ :
      ∃ F : ℕ → SimpleFunc 𝕋 ℂ,
        Filter.Tendsto (fun n => eLpNorm (⇑(F n) - g) 1 OMA.S_mo_307223.haar)
          Filter.atTop (nhds 0) ∧
        ∀ n, Integrable (⇑(F n)) OMA.S_mo_307223.haar := by
    have hmem : MemLp g 1 OMA.S_mo_307223.haar := memLp_one_iff_integrable.mpr hg
    have hchoice : ∀ n : ℕ, ∃ s : SimpleFunc 𝕋 ℂ,
        eLpNorm (g - ⇑s) 1 OMA.S_mo_307223.haar < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ∧
        MemLp (⇑s) 1 OMA.S_mo_307223.haar := fun n =>
      hmem.exists_simpleFunc_eLpNorm_sub_lt (by simp)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    choose F hF1 hF2 using hchoice
    refine ⟨F, ?_, fun n => memLp_one_iff_integrable.mp (hF2 n)⟩
    have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h0' : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹)
        Filter.atTop (nhds 0) := by
      change Filter.Tendsto (ENNReal.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹)
        Filter.atTop (nhds 0)
      simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0'
      (fun _ => bot_le) (fun n => ?_)
    rw [← neg_sub g (⇑(F n)), eLpNorm_neg]
    exact (hF1 n).le
  have hstep : ∀ (s : SimpleFunc 𝕋 ℂ), Integrable (⇑s) OMA.S_mo_307223.haar →
      ∫ᵛ y, s y ∂[mulB; fourierMeasure m] =
        ∫ y, s y * fourierChar m y ∂OMA.S_mo_307223.haar := by
    intro s hs
    induction s using SimpleFunc.induction with
    | @const c t ht =>
      change ∫ᵛ y, t.indicator (fun _ => c) y ∂[mulB; fourierMeasure m] =
        ∫ y, t.indicator (fun _ => c) y * fourierChar m y ∂OMA.S_mo_307223.haar
      rw [VectorMeasure.integral_eq_setToFun,
        setToFun_indicator_const (dominatedFinMeasAdditive_cbmApplyMeasure _ _) ht
          (by rw [hvar]; exact measure_ne_top _ _)]
      change mulB c (fourierMeasure m t) = _
      rw [mulB_apply, fourierMeasure, withDensityᵥ_apply (integrable_fourierChar m) ht,
        ← integral_const_mul, ← integral_indicator ht]
      congr 1
      ext y
      by_cases hy : y ∈ t <;> simp [hy]
    | @add f₁ f₂ hdisj ih₁ ih₂ =>
      have hf₁ : Integrable (⇑f₁) OMA.S_mo_307223.haar := by
        have hsub : ∀ x, ‖f₁ x‖ ≤ ‖(f₁ + f₂) x‖ := by
          intro x
          by_cases hx : f₁ x = 0
          · simp [hx]
          · have hx2 : f₂ x = 0 := by
              by_contra hne
              exact Set.disjoint_left.mp hdisj hx hne
            simp [SimpleFunc.coe_add, hx2]
        exact hs.norm.mono' f₁.aestronglyMeasurable (Filter.Eventually.of_forall hsub)
      have hf₂ : Integrable (⇑f₂) OMA.S_mo_307223.haar := by
        have hsub : ∀ x, ‖f₂ x‖ ≤ ‖(f₁ + f₂) x‖ := by
          intro x
          by_cases hx : f₂ x = 0
          · simp [hx]
          · have hx1 : f₁ x = 0 := by
              by_contra hne
              exact Set.disjoint_right.mp hdisj hx hne
            simp [SimpleFunc.coe_add, hx1]
        exact hs.norm.mono' f₂.aestronglyMeasurable (Filter.Eventually.of_forall hsub)
      have hf₁' : (fourierMeasure m).Integrable (⇑f₁) := by
        simpa [VectorMeasure.Integrable, hvar] using hf₁
      have hf₂' : (fourierMeasure m).Integrable (⇑f₂) := by
        simpa [VectorMeasure.Integrable, hvar] using hf₂
      have hmul₁ : Integrable (fun y => f₁ y * fourierChar m y) OMA.S_mo_307223.haar := by
        refine hf₁.norm.mono' (f₁.aestronglyMeasurable.mul
          (continuous_fourierChar m).aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun y => by simp [norm_fourierChar]
      have hmul₂ : Integrable (fun y => f₂ y * fourierChar m y) OMA.S_mo_307223.haar := by
        refine hf₂.norm.mono' (f₂.aestronglyMeasurable.mul
          (continuous_fourierChar m).aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun y => by simp [norm_fourierChar]
      change ∫ᵛ y, f₁ y + f₂ y ∂[mulB; fourierMeasure m] =
        ∫ y, (f₁ y + f₂ y) * fourierChar m y ∂OMA.S_mo_307223.haar
      rw [VectorMeasure.integral_fun_add hf₁' hf₂', ih₁ hf₁, ih₂ hf₂]
      simp_rw [add_mul]
      rw [integral_add hmul₁ hmul₂]
  have hlimL : Filter.Tendsto (fun n => ∫ᵛ y, F n y ∂[mulB; fourierMeasure m])
      Filter.atTop (nhds (∫ᵛ y, g y ∂[mulB; fourierMeasure m])) := by
    refine VectorMeasure.tendsto_integral_of_L1' g (by rw [hvar]; exact hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n => by
        simpa [VectorMeasure.Integrable, hvar] using hF_mem n) ?_
    simpa [hvar] using hF_tendsto
  have hlimR : Filter.Tendsto
      (fun n => ∫ y, F n y * fourierChar m y ∂OMA.S_mo_307223.haar)
      Filter.atTop (nhds (∫ y, g y * fourierChar m y ∂OMA.S_mo_307223.haar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : ∀ᶠ n in Filter.atTop,
        eLpNorm (⇑(F n) - g) 1 OMA.S_mo_307223.haar < ENNReal.ofReal ε :=
      hF_tendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hmul_F : Integrable (fun y => F n y * fourierChar m y) OMA.S_mo_307223.haar := by
      refine (hF_mem n).norm.mono' ((F n).aestronglyMeasurable.mul
        (continuous_fourierChar m).aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun y => by simp [norm_fourierChar]
    have hmul_g : Integrable (fun y => g y * fourierChar m y) OMA.S_mo_307223.haar := by
      refine hg.norm.mono' (hg.aestronglyMeasurable.mul
        (continuous_fourierChar m).aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun y => by simp [norm_fourierChar]
    rw [← integral_sub hmul_F hmul_g]
    have hle : ‖∫ y, (F n y * fourierChar m y - g y * fourierChar m y) ∂OMA.S_mo_307223.haar‖ ≤
        (eLpNorm (⇑(F n) - g) 1 OMA.S_mo_307223.haar).toReal := by
      calc
        ‖∫ y, (F n y * fourierChar m y - g y * fourierChar m y) ∂OMA.S_mo_307223.haar‖
            ≤ ∫ y, ‖F n y * fourierChar m y - g y * fourierChar m y‖ ∂OMA.S_mo_307223.haar :=
          norm_integral_le_integral_norm _
        _ = ∫ y, ‖(⇑(F n) - g) y‖ ∂OMA.S_mo_307223.haar := by
          congr 1; ext y
          rw [← sub_mul, norm_mul, norm_fourierChar, mul_one, Pi.sub_apply]
        _ = (∫⁻ y, ‖(⇑(F n) - g) y‖ₑ ∂OMA.S_mo_307223.haar).toReal := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm ((hF_mem n).sub hg),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
        _ = (eLpNorm (⇑(F n) - g) 1 OMA.S_mo_307223.haar).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm]
    have hlt' : (eLpNorm (⇑(F n) - g) 1 OMA.S_mo_307223.haar).toReal < ε := by
      have h1 := hN n hn
      rw [← ENNReal.toReal_ofReal hε.le]
      exact (ENNReal.toReal_lt_toReal (ne_top_of_lt h1) ENNReal.ofReal_ne_top).mpr h1
    exact hle.trans_lt hlt'
  have heq : (fun n => ∫ᵛ y, F n y ∂[mulB; fourierMeasure m]) =
      (fun n => ∫ y, F n y * fourierChar m y ∂OMA.S_mo_307223.haar) := by
    ext n
    exact hstep (F n) (hF_mem n)
  rw [heq] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

private lemma fourierCoeffMeasure_fourierMeasure (m k : ℤ) :
    fourierCoeffMeasure (fourierMeasure m) k = if m = k then 1 else 0 := by
  unfold fourierCoeffMeasure
  rw [integral_fourierMeasure_eq m (fourierChar (-k)) (integrable_fourierChar (-k))]
  have hfun : (fun y => fourierChar (-k) y * fourierChar m y) = fourierChar (-k + m) := by
    ext y
    exact (fourierChar_add_index (-k) m y).symm
  rw [hfun, integral_fourierChar (-k + m)]
  have hiff : (-k + m = 0) ↔ (m = k) := by omega
  simp [hiff]

private lemma measureConv_fourierMeasure_fourierMeasure (m k : ℤ) :
    OMA.S_mo_307223.measureConv (fourierMeasure m) (fourierMeasure k) =
      if m = k then fourierMeasure k else 0 := by
  rw [measureConv_fourierMeasure, fourierCoeffMeasure_fourierMeasure]
  split_ifs
  · exact vm_one_smul _
  · exact vm_zero_smul _

/-! ### Fejer kernel -/

private noncomputable def fejerCoeff (N : ℕ) (k : ℤ) : ℂ :=
  if |k| ≤ (N : ℤ) then (((N : ℤ) + 1 - |k|) : ℂ) / ((N : ℂ) + 1) else 0

private noncomputable def fejerKernel (N : ℕ) (x : 𝕋) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fejerCoeff N k * fourierChar k x

private lemma fejerCoeff_zero (N : ℕ) : fejerCoeff N 0 = 1 := by
  unfold fejerCoeff
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hle : |(0 : ℤ)| ≤ (N : ℤ) := by simp
  rw [if_pos hle]
  simp only [abs_zero, sub_zero, Int.cast_natCast, Int.cast_zero]
  exact div_self hN

private lemma card_sub_eq_in_range (N : ℕ) (k : ℤ) (hk : |k| ≤ (N : ℤ)) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
      ((N : ℤ) + 1 - |k|).toNat := by
  by_cases hk0 : 0 ≤ k
  · rw [abs_of_nonneg hk0] at hk ⊢
    have hkn : k.toNat ≤ N := by omega
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
        (Finset.range (N + 1 - k.toNat)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨j, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨j₁, l₁⟩ hp₁ ⟨j₂, l₂⟩ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        simp only at hEq
        ext <;> omega
      · intro l hl
        simp only [Finset.mem_range] at hl
        refine ⟨(l + k.toNat, l), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    rw [hcard, Finset.card_range]
    omega
  · have hkn_neg : k < 0 := not_le.mp hk0
    rw [abs_of_neg hkn_neg] at hk ⊢
    have hkn : (-k).toNat ≤ N := by omega
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
        (Finset.range (N + 1 - (-k).toNat)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨j, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨j₁, l₁⟩ hp₁ ⟨j₂, l₂⟩ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        simp only at hEq
        ext <;> omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j, j + (-k).toNat), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    rw [hcard, Finset.card_range]
    omega

private lemma fejerKernel_eq_norm_sq (N : ℕ) (x : 𝕋) :
    fejerKernel N x =
      (((N : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), fourierChar (j : ℤ) x‖ ^ 2 : ℝ) := by
  have hnorm : ((‖∑ j ∈ Finset.range (N + 1), fourierChar (j : ℤ) x‖ : ℂ) ^ 2) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        fourierChar ((p.1 : ℤ) - (p.2 : ℤ)) x := by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨j, l⟩ _ => ?_
    rw [← fourierChar_neg_index, ← fourierChar_add_index, sub_eq_add_neg]
  have hfiber :
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          fourierChar ((p.1 : ℤ) - (p.2 : ℤ)) x =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (((N : ℤ) + 1 - |k|) : ℂ) * fourierChar k x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))
      (t := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (fun ⟨j, l⟩ h => by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h ⊢
        omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ (N : ℤ) := by
      rw [Finset.mem_Icc] at hk
      exact abs_le.mpr hk
    have hsum : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k),
        fourierChar ((p.1 : ℤ) - (p.2 : ℤ)) x =
        ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card • fourierChar k x := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const]
    rw [hsum, card_sub_eq_in_range N k hk', nsmul_eq_mul]
    congr 1
    have hnn : 0 ≤ (N : ℤ) + 1 - |k| := by omega
    exact_mod_cast Int.toNat_of_nonneg hnn
  push_cast
  rw [hnorm, hfiber, Finset.mul_sum]
  unfold fejerKernel fejerCoeff
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : |k| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  rw [if_pos hk']
  ring

private lemma continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierChar k)

private lemma integrable_fejerKernel (N : ℕ) :
    Integrable (fejerKernel N) OMA.S_mo_307223.haar := by
  have := isProbabilityMeasure_haar
  exact (continuous_fejerKernel N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma withDensityᵥ_fejerKernel (N : ℕ) :
    OMA.S_mo_307223.haar.withDensityᵥ (fejerKernel N) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fejerCoeff N k • fourierMeasure k := by
  unfold fejerKernel
  have hsum : ∀ (s : Finset ℤ),
      OMA.S_mo_307223.haar.withDensityᵥ (fun x => ∑ k ∈ s, fejerCoeff N k * fourierChar k x) =
        ∑ k ∈ s, fejerCoeff N k • fourierMeasure k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact withDensityᵥ_zero
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 : Integrable (fun x => fejerCoeff N a * fourierChar a x) OMA.S_mo_307223.haar :=
        (integrable_fourierChar a).const_mul _
      have h2 : Integrable (fun x => ∑ k ∈ s, fejerCoeff N k * fourierChar k x)
          OMA.S_mo_307223.haar :=
        integrable_finsetSum s fun k _ => (integrable_fourierChar k).const_mul _
      rw [withDensityᵥ_add' h1 h2, ih]
      congr 1
      simpa [smul_eq_mul, fourierMeasure] using
        (withDensityᵥ_smul' (μ := OMA.S_mo_307223.haar) (fourierChar a) (fejerCoeff N a))
  exact hsum _

private lemma variation_fejerKernel_eq_one (N : ℕ) :
    (OMA.S_mo_307223.haar.withDensityᵥ (fejerKernel N)).variation Set.univ = 1 := by
  rw [variation_withDensityᵥ_univ (integrable_fejerKernel N)]
  have hnn : ∀ x : 𝕋, 0 ≤ (((N : ℝ) + 1)⁻¹ *
      ‖∑ j ∈ Finset.range (N + 1), fourierChar (j : ℤ) x‖ ^ 2) := fun _ => by positivity
  have hnorm : ∀ x : 𝕋, ‖fejerKernel N x‖ = (fejerKernel N x).re := by
    intro x
    rw [fejerKernel_eq_norm_sq N x, Complex.norm_real, Complex.ofReal_re,
      Real.norm_eq_abs, abs_of_nonneg (hnn x)]
  have hint_c : ∫ x, fejerKernel N x ∂OMA.S_mo_307223.haar = 1 := by
    unfold fejerKernel
    rw [integral_finsetSum _ fun k _ => (integrable_fourierChar k).const_mul _]
    simp_rw [integral_const_mul, integral_fourierChar]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [fejerCoeff_zero]
    · intro b _ hb
      simp [hb]
    · intro h0
      exfalso
      exact h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hint_r : ∫ x, ‖fejerKernel N x‖ ∂OMA.S_mo_307223.haar = 1 := by
    simp_rw [hnorm]
    have hre : ∫ x, (fejerKernel N x).re ∂OMA.S_mo_307223.haar =
        (∫ x, fejerKernel N x ∂OMA.S_mo_307223.haar).re :=
      Complex.reCLM.integral_comp_comm (integrable_fejerKernel N)
    rw [hre, hint_c, Complex.one_re]
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_fejerKernel N), hint_r,
    ENNReal.ofReal_one]

private lemma measureConv_fejerKernel_fourierMeasure (N : ℕ) (k : ℤ) :
    OMA.S_mo_307223.measureConv (OMA.S_mo_307223.haar.withDensityᵥ (fejerKernel N))
      (fourierMeasure k) = fejerCoeff N k • fourierMeasure k := by
  rw [withDensityᵥ_fejerKernel, measureConv_finsetSum_left]
  simp_rw [measureConv_smul_left, measureConv_fourierMeasure_fourierMeasure]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [if_neg hb, vm_smul_zero]
    · intro h
      exact absurd hk h
  · have h0 : fejerCoeff N k = 0 := by
      unfold fejerCoeff
      rw [if_neg]
      intro habs
      exact hk (Finset.mem_Icc.mpr (abs_le.mp habs))
    rw [h0, vm_zero_smul]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ k := fun h => hk (h ▸ hb)
    rw [if_neg hne, vm_smul_zero]

private lemma norm_fejerCoeff_sub_one_le (N : ℕ) (k : ℤ) (hk : |k| ≤ (N : ℤ)) :
    ‖fejerCoeff N k - 1‖ ≤ (|k| : ℝ) / ((N : ℝ) + 1) := by
  unfold fejerCoeff
  rw [if_pos hk]
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hsub : (((N : ℤ) + 1 - |k|) : ℂ) / ((N : ℂ) + 1) - 1 =
      -((((|k| : ℤ) : ℂ)) / ((N : ℂ) + 1)) := by
    field_simp [hN]
    push_cast
    ring
  rw [hsub, norm_neg, norm_div]
  have h1 : ‖((|k| : ℤ) : ℂ)‖ = (|k| : ℝ) := by
    rw [Complex.norm_intCast, Int.cast_abs, abs_abs]
  have h2 : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
    have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, h2]

/-! ### Approximation of L¹ functions by trigonometric polynomials -/

private lemma exists_trigPoly_approx (f : Lp ℂ 1 OMA.S_mo_307223.haar) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℤ →₀ ℂ,
      (OMA.S_mo_307223.haar.withDensityᵥ f -
        ∑ k ∈ c.support, c k • fourierMeasure k).variation Set.univ < ENNReal.ofReal δ := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have := isProbabilityMeasure_haar
  have hdense :
      (Submodule.span ℂ (Set.range (@fourierLp 1 ⟨one_pos⟩ 1 _))).topologicalClosure = ⊤ :=
    span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 1) (by simp)
  let f' : Lp ℂ 1 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) := f
  have hmem_cl :
      f' ∈ closure (Submodule.span ℂ (Set.range (@fourierLp 1 ⟨one_pos⟩ 1 _)) :
        Set (Lp ℂ 1 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩))) := by
    change f' ∈ (Submodule.span ℂ
      (Set.range (@fourierLp 1 ⟨one_pos⟩ 1 _))).topologicalClosure
    rw [hdense]
    trivial
  obtain ⟨g, hg_span, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg_span
  obtain ⟨c, rfl⟩ := hg_span
  refine ⟨c, ?_⟩
  let gFun : 𝕋 → ℂ := fun x => ∑ k ∈ c.support, c k * fourierChar k x
  have hgFun_int : Integrable gFun OMA.S_mo_307223.haar :=
    integrable_finsetSum _ fun k _ => (integrable_fourierChar k).const_mul _
  have hsum_meas : OMA.S_mo_307223.haar.withDensityᵥ gFun =
      ∑ k ∈ c.support, c k • fourierMeasure k := by
    have haux : ∀ (s : Finset ℤ),
        OMA.S_mo_307223.haar.withDensityᵥ (fun x => ∑ k ∈ s, c k * fourierChar k x) =
          ∑ k ∈ s, c k • fourierMeasure k := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact withDensityᵥ_zero
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : Integrable (fun x => c a * fourierChar a x) OMA.S_mo_307223.haar :=
          (integrable_fourierChar a).const_mul _
        have h2 : Integrable (fun x => ∑ k ∈ s, c k * fourierChar k x) OMA.S_mo_307223.haar :=
          integrable_finsetSum s fun k _ => (integrable_fourierChar k).const_mul _
        rw [withDensityᵥ_add' h1 h2, ih]
        congr 1
        simpa [smul_eq_mul, fourierMeasure] using
          (withDensityᵥ_smul' (μ := OMA.S_mo_307223.haar) (fourierChar a) (c a))
    exact haux c.support
  have hae_g : ((c.sum fun k a => a • @fourierLp 1 ⟨one_pos⟩ 1 _ k :
      Lp ℂ 1 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)) : 𝕋 → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩]
      gFun := by
    have haux : ∀ (s : Finset ℤ),
        ((∑ k ∈ s, c k • @fourierLp 1 ⟨one_pos⟩ 1 _ k :
          Lp ℂ 1 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)) : 𝕋 → ℂ)
          =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩]
          fun x => ∑ k ∈ s, c k * fourierChar k x := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 1 (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)] with x hx
        simp only [Finset.sum_empty]
        exact hx
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hadd := Lp.coeFn_add (c a • @fourierLp 1 ⟨one_pos⟩ 1 _ a)
          (∑ k ∈ s, c k • @fourierLp 1 ⟨one_pos⟩ 1 _ k)
        have hsm := Lp.coeFn_smul (c a) (@fourierLp 1 ⟨one_pos⟩ 1 _ a)
        have hfl := coeFn_fourierLp (T := (1 : ℝ)) 1 a
        filter_upwards [hadd, hsm, hfl, ih] with x hx1 hx2 hx3 hx4
        simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx4 ⊢
        rw [hx1, hx2, hx3, hx4]
        rfl
    simpa [Finsupp.sum] using haux c.support
  rw [← hsum_meas, ← withDensityᵥ_sub (L1.integrable_coeFn f) hgFun_int,
    variation_withDensityᵥ_univ ((L1.integrable_coeFn f).sub hgFun_int)]
  have hnorm_eq : ∫⁻ x, ‖(⇑f - gFun) x‖ₑ ∂OMA.S_mo_307223.haar =
      ENNReal.ofReal (dist f' (c.sum fun k a => a • @fourierLp 1 ⟨one_pos⟩ 1 _ k)) := by
    rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_one_eq_lintegral_enorm]
    change ∫⁻ x, ‖(⇑f' - gFun) x‖ₑ ∂(@AddCircle.haarAddCircle 1 ⟨one_pos⟩) =
      ∫⁻ x, ‖(⇑(f' - c.sum fun k a => a • @fourierLp 1 ⟨one_pos⟩ 1 _ k)) x‖ₑ ∂
        (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
    refine lintegral_congr_ae ?_
    have hsub := Lp.coeFn_sub f' (c.sum fun k a => a • @fourierLp 1 ⟨one_pos⟩ 1 _ k)
    filter_upwards [hsub, hae_g] with x hx1 hx2
    simp only [Pi.sub_apply] at hx1 ⊢
    rw [hx1, hx2]
  rw [hnorm_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hdist

/-! ### Explicit inverse of λ δ₀ + finite trigonometric polynomial -/

private lemma isInvertible_smul_dirac_add_trigPoly (N : ℕ) (a : ℤ → ℂ) (lam : ℂ)
    (hlam : lam ≠ 0) (havoid : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lam + a k ≠ 0) :
    OMA.S_mo_307223.IsInvertible
      (lam • OMA.S_mo_307223.diracZero +
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k • fourierMeasure k) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let b : ℤ → ℂ := fun k => (lam + a k)⁻¹ - lam⁻¹
  let ν := lam • OMA.S_mo_307223.diracZero + ∑ k ∈ S, a k • fourierMeasure k
  let ρ := lam⁻¹ • OMA.S_mo_307223.diracZero + ∑ k ∈ S, b k • fourierMeasure k
  have hmul : OMA.S_mo_307223.measureConv ν ρ = OMA.S_mo_307223.diracZero := by
    dsimp only [ν, ρ]
    rw [measureConv_add_left, measureConv_add_right, measureConv_add_right]
    rw [measureConv_smul_left, measureConv_smul_right, measureConv_diracZero_left,
      smul_smul, mul_inv_cancel₀ hlam, one_smul]
    rw [measureConv_smul_left, measureConv_diracZero_left,
      measureConv_smul_right, measureConv_diracZero_right]
    rw [measureConv_finsetSum_left]
    have hcross :
        ∑ k ∈ S, OMA.S_mo_307223.measureConv (a k • fourierMeasure k)
            (∑ m ∈ S, b m • fourierMeasure m) =
          ∑ k ∈ S, (a k * b k) • fourierMeasure k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [measureConv_finsetSum_right]
      simp_rw [measureConv_smul_left, measureConv_smul_right,
        measureConv_fourierMeasure_fourierMeasure]
      rw [Finset.sum_eq_single k]
      · simp [smul_smul]
      · intro m _ hmk
        have hkm : k ≠ m := Ne.symm hmk
        rw [if_neg hkm, vm_smul_zero, vm_smul_zero]
      · intro h
        exact absurd hk h
    rw [hcross, Finset.smul_sum, Finset.smul_sum]
    simp_rw [smul_smul]
    have hzero :
        (∑ k ∈ S, (lam * b k) • fourierMeasure k) +
          ((∑ k ∈ S, (lam⁻¹ * a k) • fourierMeasure k) +
            ∑ k ∈ S, (a k * b k) • fourierMeasure k) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [← vm_add_smul (lam⁻¹ * a k), ← vm_add_smul (lam * b k)]
      have hcoef : lam * b k + (lam⁻¹ * a k + a k * b k) = 0 := by
        dsimp only [b]
        have hka : lam + a k ≠ 0 := havoid k hk
        field_simp [hlam, hka]
        ring
      rw [hcoef, vm_zero_smul]
    rw [add_assoc, hzero, add_zero]
  exact ⟨ρ, hmul, by rw [measureConv_comm, hmul]⟩

private lemma main_proof :
    ∀ (μ : ComplexMeasure 𝕋) (F : Finset (Lp ℂ 1 OMA.S_mo_307223.haar)) (ε : ℝ), 0 < ε →
      ∃ ν : ComplexMeasure 𝕋,
        OMA.S_mo_307223.IsInvertible ν ∧
        ∀ f ∈ F,
          (OMA.S_mo_307223.measureConv (ν - μ)
            (OMA.S_mo_307223.haar.withDensityᵥ f)).variation Set.univ < ENNReal.ofReal ε ∧
          (OMA.S_mo_307223.measureConv (OMA.S_mo_307223.haar.withDensityᵥ f)
            (ν - μ)).variation Set.univ < ENNReal.ofReal ε := by
  classical
  intro μ F ε hε
  have := isFiniteMeasure_variation μ
  have := isProbabilityMeasure_haar
  set C : ℝ := (μ.variation Set.univ).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hμ_var : μ.variation Set.univ = ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal (measure_ne_top μ.variation Set.univ)).symm
  set δ : ℝ := ε / (4 * (C + 1))
  have hδ_pos : 0 < δ := by positivity
  -- Step 1: Approximate every f ∈ F by a trigonometric polynomial within δ / 4
  have happrox : ∀ f ∈ F, ∃ c : ℤ →₀ ℂ,
      (OMA.S_mo_307223.haar.withDensityᵥ f -
        ∑ k ∈ c.support, c k • fourierMeasure k).variation Set.univ <
        ENNReal.ofReal (δ / 4) :=
    fun f _ => exists_trigPoly_approx f (by positivity)
  choose c hc using fun f : F => happrox f.1 f.2
  -- Step 2: Pick a common Fejer order N large enough for all f ∈ F
  let maxFreq : ℕ := F.attach.sup fun f => (c f).support.sup fun k => k.natAbs
  let weightOf : F → ℝ := fun f => ∑ k ∈ (c f).support, ‖c f k‖ * (|k| : ℝ)
  let sumWeights : ℝ := ∑ f ∈ F.attach, weightOf f
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * sumWeights / δ)
  let N : ℕ := max maxFreq N₀
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hfreq_le : ∀ (f : F) (k : ℤ), k ∈ (c f).support → |k| ≤ (N : ℤ) := by
    intro f k hk
    have h1 : k.natAbs ≤ maxFreq := by
      have h1a : k.natAbs ≤ (c f).support.sup fun j => j.natAbs :=
        Finset.le_sup (f := fun j : ℤ => j.natAbs) hk
      have h1b : ((c f).support.sup fun j => j.natAbs) ≤ maxFreq :=
        Finset.le_sup (f := fun g : F => (c g).support.sup fun j => j.natAbs)
          (Finset.mem_attach F f)
      exact h1a.trans h1b
    have h2 : k.natAbs ≤ N := h1.trans (le_max_left _ _)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h2
  -- Step 3: Estimate ‖(K_N - δ₀) * f‖_{TV} < δ for every f ∈ F
  let K : ComplexMeasure 𝕋 := OMA.S_mo_307223.haar.withDensityᵥ (fejerKernel N)
  have hK_var : K.variation Set.univ = 1 := variation_fejerKernel_eq_one N
  have hK_sub_var : (K - OMA.S_mo_307223.diracZero).variation Set.univ ≤ 2 := by
    calc
      (K - OMA.S_mo_307223.diracZero).variation Set.univ
          ≤ K.variation Set.univ + OMA.S_mo_307223.diracZero.variation Set.univ :=
        variation_sub_le_univ K OMA.S_mo_307223.diracZero
      _ ≤ 1 + 1 := add_le_add hK_var.le variation_diracZero_le
      _ = 2 := by norm_num
  have hfejer_approx : ∀ f ∈ F,
      (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
        (OMA.S_mo_307223.haar.withDensityᵥ f)).variation Set.univ < ENNReal.ofReal δ := by
    intro f hf
    let f' : F := ⟨f, hf⟩
    let G : ComplexMeasure 𝕋 := ∑ k ∈ (c f').support, c f' k • fourierMeasure k
    have hsplit :
        OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
            (OMA.S_mo_307223.haar.withDensityᵥ f) =
          OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
            (OMA.S_mo_307223.haar.withDensityᵥ f - G) +
          OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero) G := by
      rw [← measureConv_add_right, sub_add_cancel]
    have hterm1 :
        (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
          (OMA.S_mo_307223.haar.withDensityᵥ f - G)).variation Set.univ <
          ENNReal.ofReal (δ / 2) := by
      calc
        (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
            (OMA.S_mo_307223.haar.withDensityᵥ f - G)).variation Set.univ
            ≤ (K - OMA.S_mo_307223.diracZero).variation Set.univ *
                (OMA.S_mo_307223.haar.withDensityᵥ f - G).variation Set.univ :=
          variation_measureConv_le _ _
        _ ≤ 2 * (OMA.S_mo_307223.haar.withDensityᵥ f - G).variation Set.univ := by
          gcongr
        _ < 2 * ENNReal.ofReal (δ / 4) := by
          rw [mul_comm 2, mul_comm 2]
          exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) (hc f')
        _ = ENNReal.ofReal (δ / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
    have hterm2 :
        (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero) G).variation Set.univ <
          ENNReal.ofReal (δ / 2) := by
      have hG_eq : OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero) G =
          ∑ k ∈ (c f').support, (c f' k * (fejerCoeff N k - 1)) • fourierMeasure k := by
        dsimp only [G, K]
        rw [measureConv_sub_left, measureConv_diracZero_left, measureConv_finsetSum_right]
        simp_rw [measureConv_smul_right, measureConv_fejerKernel_fourierMeasure, smul_smul]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← vm_sub_smul]
        congr 1
        ring
      rw [hG_eq]
      have hle_sum :
          (∑ k ∈ (c f').support,
              (c f' k * (fejerCoeff N k - 1)) • fourierMeasure k).variation Set.univ ≤
            ENNReal.ofReal (∑ k ∈ (c f').support,
              ‖c f' k‖ * (|k| : ℝ) / ((N : ℝ) + 1)) := by
        calc
          (∑ k ∈ (c f').support,
                (c f' k * (fejerCoeff N k - 1)) • fourierMeasure k).variation Set.univ
              ≤ ∑ k ∈ (c f').support,
                  ((c f' k * (fejerCoeff N k - 1)) • fourierMeasure k).variation Set.univ :=
            variation_finsetSum_le _ _
          _ ≤ ∑ k ∈ (c f').support,
                ‖c f' k * (fejerCoeff N k - 1)‖ₑ * (fourierMeasure k).variation Set.univ :=
            Finset.sum_le_sum fun k _ => variation_smul_le _ _
          _ = ∑ k ∈ (c f').support, ENNReal.ofReal ‖c f' k * (fejerCoeff N k - 1)‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [variation_fourierMeasure_univ, mul_one, ofReal_norm]
          _ ≤ ∑ k ∈ (c f').support, ENNReal.ofReal (‖c f' k‖ * (|k| : ℝ) / ((N : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun k hk => ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (norm_fejerCoeff_sub_one_le N k (hfreq_le f' k hk)) (norm_nonneg _)
          _ = ENNReal.ofReal (∑ k ∈ (c f').support, ‖c f' k‖ * (|k| : ℝ) / ((N : ℝ) + 1)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
      have hreal_lt :
          ∑ k ∈ (c f').support, ‖c f' k‖ * (|k| : ℝ) / ((N : ℝ) + 1) < δ / 2 := by
        rw [← Finset.sum_div]
        have hle_sw : weightOf f' ≤ sumWeights :=
          Finset.single_le_sum (f := weightOf)
            (fun g _ => Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.mem_attach F f')
        have hN_gt : 2 * sumWeights / δ < (N : ℝ) + 1 := by
          have hleN : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right maxFreq N₀
          linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hN_pos]
        have hmul : 2 * sumWeights < ((N : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hN_gt
        have hle_sw' : ∑ k ∈ (c f').support, ‖c f' k‖ * (|k| : ℝ) ≤ sumWeights := hle_sw
        linarith
      exact hle_sum.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal_lt)
    rw [hsplit]
    calc
      (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
            (OMA.S_mo_307223.haar.withDensityᵥ f - G) +
          OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero) G).variation Set.univ
          ≤ (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
              (OMA.S_mo_307223.haar.withDensityᵥ f - G)).variation Set.univ +
            (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero) G).variation Set.univ :=
        variation_add_le_univ _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hterm1 hterm2
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  -- Step 4: Express μ * K as a finite trigonometric polynomial and choose small λ avoiding -a_k
  let a : ℤ → ℂ := fun k => fejerCoeff N k * fourierCoeffMeasure μ k
  have hμK_eq : OMA.S_mo_307223.measureConv μ K = ∑ k ∈ S, a k • fourierMeasure k := by
    dsimp only [K, S, a]
    rw [withDensityᵥ_fejerKernel, measureConv_finsetSum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [measureConv_smul_right, measureConv_fourierMeasure, smul_smul]
  let M : ℝ := (∑ f ∈ F, ‖f‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ f ∈ F, ‖f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let r : ℝ := ε / (2 * M)
  have hr_pos : 0 < r := by positivity
  let bad : Finset ℂ := S.image fun k => -a k
  let seq : ℕ → ℂ := fun m => ((r / ((m : ℝ) + 2) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro m₁ m₂ h
    have h1 : r / ((m₁ : ℝ) + 2) = r / ((m₂ : ℝ) + 2) := Complex.ofReal_injective h
    have h2 : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := by
      have hm₁ : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
      have hm₂ : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
      have := (div_eq_div_iff hm₁.ne' hm₂.ne').mp h1
      nlinarith
    exact_mod_cast add_right_cancel h2
  have hex_m : ∃ m : ℕ, seq m ∉ bad := by
    by_contra hall
    push Not at hall
    have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
    have hsub : Set.range seq ⊆ (bad : Set ℂ) := by
      rintro _ ⟨m, rfl⟩
      exact hall m
    exact hinf (bad.finite_toSet.subset hsub)
  obtain ⟨m, hm_not_bad⟩ := hex_m
  let lam : ℂ := seq m
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam, seq]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hlam_avoid : ∀ k ∈ S, lam + a k ≠ 0 := by
    intro k hk hzero
    have heq : lam = -a k := eq_neg_of_add_eq_zero_left hzero
    exact hm_not_bad (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)
  have hlam_norm : ‖lam‖ < r := by
    dsimp only [lam, seq]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hm2 : (1 : ℝ) < (m : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact div_lt_self hr_pos hm2
  -- Step 5: Construct invertible ν = lam δ₀ + μ * K and verify the strict seminorm bounds
  let ν : ComplexMeasure 𝕋 := lam • OMA.S_mo_307223.diracZero + ∑ k ∈ S, a k • fourierMeasure k
  refine ⟨ν, isInvertible_smul_dirac_add_trigPoly N a lam hlam_ne hlam_avoid, ?_⟩
  intro f hf
  have hbound :
      (OMA.S_mo_307223.measureConv (ν - μ)
        (OMA.S_mo_307223.haar.withDensityᵥ f)).variation Set.univ < ENNReal.ofReal ε := by
    have hdiff : ν - μ = lam • OMA.S_mo_307223.diracZero +
        OMA.S_mo_307223.measureConv μ (K - OMA.S_mo_307223.diracZero) := by
      dsimp only [ν]
      rw [← hμK_eq, measureConv_sub_right, measureConv_diracZero_right]
      abel
    rw [hdiff, measureConv_add_left, measureConv_smul_left, measureConv_diracZero_left,
      measureConv_assoc]
    have h1 : (lam • OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ <
        ENNReal.ofReal (ε / 2) := by
      have hf_var : (OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ =
          ENNReal.ofReal ‖f‖ := by
        rw [variation_withDensityᵥ_univ (L1.integrable_coeFn f), Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), eLpNorm_one_eq_lintegral_enorm]
      calc
        (lam • OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ
            ≤ ‖lam‖ₑ * (OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ :=
          variation_smul_le _ _
        _ = ENNReal.ofReal (‖lam‖ * ‖f‖) := by
          rw [hf_var, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
        _ < ENNReal.ofReal (ε / 2) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
          have hfM : ‖f‖ ≤ M := by
            have hle : ‖f‖ ≤ ∑ g ∈ F, ‖g‖ :=
              Finset.single_le_sum (fun g _ => norm_nonneg g) hf
            linarith
          calc
            ‖lam‖ * ‖f‖ ≤ ‖lam‖ * M := mul_le_mul_of_nonneg_left hfM (norm_nonneg _)
            _ < r * M := mul_lt_mul_of_pos_right hlam_norm hM_pos
            _ = ε / 2 := by
              dsimp only [r]
              field_simp [hM_pos.ne']
    have h2 : (OMA.S_mo_307223.measureConv μ
        (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
          (OMA.S_mo_307223.haar.withDensityᵥ f))).variation Set.univ <
        ENNReal.ofReal (ε / 2) := by
      calc
        (OMA.S_mo_307223.measureConv μ
            (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
              (OMA.S_mo_307223.haar.withDensityᵥ f))).variation Set.univ
            ≤ μ.variation Set.univ *
                (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
                  (OMA.S_mo_307223.haar.withDensityᵥ f)).variation Set.univ :=
          variation_measureConv_le _ _
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal δ := by
          rw [hμ_var]
          gcongr
          exact (hfejer_approx f hf).le
        _ = ENNReal.ofReal (C * δ) := (ENNReal.ofReal_mul hC_nonneg).symm
        _ < ENNReal.ofReal (ε / 2) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
          have hC1 : (0 : ℝ) < C + 1 := by linarith
          calc
            C * δ < (C + 1) * δ := by nlinarith
            _ = ε / 4 := by
              dsimp only [δ]
              field_simp [hC1.ne']
            _ < ε / 2 := by linarith
    calc
      (lam • OMA.S_mo_307223.haar.withDensityᵥ f +
            OMA.S_mo_307223.measureConv μ
              (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
                (OMA.S_mo_307223.haar.withDensityᵥ f))).variation Set.univ
          ≤ (lam • OMA.S_mo_307223.haar.withDensityᵥ f).variation Set.univ +
            (OMA.S_mo_307223.measureConv μ
              (OMA.S_mo_307223.measureConv (K - OMA.S_mo_307223.diracZero)
                (OMA.S_mo_307223.haar.withDensityᵥ f))).variation Set.univ :=
        variation_add_le_univ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  exact ⟨hbound, by rw [measureConv_comm]; exact hbound⟩

end MO307223Proof

theorem OMA.solution : type_of% @OMA.S_mo_307223.main := MO307223Proof.main_proof
