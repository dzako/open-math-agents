import OMAStatements.S_mo_495413
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Disproof of MathOverflow 495413

We prove that for every $n \ge 2$, every harmonic function $h$ on the open unit ball
$B_1 \subset \mathbb{R}^n$ that is continuous on $\overline{B_1}$ with $C^1$ Dirichlet boundary
data $\phi$ on $\partial B_1$, every $\xi_0 \in \partial B_1$, and every pair of coordinate
indices $i, j \in \operatorname{Fin} n$,
$$\lim_{r \to 1^-} (1 - r^2)\,\partial_i \partial_j h(r \xi_0) = 0.$$
In particular, no $C^1$ boundary datum can make this limit fail to exist.

The proof is completely self-contained:
1. Using Mathlib's spherical measure `volume.toSphere` normalized to a probability measure $\sigma$
   on $S^{n-1}$, we define the $n$-dimensional Poisson integral $H_\phi(x) = \int_{S^{n-1}} P(x, \zeta)\,\phi(\zeta)\,d\sigma(\zeta)$.
2. Direct differentiation under the integral sign gives $\Delta H_\phi = 0$ on $B_1$ and exact
   formulas for $\partial_i \partial_j H_\phi$, with $|D^2 P(x, \zeta)| \le C_n / \|x - \zeta\|^{n+1}$.
3. Explicit Householder reflections preserve Lebesgue measure and $\sigma$, so $g(x) = \int P(x, \zeta)\,d\sigma$
   is radial and harmonic on $B_1$; the radial ODE $(r^{n-1} f'(r))' = 0$ with $C^1$ regularity at
   $0$ yields $g(x) \equiv g(0) = 1$.
4. Approximate identity gives $H_\phi \to \phi(\zeta_0)$ at $\partial B_1$, and the classical
   maximum principle ($d + \varepsilon \|x\|^2$) yields $h = H_\phi$ on $B_1$.
5. Subtracting the affine tangent function $A(x) = \phi(\xi_0) + d\phi_{\xi_0}(x - \xi_0)$ gives
   $\psi(\zeta) = o(\|\zeta - \xi_0\|)$ on $S^{n-1}$ without changing $D^2 h$; splitting the
   Poisson integral of $\partial_i \partial_j P(r\xi_0, \zeta)\,\psi(\zeta)$ into near and far
   caps on $S^{n-1}$ and using $\int P(r\xi_0, \zeta)\,d\sigma = 1$ forces
   $(1 - r^2)\,\partial_i \partial_j h(r\xi_0) \to 0$ as $r \to 1^-$.
-/

namespace OMA.P_mo_495413

open OMA.S_mo_495413 MeasureTheory Filter Topology Metric Set
open scoped BigOperators ENNReal Real Pointwise

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1

/-! ### Section 1: Normalized surface measure on `S^{n-1}` and Householder invariance -/

lemma nontrivial_E {n : ℕ} (hn : 2 ≤ n) : Nontrivial (E n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

def sigma (n : ℕ) : Measure (S n) :=
  ((volume : Measure (E n)).toSphere Set.univ)⁻¹ • (volume : Measure (E n)).toSphere

lemma isProbabilityMeasure_sigma {n : ℕ} (hn : 2 ≤ n) : IsProbabilityMeasure (sigma n) := by
  have : Nontrivial (E n) := nontrivial_E hn
  refine ⟨?_⟩
  simp only [sigma, Measure.smul_apply, smul_eq_mul]
  have hne : (volume : Measure (E n)).toSphere Set.univ ≠ 0 := by
    intro h0
    exact Measure.toSphere_ne_zero (volume : Measure (E n)) (Measure.measure_univ_eq_zero.mp h0)
  have htop : (volume : Measure (E n)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne htop

/-- Explicit Householder linear isometry equivalence mapping `x` to `y` whenever `‖x‖ = ‖y‖`. -/
def householderEquiv {n : ℕ} (x y : E n) (_hnorm : ‖x‖ = ‖y‖) : E n ≃ₗᵢ[ℝ] E n :=
  if hxy : x = y then
    LinearIsometryEquiv.refl ℝ (E n)
  else
    let v : E n := x - y
    let hv : v ≠ 0 := sub_ne_zero.mpr hxy
    let hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    let f : E n →ₗ[ℝ] E n :=
      { toFun := fun z => z - ((2 * inner ℝ z v) / ‖v‖ ^ 2) • v
        map_add' := fun z₁ z₂ => by
          rw [inner_add_left]
          module
        map_smul' := fun c z => by
          rw [inner_smul_left]
          simp only [conj_trivial, RingHom.id_apply]
          module }
    have hnorm_f : ∀ z : E n, ‖f z‖ = ‖z‖ := by
      intro z
      have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
          real_inner_comm v z]
        field_simp [hv2]
        ring
      have h1 : 0 ≤ ‖f z‖ := norm_nonneg _
      have h2 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith
    have hinv : ∀ z : E n, f (f z) = z := by
      intro z
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hcoeff : 2 * (inner ℝ z v - 2 * inner ℝ z v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ z v / ‖v‖ ^ 2) := by
        field_simp [hv2]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { LinearEquiv.ofInvolutive f hinv with
      norm_map' := hnorm_f }

lemma householderEquiv_apply {n : ℕ} (x y : E n) (hnorm : ‖x‖ = ‖y‖) :
    householderEquiv x y hnorm x = y := by
  unfold householderEquiv
  split_ifs with hxy
  · simpa using hxy
  · change x - ((2 * inner ℝ x (x - y)) / ‖x - y‖ ^ 2) • (x - y) = y
    have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hv2 : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hinner : 2 * inner ℝ x (x - y) = ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
      ring
    rw [hinner, div_self hv2, one_smul, sub_sub_cancel]

/-- Any linear isometry equivalence of `E n` restricts to a measurable equivalence of `S n`
preserving `sigma n`. -/
def sphereEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) : S n ≃ᵐ S n where
  toFun ζ := ⟨T ζ.1, by simp [T.norm_map, mem_sphere_zero_iff_norm.mp ζ.2]⟩
  invFun ζ := ⟨T.symm ζ.1, by simp [T.symm.norm_map, mem_sphere_zero_iff_norm.mp ζ.2]⟩
  left_inv ζ := Subtype.ext (T.symm_apply_apply ζ.1)
  right_inv ζ := Subtype.ext (T.apply_symm_apply ζ.1)
  measurable_toFun := (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (T.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

lemma measurePreserving_sphereEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving (sphereEquiv T) (sigma n) (sigma n) := by
  have htoSphere : MeasurePreserving (sphereEquiv T)
      ((volume : Measure (E n)).toSphere) ((volume : Measure (E n)).toSphere) := by
    refine ⟨(sphereEquiv T).measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (sphereEquiv T).measurable hA,
      Measure.toSphere_apply' _ ((sphereEquiv T).measurable hA),
      Measure.toSphere_apply' _ hA]
    congr 1
    have hpre : (Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereEquiv T) ⁻¹' A))) =
        T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
      ext z
      simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, _, ⟨ζ, hζ, rfl⟩, rfl⟩
        exact ⟨t, ht, T ζ.1, ⟨⟨T ζ.1, by simp [T.norm_map, mem_sphere_zero_iff_norm.mp ζ.2]⟩,
          hζ, rfl⟩, by simp⟩
      · rintro ⟨t, ht, _, ⟨η, hη, rfl⟩, hEq⟩
        refine ⟨t, ht, T.symm η.1, ⟨(sphereEquiv T).symm η, ?_, rfl⟩, ?_⟩
        · simpa using hη
        · apply T.injective
          simp [hEq]
    rw [hpre]
    have hmeas_set : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
      have heq : Ioo (0 : ℝ) 1 • (Subtype.val '' A) =
          Subtype.val '' ((homeomorphUnitSphereProd (E n)) ⁻¹' (A ×ˢ Iio ⟨1, by simp⟩)) := by
        ext z
        simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_Iio,
          Set.mem_Ioo]
        constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨ζ, hζA, rfl⟩, rfl⟩
          have hz_ne : t • ζ.1 ≠ 0 := smul_ne_zero ht0.ne' (ne_zero_of_mem_unit_sphere ζ)
          refine ⟨⟨t • ζ.1, hz_ne⟩, ⟨?_, ?_⟩, rfl⟩
          · have hnorm : ‖t • ζ.1‖ = t := by
              rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
            have hunit : (homeomorphUnitSphereProd (E n) ⟨t • ζ.1, hz_ne⟩).1 = ζ := by
              ext; simp [homeomorphUnitSphereProd, hnorm, smul_smul, inv_mul_cancel₀ ht0.ne']
            rwa [hunit]
          · change ((homeomorphUnitSphereProd (E n) ⟨t • ζ.1, hz_ne⟩).2 : ℝ) < 1
            have h2 : ((homeomorphUnitSphereProd (E n) ⟨t • ζ.1, hz_ne⟩).2 : ℝ) = ‖t • ζ.1‖ := by
              simp [homeomorphUnitSphereProd, homeomorphSphereProd]
            rw [h2, norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
            exact ht1
        · rintro ⟨⟨z, hz_ne⟩, ⟨hzA, hz1⟩, rfl⟩
          have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
          have hzn_lt1 : ‖z‖ < 1 := by
            have h2 : ((homeomorphUnitSphereProd (E n) ⟨z, hz_ne⟩).2 : ℝ) = ‖z‖ := by
              simp [homeomorphUnitSphereProd, homeomorphSphereProd]
            have hlt : ((homeomorphUnitSphereProd (E n) ⟨z, hz_ne⟩).2 : ℝ) < 1 := hz1
            rwa [h2] at hlt
          refine ⟨‖z‖, ⟨hzn_pos, hzn_lt1⟩, (homeomorphUnitSphereProd (E n) ⟨z, hz_ne⟩).1.1,
            ⟨(homeomorphUnitSphereProd (E n) ⟨z, hz_ne⟩).1, hzA, rfl⟩, ?_⟩
          simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ hzn_pos.ne']
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E n)).compl).measurableSet_image.mpr
        ((homeomorphUnitSphereProd (E n)).measurable (hA.prod measurableSet_Iio))
    exact T.measurePreserving.measure_preimage hmeas_set.nullMeasurableSet
  refine ⟨(sphereEquiv T).measurable, ?_⟩
  ext A hA
  simp only [sigma, Measure.map_apply (sphereEquiv T).measurable hA, Measure.smul_apply, smul_eq_mul]
  rw [← Measure.map_apply (sphereEquiv T).measurable hA, htoSphere.map_eq]

/-! ### Section 2: Coordinate derivatives, Poisson kernel `P(x, ζ)`, and exact `D² P` bounds -/

lemma sqNorm_eq {n : ℕ} (x : E n) : (∑ k : Fin n, x k ^ 2) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]

lemma sqDist_eq {n : ℕ} (x ζ : E n) : (∑ k : Fin n, (x k - ζ k) ^ 2) = ‖x - ζ‖ ^ 2 := by
  have h := sqNorm_eq (x - ζ)
  simpa only [PiLp.sub_apply] using h

lemma sqDist_pos_of_ne {n : ℕ} {x ζ : E n} (hne : x ≠ ζ) :
    0 < ∑ k : Fin n, (x k - ζ k) ^ 2 := by
  rw [sqDist_eq]
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2

lemma ne_of_mem_ball_sphere {n : ℕ} {x ζ : E n} (hx : x ∈ ball (0 : E n) 1)
    (hζ : ζ ∈ S n) : x ≠ ζ := by
  intro h
  rw [mem_ball_zero_iff] at hx
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [h, hζ] at hx
  exact lt_irrefl 1 hx

lemma dist_ge_one_sub_norm {n : ℕ} {x ζ : E n} (hζ : ζ ∈ S n) :
    1 - ‖x‖ ≤ ‖x - ζ‖ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  have h := norm_sub_norm_le ζ x
  rw [hζ, norm_sub_rev] at h
  linarith

lemma dist_le_two {n : ℕ} {x ζ : E n} (hx : x ∈ closedBall (0 : E n) 1) (hζ : ζ ∈ S n) :
    ‖x - ζ‖ ≤ 2 := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_sphere_zero_iff_norm] at hζ
  calc ‖x - ζ‖ ≤ ‖x‖ + ‖ζ‖ := norm_sub_le x ζ
    _ ≤ 1 + 1 := add_le_add hx hζ.le
    _ = 2 := by norm_num

/-- The `n`-dimensional Poisson kernel `P(x, ζ) = (1 - ‖x‖²) / ‖x - ζ‖ⁿ`. -/
def poissonK {n : ℕ} (x ζ : E n) : ℝ :=
  (1 - ∑ k : Fin n, x k ^ 2) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2)

/-- First partial derivative `∂_j P(x, ζ)`. -/
def d1P {n : ℕ} (j : Fin n) (x ζ : E n) : ℝ :=
  (-2 * x j) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) -
  (n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
    (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1)

/-- Second partial derivative `∂_i ∂_j P(x, ζ)`. -/
def d2P {n : ℕ} (i j : Fin n) (x ζ : E n) : ℝ :=
  (-2 * (if i = j then (1 : ℝ) else 0)) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) +
  (2 * (n : ℝ)) * (x j * (x i - ζ i) + x i * (x j - ζ j)) *
    (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) -
  (n : ℝ) * (if i = j then (1 : ℝ) else 0) * (1 - ∑ k : Fin n, x k ^ 2) *
    (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) +
  (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) * (x i - ζ i) *
    (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2)

lemma rpow_sq_neg_half {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (r ^ 2) ^ (-(k : ℝ) / 2) = (r ^ k)⁻¹ := by
  have h1 : (r ^ 2) ^ (-(k : ℝ) / 2) = r ^ ((2 : ℝ) * (-(k : ℝ) / 2)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_cast
  rw [h1]
  have hexp : (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) := by ring
  rw [hexp, Real.rpow_neg hr.le, Real.rpow_natCast]

lemma rpow_sq_neg_half_sub {r : ℝ} (hr : 0 < r) (n m : ℕ) :
    (r ^ 2) ^ (-(n : ℝ) / 2 - (m : ℝ)) = (r ^ (n + 2 * m))⁻¹ := by
  have h1 : (r ^ 2) ^ (-(n : ℝ) / 2 - (m : ℝ)) = r ^ ((2 : ℝ) * (-(n : ℝ) / 2 - (m : ℝ))) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_cast
  rw [h1]
  have hexp : (2 : ℝ) * (-(n : ℝ) / 2 - (m : ℝ)) = -((n + 2 * m : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_neg hr.le, Real.rpow_natCast]

lemma poissonK_eq_div {n : ℕ} {x ζ : E n} (hne : x ≠ ζ) :
    poissonK x ζ = (1 - ‖x‖ ^ 2) / ‖x - ζ‖ ^ n := by
  unfold poissonK
  rw [sqNorm_eq, sqDist_eq, rpow_sq_neg_half (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) n, div_eq_mul_inv]

lemma poissonK_nonneg {n : ℕ} {x ζ : E n} (hx : x ∈ ball (0 : E n) 1) (hζ : ζ ∈ S n) :
    0 ≤ poissonK x ζ := by
  rw [poissonK_eq_div (ne_of_mem_ball_sphere hx hζ)]
  rw [mem_ball_zero_iff] at hx
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact div_nonneg h1 (pow_nonneg (norm_nonneg _) n)

lemma poissonK_zero {n : ℕ} {ζ : E n} (hζ : ζ ∈ S n) : poissonK (0 : E n) ζ = 1 := by
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [poissonK_eq_div (by intro h; rw [← h, norm_zero] at hζ; norm_num at hζ)]
  simp [hζ]

lemma poissonK_isometry {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) {x ζ : E n} (hne : x ≠ ζ) :
    poissonK (T x) (T ζ) = poissonK x ζ := by
  have hne' : T x ≠ T ζ := fun h => hne (T.injective h)
  rw [poissonK_eq_div hne', poissonK_eq_div hne, T.norm_map, ← map_sub, T.norm_map]

lemma laplacian_poissonK {n : ℕ} {x ζ : E n} (hζ : ζ ∈ S n) (hne : x ≠ ζ) :
    ∑ i : Fin n, d2P i i x ζ = 0 := by
  set S : ℝ := ∑ k : Fin n, (x k - ζ k) ^ 2
  have hS : 0 < S := sqDist_pos_of_ne hne
  set p : ℝ := S ^ (-(n : ℝ) / 2 - 2)
  have hp1 : S ^ (-(n : ℝ) / 2 - 1) = S * p := by
    have : -(n : ℝ) / 2 - 1 = (-(n : ℝ) / 2 - 2) + 1 := by ring
    rw [this, Real.rpow_add hS, Real.rpow_one, mul_comm]
  have hp0 : S ^ (-(n : ℝ) / 2) = S ^ 2 * p := by
    have : -(n : ℝ) / 2 = (-(n : ℝ) / 2 - 2) + 2 := by ring
    rw [this, Real.rpow_add hS, Real.rpow_two, mul_comm]
  have hζ_sq : ∑ k : Fin n, ζ k ^ 2 = 1 := by
    rw [sqNorm_eq, mem_sphere_zero_iff_norm.mp hζ, one_pow]
  have hterm : ∀ i : Fin n, d2P i i x ζ =
      ((-2) * S ^ 2 + 4 * (n : ℝ) * (x i * (x i - ζ i)) * S -
        (n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * S +
        (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x i - ζ i) ^ 2) * p := by
    intro i
    unfold d2P
    simp only [↓reduceIte, mul_one]
    change (-2) * S ^ (-(n : ℝ) / 2) +
      2 * (n : ℝ) * (x i * (x i - ζ i) + x i * (x i - ζ i)) * S ^ (-(n : ℝ) / 2 - 1) -
      (n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * S ^ (-(n : ℝ) / 2 - 1) +
      (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x i - ζ i) * (x i - ζ i) *
        S ^ (-(n : ℝ) / 2 - 2) = _
    rw [hp0, hp1]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum_inner :
      ∑ i : Fin n,
        ((-2) * S ^ 2 + 4 * (n : ℝ) * (x i * (x i - ζ i)) * S -
          (n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * S +
          (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x i - ζ i) ^ 2) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hdot : 2 * (∑ i : Fin n, x i * (x i - ζ i)) - S + (1 - ∑ k : Fin n, x k ^ 2) = 0 := by
      have hS_exp : S = ∑ i : Fin n, (x i ^ 2 - 2 * x i * ζ i + ζ i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      have hdot_exp : ∑ i : Fin n, x i * (x i - ζ i) =
          ∑ i : Fin n, x i ^ 2 - ∑ i : Fin n, x i * ζ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hS_exp, hdot_exp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin n, 2 * x i * ζ i = 2 * ∑ i : Fin n, x i * ζ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hζ_sq]
      ring
    have hS_def : ∑ i : Fin n, (x i - ζ i) ^ 2 = S := rfl
    rw [hS_def]
    linear_combination 2 * (n : ℝ) * S * hdot
  rw [hsum_inner, zero_mul]

/-- Explicit pointwise bound `|∂_i ∂_j P(x, ζ)| ≤ (2n² + 10n + 4) / ‖x - ζ‖^{n+1}` for `x ∈ B_1`,
`ζ ∈ S^{n-1}`. -/
def d2PConst (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 4

lemma d2PConst_pos (n : ℕ) : 0 < d2PConst n := by
  unfold d2PConst; positivity

lemma abs_d2P_le {n : ℕ} (i j : Fin n) {x ζ : E n} (hx : x ∈ ball (0 : E n) 1) (hζ : ζ ∈ S n) :
    |d2P i j x ζ| ≤ d2PConst n / ‖x - ζ‖ ^ (n + 1) := by
  have hne : x ≠ ζ := ne_of_mem_ball_sphere hx hζ
  set r : ℝ := ‖x - ζ‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hr_le2 : r ≤ 2 := dist_le_two (ball_subset_closedBall hx) hζ
  have hx_lt1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x_nn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1x_le : 1 - ‖x‖ ^ 2 ≤ 2 * r := by
    have hsub : 1 - ‖x‖ ≤ r := dist_ge_one_sub_norm hζ
    nlinarith [norm_nonneg x]
  have hcoord_x : ∀ k : Fin n, |x k| ≤ 1 := fun k =>
    le_trans (PiLp.norm_apply_le x k) hx_lt1.le
  have hcoord_d : ∀ k : Fin n, |x k - ζ k| ≤ r := fun k => by
    have := PiLp.norm_apply_le (x - ζ) k
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using this
  have hpow0 : (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) = (r ^ n)⁻¹ := by
    rw [sqDist_eq]; exact rpow_sq_neg_half hr_pos n
  have hpow1 : (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) = (r ^ (n + 2))⁻¹ := by
    rw [sqDist_eq]; simpa using rpow_sq_neg_half_sub hr_pos n 1
  have hpow2 : (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2) = (r ^ (n + 4))⁻¹ := by
    rw [sqDist_eq]; simpa using rpow_sq_neg_half_sub hr_pos n 2
  have hδ : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hT1 : |(-2 * (if i = j then (1 : ℝ) else 0)) * (r ^ n)⁻¹| ≤ 4 / r ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (inv_pos.mpr (pow_pos hr_pos n))]
    have h1 : 2 * |(if i = j then (1 : ℝ) else 0)| ≤ 2 := by linarith
    calc 2 * |(if i = j then (1 : ℝ) else 0)| * (r ^ n)⁻¹
        ≤ 2 * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hr_pos.le n))
      _ = 2 * r / r ^ (n + 1) := by rw [pow_succ]; field_simp [hr_pos.ne']
      _ ≤ 4 / r ^ (n + 1) := by
          exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le (n + 1))
  have hT2 : |(2 * (n : ℝ)) * (x j * (x i - ζ i) + x i * (x j - ζ j)) * (r ^ (n + 2))⁻¹| ≤
      4 * (n : ℝ) / r ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      abs_of_pos (inv_pos.mpr (pow_pos hr_pos (n + 2)))]
    have hmid : |x j * (x i - ζ i) + x i * (x j - ζ j)| ≤ 2 * r := by
      calc |x j * (x i - ζ i) + x i * (x j - ζ j)|
          ≤ |x j * (x i - ζ i)| + |x i * (x j - ζ j)| := abs_add_le _ _
        _ = |x j| * |x i - ζ i| + |x i| * |x j - ζ j| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * r + 1 * r := add_le_add
            (mul_le_mul (hcoord_x j) (hcoord_d i) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hcoord_x i) (hcoord_d j) (abs_nonneg _) zero_le_one)
        _ = 2 * r := by ring
    calc 2 * (n : ℝ) * |x j * (x i - ζ i) + x i * (x j - ζ j)| * (r ^ (n + 2))⁻¹
        ≤ 2 * (n : ℝ) * (2 * r) * (r ^ (n + 2))⁻¹ := by gcongr
      _ = 4 * (n : ℝ) / r ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          field_simp [hr_pos.ne']
          ring
  have hT3 : |(n : ℝ) * (if i = j then (1 : ℝ) else 0) * (1 - ‖x‖ ^ 2) * (r ^ (n + 2))⁻¹| ≤
      2 * (n : ℝ) / r ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg h1x_nn, abs_of_pos (inv_pos.mpr (pow_pos hr_pos (n + 2)))]
    calc (n : ℝ) * |(if i = j then (1 : ℝ) else 0)| * (1 - ‖x‖ ^ 2) * (r ^ (n + 2))⁻¹
        ≤ (n : ℝ) * 1 * (2 * r) * (r ^ (n + 2))⁻¹ := by
          have h1 : (n : ℝ) * |(if i = j then (1 : ℝ) else 0)| ≤ (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg n)
          have h2 : (n : ℝ) * |(if i = j then (1 : ℝ) else 0)| * (1 - ‖x‖ ^ 2) ≤
              (n : ℝ) * 1 * (2 * r) :=
            mul_le_mul h1 h1x_le h1x_nn (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (pow_nonneg hr_pos.le (n + 2)))
      _ = 2 * (n : ℝ) / r ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          field_simp [hr_pos.ne']
  have hT4 : |(n : ℝ) * ((n : ℝ) + 2) * (1 - ‖x‖ ^ 2) * (x j - ζ j) * (x i - ζ i) *
      (r ^ (n + 4))⁻¹| ≤ 2 * (n : ℝ) * ((n : ℝ) + 2) / r ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2)),
      abs_of_nonneg h1x_nn, abs_of_pos (inv_pos.mpr (pow_pos hr_pos (n + 4)))]
    have hprod : (1 - ‖x‖ ^ 2) * |x j - ζ j| * |x i - ζ i| ≤ (2 * r) * r * r := by
      have h1 : (1 - ‖x‖ ^ 2) * |x j - ζ j| ≤ (2 * r) * r :=
        mul_le_mul h1x_le (hcoord_d j) (abs_nonneg _) (by positivity)
      exact mul_le_mul h1 (hcoord_d i) (abs_nonneg _) (by positivity)
    calc (n : ℝ) * ((n : ℝ) + 2) * (1 - ‖x‖ ^ 2) * |x j - ζ j| * |x i - ζ i| * (r ^ (n + 4))⁻¹
        = (n : ℝ) * ((n : ℝ) + 2) * ((1 - ‖x‖ ^ 2) * |x j - ζ j| * |x i - ζ i|) * (r ^ (n + 4))⁻¹ := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) + 2) * ((2 * r) * r * r) * (r ^ (n + 4))⁻¹ := by gcongr
      _ = 2 * (n : ℝ) * ((n : ℝ) + 2) / r ^ (n + 1) := by
          rw [show n + 4 = (n + 1) + 3 by omega, pow_add]
          field_simp [hr_pos.ne']
  unfold d2P d2PConst
  rw [sqNorm_eq, hpow0, hpow1, hpow2]
  have htri : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    calc |a + b - c + d| ≤ |a + b - c| + |d| := abs_add_le _ _
      _ ≤ (|a + b| + |c|) + |d| := by gcongr; exact abs_sub _ _
      _ ≤ ((|a| + |b|) + |c|) + |d| := by gcongr; exact abs_add_le _ _
      _ = |a| + |b| + |c| + |d| := by ring
  calc _ ≤ 4 / r ^ (n + 1) + 4 * (n : ℝ) / r ^ (n + 1) + 2 * (n : ℝ) / r ^ (n + 1) +
          2 * (n : ℝ) * ((n : ℝ) + 2) / r ^ (n + 1) := by
        refine (htri _ _ _ _).trans ?_
        linarith [hT1, hT2, hT3, hT4]
    _ = (2 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 4) / r ^ (n + 1) := by ring

/-! ### Section 2b: Fréchet differentiability of `poissonK` and `d1P` -/

/-- Helper linear functional `v ↦ ∑ j, c j * v j` as a continuous linear map `E n →L[ℝ] ℝ`. -/
def gradCLM {n : ℕ} (c : Fin n → ℝ) : E n →L[ℝ] ℝ :=
  ∑ j : Fin n, c j • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)

lemma gradCLM_apply {n : ℕ} (c : Fin n → ℝ) (v : E n) :
    gradCLM c v = ∑ j : Fin n, c j * v j := by
  simp [gradCLM, smul_eq_mul]

lemma gradCLM_single {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    gradCLM c (EuclideanSpace.single k (1 : ℝ)) = c k := by
  rw [gradCLM_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma hasFDerivAt_coord {n : ℕ} (k : Fin n) (x : E n) :
    HasFDerivAt (fun y : E n => y k) (EuclideanSpace.proj k : E n →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : E n →L[ℝ] ℝ).hasFDerivAt

lemma hasFDerivAt_sqNorm {n : ℕ} (x : E n) :
    HasFDerivAt (fun y : E n => ∑ k : Fin n, y k ^ 2) (gradCLM (fun k => 2 * x k)) x := by
  have hterm : ∀ k : Fin n,
      HasFDerivAt (fun y : E n => y k ^ 2) ((2 * x k) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ)) x := by
    intro k
    have h1 := (hasFDerivAt_coord k x).pow 2
    have heq : ((2 : ℕ) • x k ^ (2 - 1)) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ) =
        (2 * x k) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ) := by
      ext v; simp [nsmul_eq_mul]
    rwa [heq] at h1
  simpa [gradCLM] using HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k

lemma hasFDerivAt_sqDist {n : ℕ} (x ζ : E n) :
    HasFDerivAt (fun y : E n => ∑ k : Fin n, (y k - ζ k) ^ 2)
      (gradCLM (fun k => 2 * (x k - ζ k))) x := by
  have hterm : ∀ k : Fin n,
      HasFDerivAt (fun y : E n => (y k - ζ k) ^ 2)
        ((2 * (x k - ζ k)) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ)) x := by
    intro k
    have h1 := ((hasFDerivAt_coord k x).sub_const (ζ k)).pow 2
    have heq : ((2 : ℕ) • (x k - ζ k) ^ (2 - 1)) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ) =
        (2 * (x k - ζ k)) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ) := by
      ext v; simp [nsmul_eq_mul]
    rwa [heq] at h1
  simpa [gradCLM] using HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k

lemma hasFDerivAt_sqDist_rpow {n : ℕ} {x ζ : E n} (hne : x ≠ ζ) (p : ℝ) :
    HasFDerivAt (fun y : E n => (∑ k : Fin n, (y k - ζ k) ^ 2) ^ p)
      (gradCLM (fun k => (2 * p * (∑ m : Fin n, (x m - ζ m) ^ 2) ^ (p - 1)) * (x k - ζ k))) x := by
  have hpos : 0 < ∑ k : Fin n, (x k - ζ k) ^ 2 := sqDist_pos_of_ne hne
  have hrpow : HasDerivAt (fun t : ℝ => t ^ p) (p * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (p - 1))
      (∑ k : Fin n, (x k - ζ k) ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hrpow.comp_hasFDerivAt x (hasFDerivAt_sqDist x ζ)
  have heq : (p * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (p - 1)) • gradCLM (fun k => 2 * (x k - ζ k)) =
      gradCLM (fun k => (2 * p * (∑ m : Fin n, (x m - ζ m) ^ 2) ^ (p - 1)) * (x k - ζ k)) := by
    ext v
    simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rwa [heq] at hcomp

lemma hasFDerivAt_poissonK {n : ℕ} {x ζ : E n} (hne : x ≠ ζ) :
    HasFDerivAt (fun y : E n => poissonK y ζ) (gradCLM (fun j => d1P j x ζ)) x := by
  have h1 : HasFDerivAt (fun y : E n => 1 - ∑ k : Fin n, y k ^ 2)
      (-(gradCLM (fun k => 2 * x k))) x := (hasFDerivAt_sqNorm x).const_sub 1
  have h2 := hasFDerivAt_sqDist_rpow hne (-(n : ℝ) / 2)
  have hmul := h1.mul h2
  have heq : (1 - ∑ k : Fin n, x k ^ 2) •
        gradCLM (fun k => (2 * (-(n : ℝ) / 2) * (∑ m : Fin n, (x m - ζ m) ^ 2) ^ (-(n : ℝ) / 2 - 1)) * (x k - ζ k)) +
      (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) • (-gradCLM (fun k => 2 * x k)) =
      gradCLM (fun j => d1P j x ζ) := by
    ext v
    simp only [gradCLM_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, d1P]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [heq] at hmul

lemma hasFDerivAt_d1P {n : ℕ} (j : Fin n) {x ζ : E n} (hne : x ≠ ζ) :
    HasFDerivAt (fun y : E n => d1P j y ζ) (gradCLM (fun i => d2P i j x ζ)) x := by
  -- Part 1: (-2 * y j) * S^{-n/2}
  have ha1 : HasFDerivAt (fun y : E n => -2 * y j) ((-2 : ℝ) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x :=
    (hasFDerivAt_coord j x).const_mul (-2)
  have ha2 := hasFDerivAt_sqDist_rpow hne (-(n : ℝ) / 2)
  have hA := ha1.mul ha2
  -- Part 2: n * (1 - ∑ y k^2) * (y j - ζ j) * S^{-n/2 - 1}
  have hb1 : HasFDerivAt (fun y : E n => (n : ℝ) * (1 - ∑ k : Fin n, y k ^ 2))
      ((n : ℝ) • (-(gradCLM (fun k => 2 * x k)))) x :=
    ((hasFDerivAt_sqNorm x).const_sub 1).const_mul (n : ℝ)
  have hb2 : HasFDerivAt (fun y : E n => y j - ζ j) (EuclideanSpace.proj j : E n →L[ℝ] ℝ) x :=
    (hasFDerivAt_coord j x).sub_const (ζ j)
  have hb12 := hb1.mul hb2
  have hb3 := hasFDerivAt_sqDist_rpow hne (-(n : ℝ) / 2 - 1)
  have hB := hb12.mul hb3
  have hsub := hA.sub hB
  suffices hclm : gradCLM (fun i => d2P i j x ζ) = _ by
    rw [hclm]; exact hsub
  ext v
  have hproj : (EuclideanSpace.proj j : E n →L[ℝ] ℝ) v = v j := rfl
  simp only [gradCLM_apply, sub_apply, add_apply, smul_apply, neg_apply, Pi.mul_apply, hproj, smul_eq_mul, d2P]
  have hvj : v j = ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * v i := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrew1 : (-2 : ℝ) * v j * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) =
      ∑ i : Fin n, (-2 * (if i = j then (1 : ℝ) else 0)) *
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) * v i := by
    rw [hvj, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrew2 : (n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * v j *
      (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) =
      ∑ i : Fin n, (n : ℝ) * (if i = j then (1 : ℝ) else 0) *
        (1 - ∑ k : Fin n, x k ^ 2) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * v i := by
    rw [hvj, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLHS :
      (∑ i : Fin n,
        ((-2 * if i = j then (1 : ℝ) else 0) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) +
          2 * (n : ℝ) * (x j * (x i - ζ i) + x i * (x j - ζ j)) *
            (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) -
          (n : ℝ) * (if i = j then (1 : ℝ) else 0) * (1 - ∑ k : Fin n, x k ^ 2) *
            (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) +
          (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) * (x i - ζ i) *
            (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2)) * v i) =
      (∑ i : Fin n, (-2 * (if i = j then (1 : ℝ) else 0)) *
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) * v i) +
      (∑ i : Fin n, 2 * (n : ℝ) * (x j * (x i - ζ i) + x i * (x j - ζ j)) *
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * v i) -
      (∑ i : Fin n, (n : ℝ) * (if i = j then (1 : ℝ) else 0) *
        (1 - ∑ k : Fin n, x k ^ 2) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * v i) +
      (∑ i : Fin n, (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
        (x i - ζ i) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2) * v i) := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hLHS, ← hrew1, ← hrew2]
  have hRHS_sums :
      (-2 * x j) * (∑ i : Fin n, 2 * (-(n : ℝ) / 2) *
          (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * (x i - ζ i) * v i) +
      (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2) * (-2 * v j) -
      ((n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
          (∑ i : Fin n, 2 * (-(n : ℝ) / 2 - 1) *
            (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1 - 1) * (x i - ζ i) * v i) +
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) *
          ((n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * v j +
            (x j - ζ j) * ((n : ℝ) * -(∑ i : Fin n, 2 * x i * v i)))) =
      (-2 * v j * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2)) -
      ((n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * v j *
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1)) +
      (∑ i : Fin n, 2 * (n : ℝ) * (x j * (x i - ζ i) + x i * (x j - ζ j)) *
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * v i) +
      (∑ i : Fin n, (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
        (x i - ζ i) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2) * v i) := by
    have hpow_eq : -(n : ℝ) / 2 - 1 - 1 = -(n : ℝ) / 2 - 2 := by ring
    rw [hpow_eq]
    have hsumA :
        (-2 * x j) * (∑ i : Fin n, 2 * (-(n : ℝ) / 2) *
            (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * (x i - ζ i) * v i) -
        (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) *
            ((x j - ζ j) * ((n : ℝ) * -(∑ i : Fin n, 2 * x i * v i))) =
        ∑ i : Fin n, 2 * (n : ℝ) * (x j * (x i - ζ i) + x i * (x j - ζ j)) *
          (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 1) * v i := by
      simp only [Finset.mul_sum, mul_neg, sub_neg_eq_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsumB :
        -((n : ℝ) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
            (∑ i : Fin n, 2 * (-(n : ℝ) / 2 - 1) *
              (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2) * (x i - ζ i) * v i)) =
        ∑ i : Fin n, (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, x k ^ 2) * (x j - ζ j) *
          (x i - ζ i) * (∑ k : Fin n, (x k - ζ k) ^ 2) ^ (-(n : ℝ) / 2 - 2) * v i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  linarith

/-! ### Section 3: Poisson integral, `C²` regularity, and harmonicity on `B_1` -/

/-- The Poisson integral `H_φ(x) = ∫_{S^{n-1}} P(x, ζ) φ(ζ) dσ(ζ)`. -/
def poissonInt {n : ℕ} (φ : E n → ℝ) (x : E n) : ℝ :=
  ∫ ζ : S n, poissonK x ζ.1 * φ ζ.1 ∂(sigma n)

lemma continuousOn_sqDist_rpow {n : ℕ} (p : ℝ) :
    ContinuousOn (fun q : E n × S n => (∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) ^ p)
      (ball (0 : E n) 1 ×ˢ Set.univ) := by
  have hsum : Continuous (fun q : E n × S n => ∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) :=
    continuous_finsetSum _ fun k _ =>
      (((EuclideanSpace.proj k).continuous.comp continuous_fst).sub
        ((EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd))).pow 2
  refine hsum.continuousOn.rpow_const fun q hq => Or.inl ?_
  exact (sqDist_pos_of_ne (ne_of_mem_ball_sphere hq.1 q.2.2)).ne'

lemma continuousOn_poissonK {n : ℕ} :
    ContinuousOn (fun q : E n × S n => poissonK q.1 q.2.1) (ball (0 : E n) 1 ×ˢ Set.univ) := by
  have h1 : Continuous (fun q : E n × S n => 1 - ∑ k : Fin n, q.1 k ^ 2) :=
    continuous_const.sub (continuous_finsetSum _ fun k _ =>
      ((EuclideanSpace.proj k).continuous.comp continuous_fst).pow 2)
  exact h1.continuousOn.mul (continuousOn_sqDist_rpow _)

lemma continuousOn_d1P {n : ℕ} (j : Fin n) :
    ContinuousOn (fun q : E n × S n => d1P j q.1 q.2.1) (ball (0 : E n) 1 ×ˢ Set.univ) := by
  have hx : ∀ k, Continuous (fun q : E n × S n => q.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_fst
  have hζ : ∀ k, Continuous (fun q : E n × S n => q.2.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have h1x : Continuous (fun q : E n × S n => 1 - ∑ k : Fin n, q.1 k ^ 2) :=
    continuous_const.sub (continuous_finsetSum _ fun k _ => (hx k).pow 2)
  unfold d1P
  exact ((continuous_const.mul (hx j)).continuousOn.mul (continuousOn_sqDist_rpow _)).sub
    ((((continuous_const.mul h1x).mul ((hx j).sub (hζ j))).continuousOn).mul
      (continuousOn_sqDist_rpow _))

lemma continuousOn_d2P {n : ℕ} (i j : Fin n) :
    ContinuousOn (fun q : E n × S n => d2P i j q.1 q.2.1) (ball (0 : E n) 1 ×ˢ Set.univ) := by
  have hx : ∀ k, Continuous (fun q : E n × S n => q.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_fst
  have hζ : ∀ k, Continuous (fun q : E n × S n => q.2.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have h1x : Continuous (fun q : E n × S n => 1 - ∑ k : Fin n, q.1 k ^ 2) :=
    continuous_const.sub (continuous_finsetSum _ fun k _ => (hx k).pow 2)
  unfold d2P
  have ht1 : ContinuousOn (fun q : E n × S n =>
      (-2 * if i = j then (1 : ℝ) else 0) *
        (∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) ^ (-(n : ℝ) / 2))
      (ball (0 : E n) 1 ×ˢ Set.univ) :=
    continuousOn_const.mul (continuousOn_sqDist_rpow _)
  have ht2 : ContinuousOn (fun q : E n × S n =>
      (2 * (n : ℝ)) * (q.1 j * (q.1 i - q.2.1 i) + q.1 i * (q.1 j - q.2.1 j)) *
        (∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) ^ (-(n : ℝ) / 2 - 1))
      (ball (0 : E n) 1 ×ˢ Set.univ) :=
    (continuous_const.mul (((hx j).mul ((hx i).sub (hζ i))).add
      ((hx i).mul ((hx j).sub (hζ j))))).continuousOn.mul (continuousOn_sqDist_rpow _)
  have ht3 : ContinuousOn (fun q : E n × S n =>
      (n : ℝ) * (if i = j then (1 : ℝ) else 0) * (1 - ∑ k : Fin n, q.1 k ^ 2) *
        (∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) ^ (-(n : ℝ) / 2 - 1))
      (ball (0 : E n) 1 ×ˢ Set.univ) :=
    ((continuous_const.mul h1x).continuousOn).mul (continuousOn_sqDist_rpow _)
  have ht4 : ContinuousOn (fun q : E n × S n =>
      (n : ℝ) * ((n : ℝ) + 2) * (1 - ∑ k : Fin n, q.1 k ^ 2) * (q.1 j - q.2.1 j) *
        (q.1 i - q.2.1 i) * (∑ k : Fin n, (q.1 k - q.2.1 k) ^ 2) ^ (-(n : ℝ) / 2 - 2))
      (ball (0 : E n) 1 ×ˢ Set.univ) :=
    ((((continuous_const.mul h1x).mul ((hx j).sub (hζ j))).mul
      ((hx i).sub (hζ i))).continuousOn).mul (continuousOn_sqDist_rpow _)
  exact ((ht1.add ht2).sub ht3).add ht4

lemma continuous_gradCLM_comp {n : ℕ} {α : Type*} [TopologicalSpace α]
    {c : Fin n → α → ℝ} (hc : ∀ k, Continuous (c k)) :
    Continuous (fun a => gradCLM (fun k => c k a)) := by
  unfold gradCLM
  exact continuous_finsetSum _ fun k _ => (hc k).smul continuous_const

lemma continuousOn_gradCLM_comp {n : ℕ} {α : Type*} [TopologicalSpace α] {s : Set α}
    {c : Fin n → α → ℝ} (hc : ∀ k, ContinuousOn (c k) s) :
    ContinuousOn (fun a => gradCLM (fun k => c k a)) s := by
  unfold gradCLM
  exact continuousOn_finsetSum _ fun k _ => (hc k).smul continuousOn_const

lemma hasFDerivAt_poissonInt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) {x₀ : E n} (hx₀ : x₀ ∈ ball (0 : E n) 1) :
    HasFDerivAt (poissonInt φ)
      (gradCLM (fun j => ∫ ζ : S n, d1P j x₀ ζ.1 * φ ζ.1 ∂(sigma n))) x₀ := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  have hφ_cont : Continuous (fun ζ : S n => φ ζ.1) := hφ.comp_continuous continuous_subtype_val fun ζ => ζ.2
  have hrad : 0 < (1 - ‖x₀‖) / 2 := by
    rw [mem_ball_zero_iff] at hx₀; linarith
  let K : Set (E n) := closedBall x₀ ((1 - ‖x₀‖) / 2)
  have hK_sub : K ⊆ ball (0 : E n) 1 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff] at hx₀ ⊢
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ (1 - ‖x₀‖) / 2 + ‖x₀‖ := by linarith
      _ < 1 := by linarith
  have hK_nhds : K ∈ 𝓝 x₀ := closedBall_mem_nhds x₀ hrad
  have hF'_cont : ContinuousOn (fun q : E n × S n => gradCLM (fun j => d1P j q.1 q.2.1 * φ q.2.1))
      (K ×ˢ Set.univ) :=
    continuousOn_gradCLM_comp fun j =>
      ((continuousOn_d1P j).mono (Set.prod_mono hK_sub Subset.rfl)).mul
        (hφ_cont.comp continuous_snd).continuousOn
  have hK_comp : IsCompact (K ×ˢ (Set.univ : Set (S n))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ x ∈ ball (0 : E n) 1,
      AEStronglyMeasurable (fun ζ : S n => poissonK x ζ.1 * φ ζ.1) (sigma n) := by
    intro x hx
    have hc : Continuous (fun ζ : S n => poissonK x ζ.1 * φ ζ.1) :=
      ((continuousOn_poissonK.comp_continuous (continuous_const.prodMk continuous_id)
        (fun ζ => ⟨hx, trivial⟩))).mul hφ_cont
    exact hc.aestronglyMeasurable
  have hF_int : Integrable (fun ζ : S n => poissonK x₀ ζ.1 * φ ζ.1) (sigma n) :=
    (((continuousOn_poissonK.comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨hx₀, trivial⟩))).mul hφ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun ζ : S n => gradCLM (fun j => d1P j x₀ ζ.1 * φ ζ.1)) (sigma n) :=
    (hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨mem_closedBall_self hrad.le, trivial⟩)).aestronglyMeasurable
  have hdiff : ∀ᵐ ζ : S n ∂(sigma n), ∀ x ∈ K,
      HasFDerivAt (fun y : E n => poissonK y ζ.1 * φ ζ.1)
        (gradCLM (fun j => d1P j x ζ.1 * φ ζ.1)) x := by
    refine Eventually.of_forall fun ζ x hx => ?_
    have h1 := (hasFDerivAt_poissonK (ne_of_mem_ball_sphere (hK_sub hx) ζ.2)).mul_const (φ ζ.1)
    have heq : φ ζ.1 • gradCLM (fun j => d1P j x ζ.1) = gradCLM (fun j => d1P j x ζ.1 * φ ζ.1) := by
      ext v
      simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rwa [heq] at h1
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x (ζ : S n) => poissonK x ζ.1 * φ ζ.1)
    (F' := fun x (ζ : S n) => gradCLM (fun j => d1P j x ζ.1 * φ ζ.1))
    (bound := fun _ => M) hK_nhds
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀) hF_meas)
    hF_int hF'_meas
    (Eventually.of_forall fun ζ x hx => hM (x, ζ) ⟨hx, trivial⟩)
    (integrable_const M) hdiff
  have hclm_eq : (∫ ζ : S n, gradCLM (fun j => d1P j x₀ ζ.1 * φ ζ.1) ∂(sigma n)) =
      gradCLM (fun j => ∫ ζ : S n, d1P j x₀ ζ.1 * φ ζ.1 ∂(sigma n)) := by
    ext v
    have hint_clm : Integrable (fun ζ : S n => gradCLM (fun j => d1P j x₀ ζ.1 * φ ζ.1)) (sigma n) :=
      (hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun ζ => ⟨mem_closedBall_self hrad.le, trivial⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hint_clm v, gradCLM_apply]
    simp_rw [gradCLM_apply]
    rw [integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun j _ => by rw [integral_mul_const]
    · intro j _
      have hc : Continuous (fun ζ : S n => d1P j x₀ ζ.1 * φ ζ.1 * v j) :=
        (((continuousOn_d1P j).comp_continuous (continuous_const.prodMk continuous_id)
          (fun ζ => ⟨hx₀, trivial⟩)).mul hφ_cont).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rwa [hclm_eq] at hres

lemma partialDeriv_poissonInt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) (j : Fin n) {x₀ : E n} (hx₀ : x₀ ∈ ball (0 : E n) 1) :
    partialDeriv j (poissonInt φ) x₀ = ∫ ζ : S n, d1P j x₀ ζ.1 * φ ζ.1 ∂(sigma n) := by
  unfold partialDeriv
  rw [(hasFDerivAt_poissonInt hn hφ hx₀).fderiv, gradCLM_single]

lemma hasFDerivAt_partialDeriv_poissonInt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) (j : Fin n) {x₀ : E n} (hx₀ : x₀ ∈ ball (0 : E n) 1) :
    HasFDerivAt (partialDeriv j (poissonInt φ))
      (gradCLM (fun i => ∫ ζ : S n, d2P i j x₀ ζ.1 * φ ζ.1 ∂(sigma n))) x₀ := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  have hφ_cont : Continuous (fun ζ : S n => φ ζ.1) :=
    hφ.comp_continuous continuous_subtype_val fun ζ => ζ.2
  have hrad : 0 < (1 - ‖x₀‖) / 2 := by
    rw [mem_ball_zero_iff] at hx₀; linarith
  let K : Set (E n) := closedBall x₀ ((1 - ‖x₀‖) / 2)
  have hK_sub : K ⊆ ball (0 : E n) 1 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff] at hx₀ ⊢
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ (1 - ‖x₀‖) / 2 + ‖x₀‖ := by linarith
      _ < 1 := by linarith
  have hK_nhds : K ∈ 𝓝 x₀ := closedBall_mem_nhds x₀ hrad
  have hF'_cont : ContinuousOn (fun q : E n × S n => gradCLM (fun i => d2P i j q.1 q.2.1 * φ q.2.1))
      (K ×ˢ Set.univ) :=
    continuousOn_gradCLM_comp fun i =>
      ((continuousOn_d2P i j).mono (Set.prod_mono hK_sub Subset.rfl)).mul
        (hφ_cont.comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ x ∈ ball (0 : E n) 1,
      AEStronglyMeasurable (fun ζ : S n => d1P j x ζ.1 * φ ζ.1) (sigma n) := fun x hx =>
    (((continuousOn_d1P j).comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨hx, trivial⟩)).mul hφ_cont).aestronglyMeasurable
  have hF_int : Integrable (fun ζ : S n => d1P j x₀ ζ.1 * φ ζ.1) (sigma n) :=
    (((continuousOn_d1P j).comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨hx₀, trivial⟩)).mul hφ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun ζ : S n => gradCLM (fun i => d2P i j x₀ ζ.1 * φ ζ.1)) (sigma n) :=
    (hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨mem_closedBall_self hrad.le, trivial⟩)).aestronglyMeasurable
  have hdiff : ∀ᵐ ζ : S n ∂(sigma n), ∀ x ∈ K,
      HasFDerivAt (fun y : E n => d1P j y ζ.1 * φ ζ.1)
        (gradCLM (fun i => d2P i j x ζ.1 * φ ζ.1)) x := by
    refine Eventually.of_forall fun ζ x hx => ?_
    have h1 := (hasFDerivAt_d1P j (ne_of_mem_ball_sphere (hK_sub hx) ζ.2)).mul_const (φ ζ.1)
    have heq : φ ζ.1 • gradCLM (fun i => d2P i j x ζ.1) = gradCLM (fun i => d2P i j x ζ.1 * φ ζ.1) := by
      ext v
      simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rwa [heq] at h1
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x (ζ : S n) => d1P j x ζ.1 * φ ζ.1)
    (F' := fun x (ζ : S n) => gradCLM (fun i => d2P i j x ζ.1 * φ ζ.1))
    (bound := fun _ => M) hK_nhds
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀) hF_meas)
    hF_int hF'_meas
    (Eventually.of_forall fun ζ x hx => hM (x, ζ) ⟨hx, trivial⟩)
    (integrable_const M) hdiff
  have hclm_eq : (∫ ζ : S n, gradCLM (fun i => d2P i j x₀ ζ.1 * φ ζ.1) ∂(sigma n)) =
      gradCLM (fun i => ∫ ζ : S n, d2P i j x₀ ζ.1 * φ ζ.1 ∂(sigma n)) := by
    ext v
    have hint_clm : Integrable (fun ζ : S n => gradCLM (fun i => d2P i j x₀ ζ.1 * φ ζ.1)) (sigma n) :=
      (hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun ζ => ⟨mem_closedBall_self hrad.le, trivial⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hint_clm v, gradCLM_apply]
    simp_rw [gradCLM_apply]
    rw [integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun i _ => by rw [integral_mul_const]
    · intro i _
      have hc : Continuous (fun ζ : S n => d2P i j x₀ ζ.1 * φ ζ.1 * v i) :=
        (((continuousOn_d2P i j).comp_continuous (continuous_const.prodMk continuous_id)
          (fun ζ => ⟨hx₀, trivial⟩)).mul hφ_cont).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hclm_eq] at hres
  refine hres.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
  exact partialDeriv_poissonInt hn hφ j hx

lemma partialDeriv_partialDeriv_poissonInt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) (i j : Fin n) {x₀ : E n} (hx₀ : x₀ ∈ ball (0 : E n) 1) :
    partialDeriv i (partialDeriv j (poissonInt φ)) x₀ =
      ∫ ζ : S n, d2P i j x₀ ζ.1 * φ ζ.1 ∂(sigma n) := by
  change fderiv ℝ (partialDeriv j (poissonInt φ)) x₀ (EuclideanSpace.single i (1 : ℝ)) = _
  rw [(hasFDerivAt_partialDeriv_poissonInt hn hφ j hx₀).fderiv, gradCLM_single]

lemma continuousOn_integral_d2P {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) (i j : Fin n) :
    ContinuousOn (fun x : E n => ∫ ζ : S n, d2P i j x ζ.1 * φ ζ.1 ∂(sigma n))
      (ball (0 : E n) 1) := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  have hφ_cont : Continuous (fun ζ : S n => φ ζ.1) :=
    hφ.comp_continuous continuous_subtype_val fun ζ => ζ.2
  intro x₀ hx₀
  have hrad : 0 < (1 - ‖x₀‖) / 2 := by rw [mem_ball_zero_iff] at hx₀; linarith
  let K : Set (E n) := closedBall x₀ ((1 - ‖x₀‖) / 2)
  have hK_sub : K ⊆ ball (0 : E n) 1 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff] at hx₀ ⊢
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ (1 - ‖x₀‖) / 2 + ‖x₀‖ := by linarith
      _ < 1 := by linarith
  have hcont_prod : ContinuousOn (fun q : E n × S n => d2P i j q.1 q.2.1 * φ q.2.1)
      (K ×ˢ Set.univ) :=
    ((continuousOn_d2P i j).mono (Set.prod_mono hK_sub Subset.rfl)).mul
      (hφ_cont.comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn hcont_prod
  have hca : ContinuousAt (fun x : E n => ∫ ζ : S n, d2P i j x ζ.1 * φ ζ.1 ∂(sigma n)) x₀ := by
    refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
      exact (((continuousOn_d2P i j).comp_continuous (continuous_const.prodMk continuous_id)
        (fun ζ => ⟨hx, trivial⟩)).mul hφ_cont).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds x₀ hrad] with x hx
      exact Eventually.of_forall fun ζ => hM (x, ζ) ⟨hx, trivial⟩
    · refine Eventually.of_forall fun ζ => ?_
      exact ((continuousOn_d2P i j).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, trivial⟩) |>.mul continuousOn_const).continuousAt
        (isOpen_ball.mem_nhds hx₀)
  exact hca.continuousWithinAt

lemma isHarmonicOnUnitBall_poissonInt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) :
    IsHarmonicOnUnitBall (poissonInt φ) := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  have hφ_cont : Continuous (fun ζ : S n => φ ζ.1) :=
    hφ.comp_continuous continuous_subtype_val fun ζ => ζ.2
  refine ⟨?_, ?_⟩
  · -- ContDiffOn ℝ 2 (poissonInt φ) (ball 0 1)
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx => (hasFDerivAt_poissonInt hn hφ hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    have hfderiv_eq : ∀ x ∈ ball (0 : E n) 1,
        fderiv ℝ (poissonInt φ) x =
          ∑ j : Fin n, (partialDeriv j (poissonInt φ) x) • EuclideanSpace.proj j := by
      intro x hx
      rw [(hasFDerivAt_poissonInt hn hφ hx).fderiv]
      unfold gradCLM
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_poissonInt hn hφ j hx]
    have hdiff1 : ∀ x ∈ ball (0 : E n) 1,
        HasFDerivAt (fderiv ℝ (poissonInt φ))
          (∑ j : Fin n,
            (gradCLM (fun i => ∫ ζ : S n, d2P i j x ζ.1 * φ ζ.1 ∂(sigma n))).smulRight
              (EuclideanSpace.proj j)) x := by
      intro x hx
      have hterm : ∀ j : Fin n,
          HasFDerivAt (fun y => (partialDeriv j (poissonInt φ) y) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ))
            ((gradCLM (fun i => ∫ ζ : S n, d2P i j x ζ.1 * φ ζ.1 ∂(sigma n))).smulRight
              (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x := fun j =>
        (hasFDerivAt_partialDeriv_poissonInt hn hφ j hx).smul_const (EuclideanSpace.proj j : E n →L[ℝ] ℝ)
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
      exact hsum.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hfderiv_eq y hy)
    refine ⟨fun x hx => (hdiff1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have hcont_rhs : ContinuousOn (fun x : E n =>
        ∑ j : Fin n,
          (gradCLM (fun i => ∫ ζ : S n, d2P i j x ζ.1 * φ ζ.1 ∂(sigma n))).smulRight
            (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) (ball (0 : E n) 1) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      have hclm := continuousOn_gradCLM_comp (s := ball (0 : E n) 1)
        (fun i => continuousOn_integral_d2P hn hφ i j)
      exact (ContinuousLinearMap.smulRightL ℝ (E n) (E n →L[ℝ] ℝ)).flip
        (EuclideanSpace.proj j : E n →L[ℝ] ℝ) |>.continuous.comp_continuousOn hclm
    exact hcont_rhs.congr fun x hx => (hdiff1 x hx).fderiv
  · intro x hx
    have hint : ∀ i : Fin n, Integrable (fun ζ : S n => d2P i i x ζ.1 * φ ζ.1) (sigma n) :=
      fun i =>
        (((continuousOn_d2P i i).comp_continuous (continuous_const.prodMk continuous_id)
          (fun ζ => ⟨hx, trivial⟩)).mul hφ_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp_rw [partialDeriv_partialDeriv_poissonInt hn hφ _ _ hx]
    rw [← integral_finsetSum Finset.univ (fun i _ => hint i)]
    have h0 : (fun ζ : S n => ∑ i : Fin n, d2P i i x ζ.1 * φ ζ.1) = fun _ => (0 : ℝ) := by
      ext ζ
      rw [← Finset.sum_mul, laplacian_poissonK ζ.2 (ne_of_mem_ball_sphere hx ζ.2), zero_mul]
    rw [h0, integral_zero]

/-! ### Section 4: `∫_{S^{n-1}} P(x, ζ) dσ(ζ) = 1` via radial symmetry and the radial harmonic ODE -/

lemma poissonInt_one_isometry {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) {x : E n} (hx : x ∈ ball (0 : E n) 1) :
    poissonInt (fun _ => (1 : ℝ)) (T x) = poissonInt (fun _ => (1 : ℝ)) x := by
  unfold poissonInt
  have hmp := measurePreserving_sphereEquiv T
  have hcomp : ∫ ζ : S n, poissonK (T x) (sphereEquiv T ζ).1 * 1 ∂(sigma n) =
      ∫ η : S n, poissonK (T x) η.1 * 1 ∂(sigma n) :=
    hmp.integral_comp' (g := fun η : S n => poissonK (T x) η.1 * 1)
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [sphereEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_one]
  exact poissonK_isometry T (ne_of_mem_ball_sphere hx ζ.2)

lemma poissonInt_one_eq_one {n : ℕ} (hn : 2 ≤ n) {x : E n} (hx : x ∈ ball (0 : E n) 1) :
    poissonInt (fun _ => (1 : ℝ)) x = 1 := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  let g : E n → ℝ := poissonInt (fun _ => (1 : ℝ))
  have hg_harm : IsHarmonicOnUnitBall g := isHarmonicOnUnitBall_poissonInt hn continuousOn_const
  let i0 : Fin n := ⟨0, by omega⟩
  let e0 : E n := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let f : ℝ → ℝ := fun r => g (r • e0)
  have hradial : ∀ y ∈ ball (0 : E n) 1, g y = f ‖y‖ := by
    intro y hy
    have hnorm : ‖y‖ = ‖‖y‖ • e0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), he0_norm, mul_one]
    let T := householderEquiv y (‖y‖ • e0) hnorm
    have hTy : T y = ‖y‖ • e0 := householderEquiv_apply y (‖y‖ • e0) hnorm
    have h1 := poissonInt_one_isometry T hy
    change g (T y) = g y at h1
    rw [hTy] at h1
    exact h1.symm
  have hf_diff : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (partialDeriv i0 g (r • e0)) r := by
    intro r hr
    have hmem : r • e0 ∈ ball (0 : E n) 1 := by
      rw [mem_ball_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨hr.1, hr.2⟩
    have hline : HasDerivAt (fun t : ℝ => t • e0) e0 r := by
      simpa using (hasDerivAt_id r).smul_const e0
    have hgf := (hg_harm.1.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by norm_num)
    exact hgf.hasFDerivAt.comp_hasDerivAt r hline
  have hf'_diff : ∀ r ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv f) (partialDeriv i0 (partialDeriv i0 g) (r • e0)) r := by
    intro r hr
    have hmem : r • e0 ∈ ball (0 : E n) 1 := by
      rw [mem_ball_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨hr.1, hr.2⟩
    have hline : HasDerivAt (fun t : ℝ => t • e0) e0 r := by
      simpa using (hasDerivAt_id r).smul_const e0
    have hcomp := (hasFDerivAt_partialDeriv_poissonInt hn (continuousOn_const (c := (1 : ℝ))) i0 hmem).comp_hasDerivAt r hline
    have heq_f : deriv f =ᶠ[𝓝 r] fun t => partialDeriv i0 g (t • e0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact (hf_diff t ht).deriv
    have hval : (gradCLM (fun i => ∫ ζ : S n, d2P i i0 (r • e0) ζ.1 * 1 ∂(sigma n))) e0 =
        partialDeriv i0 (partialDeriv i0 g) (r • e0) := by
      rw [gradCLM_single, partialDeriv_partialDeriv_poissonInt hn (continuousOn_const (c := (1 : ℝ))) i0 i0 hmem]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq heq_f
  have hf'_cont : ContinuousOn (deriv f) (Ioo (-1 : ℝ) 1) :=
    fun r hr => (hf'_diff r hr).continuousAt.continuousWithinAt
  -- For any `r ∈ (0, 1)` and `i ≠ i0`, `partialDeriv i (partialDeriv i g) (r • e0) = deriv f r / r`.
  have htrans : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i : Fin n, i ≠ i0 →
      partialDeriv i (partialDeriv i g) (r • e0) = deriv f r / r := by
    intro r hr i hi
    let ei : E n := EuclideanSpace.single i (1 : ℝ)
    have hmem_r : r • e0 ∈ ball (0 : E n) 1 := by
      rw [mem_ball_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hline_i : HasDerivAt (fun t : ℝ => r • e0 + t • ei) ei 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ei).const_add (r • e0)
    have hpd_at0 : HasDerivAt (fun t : ℝ => partialDeriv i g (r • e0 + t • ei))
        (partialDeriv i (partialDeriv i g) (r • e0)) 0 := by
      have hfd0 : HasFDerivAt (partialDeriv i g)
          (gradCLM (fun k => ∫ ζ : S n, d2P k i (r • e0) ζ.1 * 1 ∂(sigma n))) (r • e0 + (0 : ℝ) • ei) := by
        simpa only [zero_smul, add_zero] using
          hasFDerivAt_partialDeriv_poissonInt hn (continuousOn_const (c := (1 : ℝ))) i hmem_r
      have h1 := hfd0.comp_hasDerivAt 0 hline_i
      have hval : (gradCLM (fun k => ∫ ζ : S n, d2P k i (r • e0) ζ.1 * 1 ∂(sigma n))) ei =
          partialDeriv i (partialDeriv i g) (r • e0) := by
        rw [gradCLM_single, partialDeriv_partialDeriv_poissonInt hn (continuousOn_const (c := (1 : ℝ))) i i hmem_r]
      rw [hval] at h1
      exact h1
    -- Compute `partialDeriv i g (r • e0 + t • ei)` explicitly for small `t` via radiality `g y = f ‖y‖`
    have hδ : 0 < (1 - r) / 2 := by linarith [hr.2]
    have hform : ∀ t : ℝ, |t| < (1 - r) / 2 →
        partialDeriv i g (r • e0 + t • ei) =
          deriv f (Real.sqrt (r ^ 2 + t ^ 2)) * (t / Real.sqrt (r ^ 2 + t ^ 2)) := by
      intro t ht
      let y : E n := r • e0 + t • ei
      have hy_norm_sq : ‖y‖ ^ 2 = r ^ 2 + t ^ 2 := by
        rw [← sqNorm_eq]
        have hsum : ∑ k : Fin n, y k ^ 2 = y i0 ^ 2 + y i ^ 2 := by
          rw [← Finset.sum_subset (s₁ := {i0, i}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hi.symm]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [y, e0, ei, hk.1, hk.2]
        rw [hsum]
        simp [y, e0, ei, hi, hi.symm]
      have hy_norm : ‖y‖ = Real.sqrt (r ^ 2 + t ^ 2) := by
        rw [← hy_norm_sq, Real.sqrt_sq (norm_nonneg y)]
      have hy_pos : 0 < ‖y‖ := by
        rw [hy_norm]; exact Real.sqrt_pos.mpr (by nlinarith [hr.1, sq_nonneg t])
      have hy_lt1 : ‖y‖ < 1 := by
        have hlt : r ^ 2 + t ^ 2 < 1 := by
          have htsq : t ^ 2 ≤ ((1 - r) / 2) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
          have hpos_gap : 0 < (1 - r) * (3 + 5 * r) := mul_pos (by linarith [hr.2]) (by linarith [hr.1])
          nlinarith
        rw [hy_norm]
        exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
      have hy_ball : y ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr hy_lt1
      have hline_y : HasDerivAt (fun s : ℝ => y + s • ei) ei 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ei).const_add y
      have hLHS : HasDerivAt (fun s : ℝ => g (y + s • ei)) (partialDeriv i g y) 0 := by
        have hgf := (hg_harm.1.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)
        have hgf0 : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • ei) := by
          simpa only [zero_smul, add_zero] using hgf.hasFDerivAt
        exact hgf0.comp_hasDerivAt 0 hline_y
      have hnorm_s : HasDerivAt (fun s : ℝ => ‖y + s • ei‖) (t / ‖y‖) 0 := by
        have hsq_eq : ∀ s : ℝ, ‖y + s • ei‖ = Real.sqrt (r ^ 2 + (t + s) ^ 2) := by
          intro s
          have hsq : ‖y + s • ei‖ ^ 2 = r ^ 2 + (t + s) ^ 2 := by
            rw [← sqNorm_eq]
            have hsum : ∑ k : Fin n, (y + s • ei) k ^ 2 =
                (y + s • ei) i0 ^ 2 + (y + s • ei) i ^ 2 := by
              rw [← Finset.sum_subset (s₁ := {i0, i}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hi.symm]
              · intro k _ hk
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                simp [y, e0, ei, hk.1, hk.2]
            rw [hsum]
            simp [y, e0, ei, hi, hi.symm]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        simp_rw [hsq_eq]
        have hpoly : HasDerivAt (fun s : ℝ => r ^ 2 + (t + s) ^ 2) (2 * t) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).const_add t).pow 2
          simpa using h1.const_add (r ^ 2)
        have hrt := hpoly.sqrt (by nlinarith [hr.1, sq_nonneg t])
        convert hrt using 1
        rw [hy_norm]
        have hsqrt_ne : Real.sqrt (r ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hr.1, sq_nonneg t])).ne'
        field_simp [hsqrt_ne]
        ring
      have hf_at_y : HasDerivAt f (deriv f ‖y‖) ‖y‖ :=
        (hf_diff ‖y‖ ⟨by linarith [hy_pos], hy_lt1⟩).deriv ▸
          hf_diff ‖y‖ ⟨by linarith [hy_pos], hy_lt1⟩
      have hRHS_comp : HasDerivAt (fun s : ℝ => f ‖y + s • ei‖) (deriv f ‖y‖ * (t / ‖y‖)) 0 := by
        have hf0 : HasDerivAt f (deriv f ‖y‖) ‖y + (0 : ℝ) • ei‖ := by
          simpa only [zero_smul, add_zero] using hf_at_y
        exact hf0.comp 0 hnorm_s
      have hev : (fun s : ℝ => g (y + s • ei)) =ᶠ[𝓝 0] fun s => f ‖y + s • ei‖ := by
        have hcont_line : Continuous (fun s : ℝ => y + s • ei) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont_line.continuousAt.preimage_mem_nhds
          (by simpa using isOpen_ball.mem_nhds hy_ball)] with s hs
        exact hradial _ hs
      have hEq := hLHS.unique (hRHS_comp.congr_of_eventuallyEq hev)
      rwa [hy_norm] at hEq
    -- Differentiate the RHS at t = 0 via slope limit
    have hRHS_at0 : HasDerivAt (fun t : ℝ => partialDeriv i g (r • e0 + t • ei)) (deriv f r / r) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add]
      have hval0 : partialDeriv i g (r • e0 + (0 : ℝ) • ei) = 0 := by
        rw [hform 0 (by simpa using hδ)]; simp
      have hslope_eq : (fun t : ℝ => t⁻¹ • (partialDeriv i g (r • e0 + t • ei) -
            partialDeriv i g (r • e0 + (0 : ℝ) • ei))) =ᶠ[𝓝[≠] 0]
          fun t => deriv f (Real.sqrt (r ^ 2 + t ^ 2)) / Real.sqrt (r ^ 2 + t ^ 2) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
          self_mem_nhdsWithin] with t ht hne
        have ht_abs : |t| < (1 - r) / 2 := by simpa [Real.dist_eq] using ht
        rw [hform t ht_abs, hval0, sub_zero, smul_eq_mul]
        have ht_ne : t ≠ 0 := hne
        field_simp [ht_ne]
      refine Filter.Tendsto.congr' hslope_eq.symm ?_
      have hsq_tend : Tendsto (fun t : ℝ => Real.sqrt (r ^ 2 + t ^ 2)) (𝓝[≠] 0) (𝓝 r) := by
        have h1 : Tendsto (fun t : ℝ => Real.sqrt (r ^ 2 + t ^ 2)) (𝓝 0)
            (𝓝 (Real.sqrt (r ^ 2 + 0 ^ 2))) :=
          ((continuous_const.add (continuous_id.pow 2)).sqrt).continuousAt
        simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.1.le] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hf'_tend : Tendsto (fun t : ℝ => deriv f (Real.sqrt (r ^ 2 + t ^ 2)))
          (𝓝[≠] 0) (𝓝 (deriv f r)) :=
        (hf'_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2⟩)).tendsto.comp hsq_tend
      exact hf'_tend.div hsq_tend hr.1.ne'
    exact hpd_at0.unique hRHS_at0
  -- Radial harmonic ODE: `d/dr (r^(n-1) * deriv f r) = 0` on `(0, 1)`
  have hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (n - 1) * deriv f t) 0 r := by
    intro r hr
    have hmem : r • e0 ∈ ball (0 : E n) 1 := by
      rw [mem_ball_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hlap := hg_harm.2 (r • e0) hmem
    have hsum_split : (∑ i : Fin n, partialDeriv i (partialDeriv i g) (r • e0)) =
        partialDeriv i0 (partialDeriv i0 g) (r • e0) +
        ((n - 1 : ℕ) : ℝ) * (deriv f r / r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      congr 1
      have hconst : ∑ i ∈ Finset.univ.erase i0, partialDeriv i (partialDeriv i g) (r • e0) =
          ∑ _ ∈ Finset.univ.erase i0, (deriv f r / r) :=
        Finset.sum_congr rfl fun i hi => htrans r hr i (Finset.mem_erase.mp hi).1
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_split] at hlap
    have hpow_d : HasDerivAt (fun t : ℝ => t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) r := by
      have h1 := hasDerivAt_pow (n - 1) r
      rwa [show n - 1 - 1 = n - 2 by omega] at h1
    have hmul := hpow_d.mul (hf'_diff r ⟨by linarith [hr.1], hr.2⟩)
    have hr_pow : r ^ (n - 1) = r * r ^ (n - 2) := by
      rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega]
    have hne : r ≠ 0 := hr.1.ne'
    have hzero : ((n - 1 : ℕ) : ℝ) * r ^ (n - 2) * deriv f r +
        r ^ (n - 1) * partialDeriv i0 (partialDeriv i0 g) (r • e0) = 0 := by
      rw [hr_pow]
      have h2 : ((n - 1 : ℕ) : ℝ) * r ^ (n - 2) * deriv f r +
          r * r ^ (n - 2) * partialDeriv i0 (partialDeriv i0 g) (r • e0) =
          r * r ^ (n - 2) * (partialDeriv i0 (partialDeriv i0 g) (r • e0) +
            ((n - 1 : ℕ) : ℝ) * (deriv f r / r)) := by
        field_simp [hne]; ring
      rw [h2, hlap, mul_zero]
    rwa [hzero] at hmul
  -- Hence `r^(n-1) * deriv f r` is constant on `(0, 1)`, and since `n ≥ 2` and `deriv f` is
  -- continuous at `0`, that constant is `0`, so `deriv f r = 0` on `(0, 1)`!
  have hconst_ode : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (n - 1) * deriv f r = 0 := by
    intro r hr
    have hsame : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ (n - 1) * deriv f s = r ^ (n - 1) * deriv f r := by
      intro s hs
      let F : ℝ → ℝ := fun t => t ^ (n - 1) * deriv f t
      have hF_const : ∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 → a < b → F b = F a := by
        intro a b ha hb hab
        have hcont : ContinuousOn F (Icc a b) := fun t ht =>
          (hode t ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ F (Ioo a b) := fun t ht =>
          (hode t ⟨lt_trans ha.1 ht.1, lt_trans ht.2 hb.2⟩).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope F hab hcont hdiff
        have hc0 : deriv F c = 0 := (hode c ⟨lt_trans ha.1 hc.1, lt_trans hc.2 hb.2⟩).deriv
        rw [hc0] at hmv
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
        have := (div_eq_zero_iff.mp hmv.symm).resolve_right hne
        linarith
      rcases lt_trichotomy s r with hlt | rfl | hgt
      · exact (hF_const s r hs hr hlt).symm
      · rfl
      · exact hF_const r s hr hs hgt
    have htend0 : Tendsto (fun s : ℝ => s ^ (n - 1) * deriv f s) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s ^ (n - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (n - 1))) :=
        (continuous_pow (n - 1)).continuousAt
      rw [zero_pow (by omega : n - 1 ≠ 0)] at h1
      have h2 : Tendsto (deriv f) (𝓝 0) (𝓝 (deriv f 0)) :=
        hf'_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
      simpa using (h1.mul h2).mono_left nhdsWithin_le_nhds
    have htendC : Tendsto (fun s : ℝ => s ^ (n - 1) * deriv f s) (𝓝[>] 0)
        (𝓝 (r ^ (n - 1) * deriv f r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (hsame s hs).symm
    exact tendsto_nhds_unique htendC htend0
  have hf'_zero : ∀ r ∈ Ioo (0 : ℝ) 1, deriv f r = 0 := fun r hr =>
    (mul_eq_zero.mp (hconst_ode r hr)).resolve_left (pow_pos hr.1 (n - 1)).ne'
  -- So `f` is constant on `[0, 1)`, hence `f r = f 0 = g 0 = 1`!
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul, g, poissonInt]
    have h1 : (fun ζ : S n => poissonK (0 : E n) ζ.1 * 1) = fun _ => (1 : ℝ) := by
      ext ζ; rw [poissonK_zero ζ.2, mul_one]
    rw [h1, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real]
  have hf_eq1 : ∀ r ∈ Ico (0 : ℝ) 1, f r = 1 := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact hf0
    · have hcont_Icc : ContinuousOn f (Icc 0 r) :=
        fun t ht => (hf_diff t ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩).continuousAt.continuousWithinAt
      have hderiv_Ioo : ∀ t ∈ Ioo 0 r, deriv f t = 0 :=
        fun t ht => hf'_zero t ⟨ht.1, lt_trans ht.2 hr.2⟩
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hr_pos hcont_Icc
        (fun t ht => (hf_diff t ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩).differentiableAt.differentiableWithinAt)
      rw [hderiv_Ioo c hc] at hmv
      have hzero : f r - f 0 = 0 := (div_eq_zero_iff.mp hmv.symm).resolve_right (by linarith)
      linarith
  change g x = 1
  rw [hradial x hx]
  exact hf_eq1 ‖x‖ ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩

/-! ### Section 5: Boundary continuity of `poissonInt` and Maximum Principle (`h = poissonInt φ`) -/

/-- Extended Poisson integral equal to `φ` on `∂B_1`. -/
def poissonExt {n : ℕ} (φ : E n → ℝ) (x : E n) : ℝ :=
  if ‖x‖ < 1 then poissonInt φ x else φ x

lemma continuousOn_poissonExt {n : ℕ} (hn : 2 ≤ n) {φ : E n → ℝ}
    (hφ : ContinuousOn φ (S n)) :
    ContinuousOn (poissonExt φ) (closedBall (0 : E n) 1) := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  have hφ_cont : Continuous (fun ζ : S n => φ ζ.1) :=
    hφ.comp_continuous continuous_subtype_val fun ζ => ζ.2
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : (⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp [S]⟩ : S n) ∈ Set.univ := trivial
    exact le_trans (norm_nonneg _) (hM _ h0)
  intro x₀ hx₀
  rw [mem_closedBall_zero_iff] at hx₀
  rcases lt_or_eq_of_le hx₀ with hlt | heq
  · -- Interior point `‖x₀‖ < 1`: `poissonExt φ =ᶠ[𝓝 x₀] poissonInt φ`, which is `C²` hence continuous
    have hball : x₀ ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr hlt
    have hca : ContinuousAt (poissonInt φ) x₀ :=
      ((isHarmonicOnUnitBall_poissonInt hn hφ).1.continuousOn).continuousAt (isOpen_ball.mem_nhds hball)
    have hev : poissonExt φ =ᶠ[𝓝 x₀] poissonInt φ := by
      filter_upwards [isOpen_ball.mem_nhds hball] with x hx
      simp [poissonExt, mem_ball_zero_iff.mp hx]
    exact (hca.congr hev.symm).continuousWithinAt
  · -- Boundary point `x₀ ∈ S n`: approximate identity proof!
    have hx₀_S : x₀ ∈ S n := mem_sphere_zero_iff_norm.mpr heq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hφ_at := Metric.continuousWithinAt_iff.mp (hφ x₀ hx₀_S) (ε / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hφ_at
    -- Choose `η ≤ δ/2` small enough that `(1 - (1 - η)^2) * (2M) / (δ/2)^n < ε/2`,
    -- or directly `2 * η * (2M) / (δ/2)^n < ε/2` since `1 - ‖x‖^2 ≤ 2 * (1 - ‖x‖) ≤ 2 * ‖x - x₀‖`!
    let A : ℝ := 4 * (M + 1) / (δ / 2) ^ n
    have hA_pos : 0 < A := by positivity
    let η : ℝ := min (δ / 2) (ε / (2 * A))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη_pos, fun x hx_cl hx_dist => ?_⟩
    rw [mem_closedBall_zero_iff] at hx_cl
    have hval0 : poissonExt φ x₀ = φ x₀ := by simp [poissonExt, heq]
    rw [hval0]
    by_cases hxin : ‖x‖ < 1
    · simp only [poissonExt, hxin, ↓reduceIte]
      have hx_ball : x ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr hxin
      have h1_int : ∫ ζ : S n, poissonK x ζ.1 ∂(sigma n) = 1 := by
        simpa [poissonInt] using poissonInt_one_eq_one hn hx_ball
      have hP_int : Integrable (fun ζ : S n => poissonK x ζ.1) (sigma n) :=
        ((continuousOn_poissonK.comp_continuous (continuous_const.prodMk continuous_id)
          (fun ζ => ⟨hx_ball, trivial⟩))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hPφ_int : Integrable (fun ζ : S n => poissonK x ζ.1 * φ ζ.1) (sigma n) :=
        (((continuousOn_poissonK.comp_continuous (continuous_const.prodMk continuous_id)
          (fun ζ => ⟨hx_ball, trivial⟩))).mul hφ_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hdiff_eq : poissonInt φ x - φ x₀ =
          ∫ ζ : S n, poissonK x ζ.1 * (φ ζ.1 - φ x₀) ∂(sigma n) := by
        unfold poissonInt
        have hsub := integral_sub hPφ_int (hP_int.mul_const (φ x₀))
        rw [integral_mul_const, h1_int, one_mul] at hsub
        rw [← hsub]
        refine integral_congr_ae (Eventually.of_forall fun ζ => by ring)
      rw [Real.dist_eq, hdiff_eq]
      -- Pointwise bound: `|P(x, ζ) * (φ ζ - φ x₀)| ≤ (ε/2) * P(x, ζ) + A * ‖x - x₀‖`
      have hpt : ∀ ζ : S n,
          ‖poissonK x ζ.1 * (φ ζ.1 - φ x₀)‖ ≤ (ε / 2) * poissonK x ζ.1 + A * ‖x - x₀‖ := by
        intro ζ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonK_nonneg hx_ball ζ.2)]
        by_cases hnear : dist ζ.1 x₀ < δ
        · have hφ_le : |φ ζ.1 - φ x₀| ≤ ε / 2 := (Real.dist_eq _ _ ▸ hδ ζ.2 hnear).le
          have h1 : poissonK x ζ.1 * |φ ζ.1 - φ x₀| ≤ poissonK x ζ.1 * (ε / 2) :=
            mul_le_mul_of_nonneg_left hφ_le (poissonK_nonneg hx_ball ζ.2)
          have h2 : 0 ≤ A * ‖x - x₀‖ := mul_nonneg hA_pos.le (norm_nonneg _)
          linarith
        · push Not at hnear
          have hfar_x : δ / 2 ≤ ‖x - ζ.1‖ := by
            have h1 : δ ≤ ‖ζ.1 - x₀‖ := by simpa [dist_eq_norm] using hnear
            have h2 : ‖x - x₀‖ < δ / 2 := lt_of_lt_of_le (dist_eq_norm x x₀ ▸ hx_dist) (min_le_left _ _)
            have htri : ‖ζ.1 - x₀‖ ≤ ‖x - ζ.1‖ + ‖x - x₀‖ := by
              calc ‖ζ.1 - x₀‖ = ‖(ζ.1 - x) + (x - x₀)‖ := by abel_nf
                _ ≤ ‖ζ.1 - x‖ + ‖x - x₀‖ := norm_add_le _ _
                _ = ‖x - ζ.1‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
            linarith
          have h1x : 1 - ‖x‖ ^ 2 ≤ 2 * ‖x - x₀‖ := by
            have hsub : 1 - ‖x‖ ≤ ‖x - x₀‖ := dist_ge_one_sub_norm hx₀_S
            nlinarith [norm_nonneg x]
          have hP_le : poissonK x ζ.1 ≤ 2 * ‖x - x₀‖ / (δ / 2) ^ n := by
            rw [poissonK_eq_div (ne_of_mem_ball_sphere hx_ball ζ.2)]
            calc (1 - ‖x‖ ^ 2) / ‖x - ζ.1‖ ^ n
                ≤ (2 * ‖x - x₀‖) / ‖x - ζ.1‖ ^ n :=
                  div_le_div_of_nonneg_right h1x (pow_nonneg (norm_nonneg _) n)
              _ ≤ (2 * ‖x - x₀‖) / (δ / 2) ^ n := by
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hfar_x n)
          have hφ_bd : |φ ζ.1 - φ x₀| ≤ 2 * (M + 1) := by
            have h1 : |φ ζ.1| ≤ M := by simpa [Real.norm_eq_abs] using hM ζ trivial
            have h2 : |φ x₀| ≤ M := by simpa [Real.norm_eq_abs] using hM ⟨x₀, hx₀_S⟩ trivial
            calc |φ ζ.1 - φ x₀| ≤ |φ ζ.1| + |φ x₀| := abs_sub _ _
              _ ≤ M + M := add_le_add h1 h2
              _ ≤ 2 * (M + 1) := by linarith
          have hprod : poissonK x ζ.1 * |φ ζ.1 - φ x₀| ≤ A * ‖x - x₀‖ := by
            calc poissonK x ζ.1 * |φ ζ.1 - φ x₀|
                ≤ (2 * ‖x - x₀‖ / (δ / 2) ^ n) * (2 * (M + 1)) :=
                  mul_le_mul hP_le hφ_bd (abs_nonneg _) (by positivity)
              _ = A * ‖x - x₀‖ := by simp only [A]; ring
          have h3 : 0 ≤ (ε / 2) * poissonK x ζ.1 :=
            mul_nonneg (by positivity) (poissonK_nonneg hx_ball ζ.2)
          linarith
      have hbd_int : Integrable (fun ζ : S n => (ε / 2) * poissonK x ζ.1 + A * ‖x - x₀‖) (sigma n) :=
        (hP_int.const_mul (ε / 2)).add (integrable_const _)
      calc |∫ ζ : S n, poissonK x ζ.1 * (φ ζ.1 - φ x₀) ∂(sigma n)|
          ≤ ∫ ζ : S n, ‖poissonK x ζ.1 * (φ ζ.1 - φ x₀)‖ ∂(sigma n) := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm (fun ζ : S n => poissonK x ζ.1 * (φ ζ.1 - φ x₀))
        _ ≤ ∫ ζ : S n, ((ε / 2) * poissonK x ζ.1 + A * ‖x - x₀‖) ∂(sigma n) :=
            integral_mono ((hPφ_int.sub (hP_int.mul_const (φ x₀))).congr
              (Eventually.of_forall fun ζ => by dsimp only [Pi.sub_apply]; ring)).norm hbd_int hpt
        _ = (ε / 2) * (∫ ζ : S n, poissonK x ζ.1 ∂(sigma n)) + A * ‖x - x₀‖ := by
            rw [integral_add (hP_int.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, smul_eq_mul]
            simp [Measure.real]
        _ = ε / 2 + A * ‖x - x₀‖ := by rw [h1_int, mul_one]
        _ < ε := by
            have hlt_η : ‖x - x₀‖ < ε / (2 * A) :=
              lt_of_lt_of_le (dist_eq_norm x x₀ ▸ hx_dist) (min_le_right _ _)
            have hA_mul : A * ‖x - x₀‖ < ε / 2 := by
              have := mul_lt_mul_of_pos_left hlt_η hA_pos
              field_simp [hA_pos.ne'] at this ⊢
              linarith
            linarith
    · -- Boundary point `‖x‖ = 1`
      simp only [poissonExt, hxin, ↓reduceIte]
      have hx_S : x ∈ S n := mem_sphere_zero_iff_norm.mpr (le_antisymm hx_cl (not_lt.mp hxin))
      have hlt_δ : dist x x₀ < δ := lt_of_lt_of_le hx_dist (le_trans (min_le_left _ _) (by linarith))
      exact lt_trans (hδ hx_S hlt_δ) (by linarith)

/-- Classical second-derivative test in 1D: if `f` has a local max at `0`, is `C²` near `0`,
then its second derivative at `0` is `≤ 0`. -/
lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {d2 : ℝ}
    (hmax : IsLocalMax f 0)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t)
    (hd2 : HasDerivAt (deriv f) d2 0) : d2 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv f 0 = 0 := hmax.hasDerivAt_eq_zero hd1.self_of_nhds
  -- Since `(deriv f t - 0) / t → d2 > 0`, for small `t > 0`, `deriv f t > 0`, contradicting `f t ≤ f 0`!
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd2
  rw [hd0] at hslope
  have hpos_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * deriv f t := by
    have := hslope.eventually (Ioi_mem_nhds hpos)
    filter_upwards [this] with t ht
    simpa [smul_eq_mul, sub_zero] using ht
  have hmax_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hmax
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hd1.and hmax_ev)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hpos_ev
  let b : ℝ := min δ δ₂ / 2
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < δ := by dsimp only [b]; linarith [min_le_left δ δ₂]
  have hb_lt2 : b < δ₂ := by dsimp only [b]; linarith [min_le_right δ δ₂]
  have hcont : ContinuousOn f (Icc 0 b) := fun t ht =>
    ((hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])).1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 b) := fun t ht =>
    ((hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; linarith [ht.2])).1).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hb_pos hcont hdiff
  have hc_pos : 0 < c := hc.1
  have hderiv_c_pos : 0 < deriv f c := by
    have h1 := hδ₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; linarith [hc.2]) hc_pos.ne'
    have h2 : 0 < c⁻¹ := inv_pos.mpr hc_pos
    nlinarith
  have hfb : f b ≤ f 0 :=
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hb_pos]; linarith)).2
  have hslope_le : (f b - f 0) / (b - 0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Classical maximum principle on `B_1`: any harmonic function `d` on `B_1` continuous on
`closedBall 0 1` and vanishing on `S^{n-1}` is identically zero on `B_1`. -/
lemma harmonic_eq_zero_of_zero_on_sphere {n : ℕ} (hn : 2 ≤ n) {d : E n → ℝ}
    (hd_harm : IsHarmonicOnUnitBall d) (hd_cont : ContinuousOn d (closedBall (0 : E n) 1))
    (hd_bd : ∀ ζ ∈ S n, d ζ = 0) :
    ∀ x ∈ ball (0 : E n) 1, d x = 0 := by
  have hle : ∀ (u : E n → ℝ), IsHarmonicOnUnitBall u →
      ContinuousOn u (closedBall (0 : E n) 1) → (∀ ζ ∈ S n, u ζ = 0) →
      ∀ x ∈ ball (0 : E n) 1, u x ≤ 0 := by
    intro u hu_harm hu_cont hu_bd x hx
    by_contra hgt
    push Not at hgt
    set ε : ℝ := u x / 2
    have hε_pos : 0 < ε := by positivity
    let w : E n → ℝ := fun y => u y + ε * ∑ k : Fin n, y k ^ 2
    have hw_cont : ContinuousOn w (closedBall (0 : E n) 1) :=
      hu_cont.add (continuousOn_const.mul (continuous_finsetSum _ fun k _ =>
        ((EuclideanSpace.proj k).continuous).pow 2).continuousOn)
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := (isCompact_closedBall (0 : E n) 1).exists_isMaxOn
      ⟨x, ball_subset_closedBall hx⟩ hw_cont
    have hx₀_ball : x₀ ∈ ball (0 : E n) 1 := by
      rw [mem_closedBall_zero_iff] at hx₀_cl
      rw [mem_ball_zero_iff]
      rcases lt_or_eq_of_le hx₀_cl with hlt | heq
      · exact hlt
      · exfalso
        have hS : x₀ ∈ S n := mem_sphere_zero_iff_norm.mpr heq
        have hw_x₀ : w x₀ = ε := by
          simp only [w, hu_bd x₀ hS, sqNorm_eq, heq, one_pow, mul_one, zero_add]
        have hw_x : w x ≤ w x₀ := hx₀_max (ball_subset_closedBall hx)
        have hsum_nn : 0 ≤ ∑ k : Fin n, x k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hux_le_wx : u x ≤ w x := by
          change u x ≤ u x + ε * ∑ k : Fin n, x k ^ 2
          linarith [mul_nonneg hε_pos.le hsum_nn]
        have hε_eq : ε = u x / 2 := rfl
        linarith
    -- At interior max `x₀ ∈ ball 0 1`, `∂_i^2 w (x₀) ≤ 0` for all `i`, contradicting `Δw(x₀) = 2nε > 0`!
    have hpd2_le : ∀ i : Fin n, partialDeriv i (partialDeriv i u) x₀ + 2 * ε ≤ 0 := by
      intro i
      let ei : E n := EuclideanSpace.single i (1 : ℝ)
      let φ : ℝ → ℝ := fun t => w (x₀ + t • ei)
      have hline : Continuous (fun t : ℝ => x₀ + t • ei) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmax0 : IsLocalMax φ 0 := by
        have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • ei ∈ ball (0 : E n) 1 :=
          hline.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hx₀_ball)
        filter_upwards [hnhds] with t ht
        simpa [φ] using hx₀_max (ball_subset_closedBall ht)
      have hderiv_all : ∀ᶠ t in 𝓝 (0 : ℝ),
          HasDerivAt φ (partialDeriv i u (x₀ + t • ei) + 2 * ε * (x₀ i + t)) t := by
        filter_upwards [hline.continuousAt.preimage_mem_nhds
          (by simpa using isOpen_ball.mem_nhds hx₀_ball)] with t ht
        have hl : HasDerivAt (fun s : ℝ => x₀ + s • ei) ei t := by
          simpa using ((hasDerivAt_id t).smul_const ei).const_add x₀
        have hu_d : HasDerivAt (fun s : ℝ => u (x₀ + s • ei)) (partialDeriv i u (x₀ + t • ei)) t :=
          ((hu_harm.1.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl
        have hsq_d : HasDerivAt (fun s : ℝ => ε * ∑ k : Fin n, (x₀ + s • ei) k ^ 2)
            (2 * ε * (x₀ i + t)) t := by
          have h1 := ((hasFDerivAt_sqNorm (x₀ + t • ei)).comp_hasDerivAt t hl).const_mul ε
          have heq : ε * gradCLM (fun k => 2 * (x₀ + t • ei) k) ei = 2 * ε * (x₀ i + t) := by
            rw [gradCLM_single]
            simp [ei]; ring
          rwa [heq] at h1
        exact hu_d.add hsq_d
      have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (deriv φ t) t :=
        hderiv_all.mono fun t ht => ht.deriv ▸ ht
      have hd2 : HasDerivAt (deriv φ) (partialDeriv i (partialDeriv i u) x₀ + 2 * ε) 0 := by
        have hev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t => partialDeriv i u (x₀ + t • ei) + 2 * ε * (x₀ i + t) :=
          hderiv_all.mono fun t ht => ht.deriv
        have hl0 : HasDerivAt (fun s : ℝ => x₀ + s • ei) ei 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ei).const_add x₀
        have hu_cd1 : ContDiffAt ℝ 1 (partialDeriv i u) x₀ := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x₀ :=
            (hu_harm.1.contDiffAt (isOpen_ball.mem_nhds hx₀_ball)).fderiv_right (by norm_num)
          exact (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.contDiffAt.comp x₀ hcd1
        have h1 : HasDerivAt (fun t : ℝ => partialDeriv i u (x₀ + t • ei))
            (partialDeriv i (partialDeriv i u) x₀) 0 := by
          have hfd0 : HasFDerivAt (partialDeriv i u) (fderiv ℝ (partialDeriv i u) x₀) (x₀ + (0 : ℝ) • ei) := by
            simpa only [zero_smul, add_zero] using (hu_cd1.differentiableAt one_ne_zero).hasFDerivAt
          exact hfd0.comp_hasDerivAt 0 hl0
        have h2 : HasDerivAt (fun t : ℝ => 2 * ε * (x₀ i + t)) (2 * ε) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x₀ i)).const_mul (2 * ε)
        exact (h1.add h2).congr_of_eventuallyEq hev
      exact second_deriv_nonpos_of_isLocalMax hmax0 hd1 hd2
    have hsum_le : ∑ i : Fin n, (partialDeriv i (partialDeriv i u) x₀ + 2 * ε) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hpd2_le i
    rw [Finset.sum_add_distrib, hu_harm.2 x₀ hx₀_ball, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hpos_n : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  intro x hx
  have h1 := hle d hd_harm hd_cont hd_bd x hx
  have hneg_harm : IsHarmonicOnUnitBall (-d) := by
    refine ⟨hd_harm.1.neg, fun y hy => ?_⟩
    have hpd1 : ∀ i : Fin n, partialDeriv i (-d) =ᶠ[𝓝 y] fun z => -(partialDeriv i d z) := by
      intro i
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      unfold partialDeriv
      rw [fderiv_neg, neg_apply]
    have hpd2 : ∀ i : Fin n, partialDeriv i (partialDeriv i (-d)) y =
        -partialDeriv i (partialDeriv i d) y := by
      intro i
      change fderiv ℝ (partialDeriv i (-d)) y (EuclideanSpace.single i (1 : ℝ)) =
        -(fderiv ℝ (partialDeriv i d) y (EuclideanSpace.single i (1 : ℝ)))
      rw [(hpd1 i).fderiv_eq, fderiv_fun_neg, neg_apply]
    simp_rw [hpd2, Finset.sum_neg_distrib, hd_harm.2 y hy, neg_zero]
  have h2 := hle (-d) hneg_harm hd_cont.neg (fun ζ hζ => by simp [hd_bd ζ hζ]) x hx
  simp only [Pi.neg_apply, neg_nonpos] at h2
  linarith

lemma harmonic_eq_poissonInt {n : ℕ} (hn : 2 ≤ n) {h φ : E n → ℝ}
    (hh_harm : IsHarmonicOnUnitBall h) (hh_cont : ContinuousOn h (closedBall (0 : E n) 1))
    (hφ_cont : ContinuousOn φ (S n)) (hbd : ∀ ζ ∈ S n, h ζ = φ ζ) :
    ∀ x ∈ ball (0 : E n) 1, h x = poissonInt φ x := by
  let d : E n → ℝ := fun x => h x - poissonExt φ x
  have hd_eq : ∀ x ∈ ball (0 : E n) 1, d x = h x - poissonInt φ x := fun x hx => by
    simp [d, poissonExt, mem_ball_zero_iff.mp hx]
  have hd_harm : IsHarmonicOnUnitBall d := by
    have hp := isHarmonicOnUnitBall_poissonInt hn hφ_cont
    have hsub_harm : IsHarmonicOnUnitBall (fun x => h x - poissonInt φ x) := by
      refine ⟨hh_harm.1.sub hp.1, fun x hx => ?_⟩
      have hpd1 : ∀ i : Fin n, partialDeriv i (fun z => h z - poissonInt φ z) =ᶠ[𝓝 x]
          fun z => partialDeriv i h z - partialDeriv i (poissonInt φ) z := by
        intro i
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        unfold partialDeriv
        have hd_h := (hh_harm.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
        have hd_p := (hp.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
        rw [fderiv_fun_sub hd_h hd_p, sub_apply]
      have hpd2 : ∀ i : Fin n,
          partialDeriv i (partialDeriv i (fun z => h z - poissonInt φ z)) x =
            partialDeriv i (partialDeriv i h) x - partialDeriv i (partialDeriv i (poissonInt φ)) x := by
        intro i
        change fderiv ℝ (partialDeriv i (fun z => h z - poissonInt φ z)) x (EuclideanSpace.single i (1 : ℝ)) =
          fderiv ℝ (partialDeriv i h) x (EuclideanSpace.single i (1 : ℝ)) -
          fderiv ℝ (partialDeriv i (poissonInt φ)) x (EuclideanSpace.single i (1 : ℝ))
        rw [(hpd1 i).fderiv_eq]
        have h1 : DifferentiableAt ℝ (partialDeriv i h) x := by
          have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ h) x :=
            (hh_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
            hcd1).differentiableAt one_ne_zero
        have h2 : DifferentiableAt ℝ (partialDeriv i (poissonInt φ)) x :=
          (hasFDerivAt_partialDeriv_poissonInt hn hφ_cont i hx).differentiableAt
        rw [fderiv_fun_sub h1 h2, sub_apply]
      simp_rw [hpd2, Finset.sum_sub_distrib, hh_harm.2 x hx, hp.2 x hx, sub_self]
    refine ⟨hsub_harm.1.congr hd_eq, fun x hx => ?_⟩
    have hev : d =ᶠ[𝓝 x] fun z => h z - poissonInt φ z :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hd_eq
    have hpd1 : ∀ i, partialDeriv i d =ᶠ[𝓝 x] partialDeriv i (fun z => h z - poissonInt φ z) := by
      intro i
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hevz : d =ᶠ[𝓝 z] fun w => h w - poissonInt φ w :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd_eq
      unfold partialDeriv; rw [hevz.fderiv_eq]
    have hpd2 : ∀ i, partialDeriv i (partialDeriv i d) x =
        partialDeriv i (partialDeriv i (fun z => h z - poissonInt φ z)) x := by
      intro i
      change fderiv ℝ (partialDeriv i d) x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (partialDeriv i (fun z => h z - poissonInt φ z)) x (EuclideanSpace.single i (1 : ℝ))
      rw [(hpd1 i).fderiv_eq]
    simp_rw [hpd2]
    exact hsub_harm.2 x hx
  have hd_cont : ContinuousOn d (closedBall (0 : E n) 1) :=
    hh_cont.sub (continuousOn_poissonExt hn hφ_cont)
  have hd_bd : ∀ ζ ∈ S n, d ζ = 0 := fun ζ hζ => by
    simp [d, poissonExt, mem_sphere_zero_iff_norm.mp hζ, hbd ζ hζ]
  intro x hx
  have h0 := harmonic_eq_zero_of_zero_on_sphere hn hd_harm hd_cont hd_bd x hx
  rw [hd_eq x hx] at h0
  linarith

/-! ### Section 6: Tangent affine subtraction and boundary decay `(1 - r²) ∂_i ∂_j h(r ξ₀) → 0` -/

lemma partialDeriv_affine_zero {n : ℕ} (c : ℝ) (L : E n →L[ℝ] ℝ) (ξ₀ : E n) (i j : Fin n) (x : E n) :
    partialDeriv i (partialDeriv j (fun y => c + L (y - ξ₀))) x = 0 := by
  have hpd1 : partialDeriv j (fun y => c + L (y - ξ₀)) =
      fun _ => L (EuclideanSpace.single j (1 : ℝ)) := by
    ext y
    have h : HasFDerivAt (fun z => c + L (z - ξ₀)) L y := by
      have h1 := L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const ξ₀)
      simpa using h1.const_add c
    unfold partialDeriv
    rw [h.fderiv]
  rw [hpd1]
  unfold partialDeriv
  rw [fderiv_const_apply]
  simp

theorem boundary_decay_second_deriv {n : ℕ} (hn : 2 ≤ n)
    {h φ : E n → ℝ} {ξ₀ : E n} (i j : Fin n)
    (hh_harm : IsHarmonicOnUnitBall h)
    (hh_cont : ContinuousOn h (closedBall (0 : E n) 1))
    (hφ_c1 : IsC1OnUnitSphere φ)
    (hbd : ∀ ζ ∈ S n, h ζ = φ ζ)
    (hξ₀ : ξ₀ ∈ S n) :
    Tendsto (fun r : ℝ => (1 - r ^ 2) * partialDeriv i (partialDeriv j h) (r • ξ₀))
      (𝓝[<] 1) (𝓝 0) := by
  have : IsProbabilityMeasure (sigma n) := isProbabilityMeasure_sigma hn
  obtain ⟨U, hU_open, hS_sub, hφ_cd1⟩ := hφ_c1
  have hφ_cont : ContinuousOn φ (S n) := hφ_cd1.continuousOn.mono hS_sub
  -- Tangent affine function `A(x) = φ(ξ₀) + dφ_{ξ₀}(x - ξ₀)`
  let L : E n →L[ℝ] ℝ := fderiv ℝ φ ξ₀
  have hφ_fderiv : HasFDerivAt φ L ξ₀ :=
    ((hφ_cd1.contDiffAt (hU_open.mem_nhds (hS_sub hξ₀))).differentiableAt one_ne_zero).hasFDerivAt
  let A : E n → ℝ := fun y => φ ξ₀ + L (y - ξ₀)
  have hA_cd2 : ContDiffOn ℝ 2 A (ball (0 : E n) 1) :=
    (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
  have hA_harm : IsHarmonicOnUnitBall A := by
    refine ⟨hA_cd2, fun x _ => ?_⟩
    dsimp only [A]
    simp_rw [partialDeriv_affine_zero (φ ξ₀) L ξ₀]
    simp
  have hA_cont : Continuous A := continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
  -- Set `u = h - A` and `ψ = φ - A`; then `u = poissonInt ψ` on `B_1` and `D² h = D² u`
  let u : E n → ℝ := fun y => h y - A y
  let ψ : E n → ℝ := fun y => φ y - A y
  have hψ_cont : ContinuousOn ψ (S n) := hφ_cont.sub hA_cont.continuousOn
  have hu_harm : IsHarmonicOnUnitBall u := by
    refine ⟨hh_harm.1.sub hA_harm.1, fun x hx => ?_⟩
    have hpd1 : ∀ k : Fin n, partialDeriv k u =ᶠ[𝓝 x]
        fun z => partialDeriv k h z - partialDeriv k A z := by
      intro k
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      unfold partialDeriv
      have hd1 := (hh_harm.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
      have hd2 := (hA_harm.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
      rw [fderiv_fun_sub hd1 hd2, sub_apply]
    have hpd2 : ∀ k : Fin n, partialDeriv k (partialDeriv k u) x =
        partialDeriv k (partialDeriv k h) x - partialDeriv k (partialDeriv k A) x := by
      intro k
      change fderiv ℝ (partialDeriv k u) x (EuclideanSpace.single k (1 : ℝ)) =
        fderiv ℝ (partialDeriv k h) x (EuclideanSpace.single k (1 : ℝ)) -
        fderiv ℝ (partialDeriv k A) x (EuclideanSpace.single k (1 : ℝ))
      rw [(hpd1 k).fderiv_eq]
      have h1 : DifferentiableAt ℝ (partialDeriv k h) x := by
        have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ h) x :=
          (hh_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
          hcd1).differentiableAt one_ne_zero
      have h2 : DifferentiableAt ℝ (partialDeriv k A) x := by
        have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ A) x :=
          (hA_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
          hcd1).differentiableAt one_ne_zero
      rw [fderiv_fun_sub h1 h2, sub_apply]
    simp_rw [hpd2, Finset.sum_sub_distrib, hh_harm.2 x hx, hA_harm.2 x hx, sub_self]
  have hu_eq_P : ∀ x ∈ ball (0 : E n) 1, u x = poissonInt ψ x :=
    harmonic_eq_poissonInt hn hu_harm (hh_cont.sub hA_cont.continuousOn) hψ_cont
      (fun ζ hζ => by simp [u, ψ, hbd ζ hζ])
  -- Hence for all `x ∈ ball 0 1`, `∂_i ∂_j h(x) = ∫ d2P i j x ζ * ψ ζ dσ`
  have hd2_eq : ∀ x ∈ ball (0 : E n) 1,
      partialDeriv i (partialDeriv j h) x = ∫ ζ : S n, d2P i j x ζ.1 * ψ ζ.1 ∂(sigma n) := by
    intro x hx
    have hu_ev : u =ᶠ[𝓝 x] poissonInt ψ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hu_eq_P
    have hpd1_u : partialDeriv j u =ᶠ[𝓝 x] partialDeriv j (poissonInt ψ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hevz : u =ᶠ[𝓝 z] poissonInt ψ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hu_eq_P
      unfold partialDeriv
      rw [hevz.fderiv_eq]
    have hpd1_h : partialDeriv j h =ᶠ[𝓝 x] fun z => partialDeriv j u z + partialDeriv j A z := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      unfold partialDeriv
      have hd1 := (hu_harm.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
      have hd2 := (hA_harm.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
      have hheq : h = fun w => u w + A w := by ext w; simp [u]
      rw [hheq, fderiv_fun_add hd1 hd2, add_apply]
    have hpd2_h : partialDeriv i (partialDeriv j h) x =
        partialDeriv i (partialDeriv j u) x + partialDeriv i (partialDeriv j A) x := by
      change fderiv ℝ (partialDeriv j h) x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (partialDeriv j u) x (EuclideanSpace.single i (1 : ℝ)) +
        fderiv ℝ (partialDeriv j A) x (EuclideanSpace.single i (1 : ℝ))
      rw [hpd1_h.fderiv_eq]
      have h1 : DifferentiableAt ℝ (partialDeriv j u) x :=
        (hasFDerivAt_partialDeriv_poissonInt hn hψ_cont j hx).differentiableAt.congr_of_eventuallyEq hpd1_u
      have h2 : DifferentiableAt ℝ (partialDeriv j A) x := by
        have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ A) x :=
          (hA_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp x
          hcd1).differentiableAt one_ne_zero
      rw [fderiv_fun_add h1 h2, add_apply]
    rw [hpd2_h, partialDeriv_affine_zero, add_zero]
    have hpd2_u : partialDeriv i (partialDeriv j u) x =
        partialDeriv i (partialDeriv j (poissonInt ψ)) x := by
      change fderiv ℝ (partialDeriv j u) x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (partialDeriv j (poissonInt ψ)) x (EuclideanSpace.single i (1 : ℝ))
      rw [hpd1_u.fderiv_eq]
    rw [hpd2_u, partialDeriv_partialDeriv_poissonInt hn hψ_cont i j hx]
  -- Bound `|ψ|` globally on `S n`
  have hψ_cont_S : Continuous (fun ζ : S n => ψ ζ.1) :=
    hψ_cont.comp_continuous continuous_subtype_val fun ζ => ζ.2
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont_S.continuousOn
  have hM_nn : 0 ≤ M := by
    exact le_trans (norm_nonneg _) (hM ⟨ξ₀, hξ₀⟩ trivial)
  -- `ε`-`δ` limit as `r → 1⁻`
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := d2PConst n
  have hC_pos : 0 < C := d2PConst_pos n
  -- By Fréchet differentiability of `φ` at `ξ₀`, `|ψ ζ| ≤ (ε / (4 C)) * ‖ζ - ξ₀‖` for `‖ζ - ξ₀‖ < η`
  have ho := hφ_fderiv.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  have hev_η := ho (show 0 < ε / (4 * C) by positivity)
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev_η
  -- Choose `r` close to `1⁻`: `r ∈ (max 0 (max (1 - η/2) (1 - δ_far)), 1)`
  let FarC : ℝ := C * (M + 1) / (η / 2) ^ (n + 1)
  have hFarC_pos : 0 < FarC := by positivity
  let r₀ : ℝ := max (max 0 (1 - η / 2)) (1 - ε / (4 * FarC))
  have hr₀_lt1 : r₀ < 1 := by
    apply max_lt
    · exact max_lt zero_lt_one (by linarith)
    · have : 0 < ε / (4 * FarC) := by positivity
      linarith
  filter_upwards [Ioo_mem_nhdsLT hr₀_lt1] with r hr
  have hr_pos : 0 < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hr.1
  have hr_lt1 : r < 1 := hr.2
  have h1r_lt_η2 : 1 - r < η / 2 := by
    have : 1 - η / 2 < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hr.1
    linarith
  have h1r_lt_far : 1 - r < ε / (4 * FarC) := by
    have : 1 - ε / (4 * FarC) < r := lt_of_le_of_lt (le_max_right _ _) hr.1
    linarith
  let x : E n := r • ξ₀
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp hξ₀, mul_one]
  have hx_ball : x ∈ ball (0 : E n) 1 := by rw [mem_ball_zero_iff, hx_norm]; exact hr_lt1
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hP_int : Integrable (fun ζ : S n => poissonK x ζ.1) (sigma n) :=
    ((continuousOn_poissonK.comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨hx_ball, trivial⟩))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1_int : ∫ ζ : S n, poissonK x ζ.1 ∂(sigma n) = 1 := by
    simpa [poissonInt] using poissonInt_one_eq_one hn hx_ball
  have hd2ψ_int : Integrable (fun ζ : S n => d2P i j x ζ.1 * ψ ζ.1) (sigma n) :=
    (((continuousOn_d2P i j).comp_continuous (continuous_const.prodMk continuous_id)
      (fun ζ => ⟨hx_ball, trivial⟩)).mul hψ_cont_S).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Pointwise near/far estimate on `S n`
  have hpt : ∀ ζ : S n,
      (1 - r ^ 2) * ‖d2P i j x ζ.1 * ψ ζ.1‖ ≤
        (ε / 2) * poissonK x ζ.1 + (1 - r ^ 2) * FarC := by
    intro ζ
    rw [Real.norm_eq_abs, abs_mul]
    have hd2_bd : |d2P i j x ζ.1| ≤ C / ‖x - ζ.1‖ ^ (n + 1) := abs_d2P_le i j hx_ball ζ.2
    have hdist_pos : 0 < ‖x - ζ.1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_ball_sphere hx_ball ζ.2))
    by_cases hnear : dist ζ.1 ξ₀ < η
    · have hψ_le : |ψ ζ.1| ≤ (ε / (4 * C)) * ‖ζ.1 - ξ₀‖ := by
        have h1 := hη hnear
        have hpsi : ψ ζ.1 = φ ζ.1 - φ ξ₀ - L (ζ.1 - ξ₀) := by simp [ψ, A]; ring
        simpa only [Real.norm_eq_abs, hpsi] using h1
      have htri : ‖ζ.1 - ξ₀‖ ≤ 2 * ‖x - ζ.1‖ := by
        have h1 : ‖ζ.1 - ξ₀‖ ≤ ‖x - ζ.1‖ + ‖x - ξ₀‖ := by
          calc ‖ζ.1 - ξ₀‖ = ‖(ζ.1 - x) + (x - ξ₀)‖ := by abel_nf
            _ ≤ ‖ζ.1 - x‖ + ‖x - ξ₀‖ := norm_add_le _ _
            _ = ‖x - ζ.1‖ + ‖x - ξ₀‖ := by rw [norm_sub_rev]
        have h2 : ‖x - ξ₀‖ = 1 - r := by
          have : x - ξ₀ = (r - 1) • ξ₀ := by simp [x, sub_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith),
            mem_sphere_zero_iff_norm.mp hξ₀, mul_one]
          ring
        have h3 : 1 - r ≤ ‖x - ζ.1‖ := by
          simpa [hx_norm] using dist_ge_one_sub_norm (x := x) ζ.2
        linarith
      have hP_eq : poissonK x ζ.1 = (1 - r ^ 2) / ‖x - ζ.1‖ ^ n := by
        rw [poissonK_eq_div (ne_of_mem_ball_sphere hx_ball ζ.2), hx_norm]
      have hterm1 : (1 - r ^ 2) * (|d2P i j x ζ.1| * |ψ ζ.1|) ≤ (ε / 2) * poissonK x ζ.1 := by
        calc (1 - r ^ 2) * (|d2P i j x ζ.1| * |ψ ζ.1|)
            ≤ (1 - r ^ 2) * ((C / ‖x - ζ.1‖ ^ (n + 1)) * ((ε / (4 * C)) * (2 * ‖x - ζ.1‖))) := by
              gcongr
              exact hψ_le.trans (mul_le_mul_of_nonneg_left htri (by positivity))
          _ = (ε / 2) * ((1 - r ^ 2) / ‖x - ζ.1‖ ^ n) := by
              rw [pow_succ]; field_simp [hC_pos.ne', hdist_pos.ne']; ring
          _ = (ε / 2) * poissonK x ζ.1 := by rw [hP_eq]
      have hfar_nn : 0 ≤ (1 - r ^ 2) * FarC := mul_nonneg h1r2_pos.le hFarC_pos.le
      linarith
    · push Not at hnear
      have hdist_ge : η / 2 ≤ ‖x - ζ.1‖ := by
        have h1 : η ≤ ‖ζ.1 - ξ₀‖ := by simpa [dist_eq_norm] using hnear
        have h2 : ‖x - ξ₀‖ = 1 - r := by
          have : x - ξ₀ = (r - 1) • ξ₀ := by simp [x, sub_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith),
            mem_sphere_zero_iff_norm.mp hξ₀, mul_one]
          ring
        have htri : ‖ζ.1 - ξ₀‖ ≤ ‖x - ζ.1‖ + ‖x - ξ₀‖ := by
          calc ‖ζ.1 - ξ₀‖ = ‖(ζ.1 - x) + (x - ξ₀)‖ := by abel_nf
            _ ≤ ‖ζ.1 - x‖ + ‖x - ξ₀‖ := norm_add_le _ _
            _ = ‖x - ζ.1‖ + ‖x - ξ₀‖ := by rw [norm_sub_rev]
        linarith
      have hψ_bd : |ψ ζ.1| ≤ M + 1 := by
        have := hM ζ trivial
        rw [Real.norm_eq_abs] at this
        linarith
      have hterm2 : (1 - r ^ 2) * (|d2P i j x ζ.1| * |ψ ζ.1|) ≤ (1 - r ^ 2) * FarC := by
        have h1 : |d2P i j x ζ.1| * |ψ ζ.1| ≤ FarC := by
          calc |d2P i j x ζ.1| * |ψ ζ.1|
              ≤ (C / ‖x - ζ.1‖ ^ (n + 1)) * (M + 1) :=
                mul_le_mul hd2_bd hψ_bd (abs_nonneg _) (by positivity)
            _ ≤ (C / (η / 2) ^ (n + 1)) * (M + 1) := by
                gcongr
            _ = FarC := by simp only [FarC]; ring
        exact mul_le_mul_of_nonneg_left h1 h1r2_pos.le
      have hnear_nn : 0 ≤ (ε / 2) * poissonK x ζ.1 :=
        mul_nonneg (by positivity) (poissonK_nonneg hx_ball ζ.2)
      linarith
  -- Integrate the bound over `S n`
  rw [Real.dist_eq, sub_zero, hd2_eq x hx_ball, abs_mul, abs_of_pos h1r2_pos]
  have hbd_int : Integrable (fun ζ : S n => (ε / 2) * poissonK x ζ.1 + (1 - r ^ 2) * FarC)
      (sigma n) := (hP_int.const_mul (ε / 2)).add (integrable_const _)
  have hint_le : (1 - r ^ 2) * |∫ ζ : S n, d2P i j x ζ.1 * ψ ζ.1 ∂(sigma n)| ≤
      ε / 2 + (1 - r ^ 2) * FarC := by
    calc (1 - r ^ 2) * |∫ ζ : S n, d2P i j x ζ.1 * ψ ζ.1 ∂(sigma n)|
        ≤ (1 - r ^ 2) * ∫ ζ : S n, ‖d2P i j x ζ.1 * ψ ζ.1‖ ∂(sigma n) :=
          mul_le_mul_of_nonneg_left
            (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm (fun ζ : S n => d2P i j x ζ.1 * ψ ζ.1))
            h1r2_pos.le
      _ = ∫ ζ : S n, (1 - r ^ 2) * ‖d2P i j x ζ.1 * ψ ζ.1‖ ∂(sigma n) := by
          rw [integral_const_mul]
      _ ≤ ∫ ζ : S n, ((ε / 2) * poissonK x ζ.1 + (1 - r ^ 2) * FarC) ∂(sigma n) :=
          integral_mono (hd2ψ_int.norm.const_mul _) hbd_int hpt
      _ = (ε / 2) * (∫ ζ : S n, poissonK x ζ.1 ∂(sigma n)) + (1 - r ^ 2) * FarC := by
          rw [integral_add (hP_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul]
          simp [Measure.real]
      _ = ε / 2 + (1 - r ^ 2) * FarC := by rw [h1_int, mul_one]
  have hfar_small : (1 - r ^ 2) * FarC < ε / 2 := by
    have h1r2_le : 1 - r ^ 2 < 2 * (1 - r) := by nlinarith
    have h1 : (1 - r ^ 2) * FarC < 2 * (1 - r) * FarC :=
      mul_lt_mul_of_pos_right h1r2_le hFarC_pos
    have h2 : 2 * (1 - r) * FarC < 2 * (ε / (4 * FarC)) * FarC := by
      have := mul_lt_mul_of_pos_left h1r_lt_far (by norm_num : (0 : ℝ) < 2)
      exact mul_lt_mul_of_pos_right this hFarC_pos
    have h3 : 2 * (ε / (4 * FarC)) * FarC = ε / 2 := by
      field_simp [hFarC_pos.ne']; ring
    linarith
  linarith

end

end OMA.P_mo_495413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495413.main) := by
  rintro ⟨n, hn, h, φ, ξ₀, i, j, hh_harm, hh_cont, hφ_c1, hbd, hξ₀, hno⟩
  exact hno ⟨0, OMA.P_mo_495413.boundary_decay_second_deriv hn i j
    hh_harm hh_cont hφ_c1 hbd hξ₀⟩
