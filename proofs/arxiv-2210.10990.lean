import OMAStatements.S_arxiv_2210_10990
import Mathlib

open scoped Matrix.Norms.Frobenius NNReal

namespace OMA.P_arxiv_2210_10990

open OMA.S_arxiv_2210_10990

theorem frob_apply_le {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin A h‖ ≤ ‖A‖ * ‖h‖ := by
  change ‖WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp h))‖ ≤ ‖A‖ * ‖h‖
  rw [← Matrix.frobenius_norm_replicateCol (ι := Fin 1), Matrix.replicateCol_mulVec]
  refine (Matrix.frobenius_norm_mul _ _).trans (le_of_eq ?_)
  congr 1
  exact Matrix.frobenius_norm_replicateCol (ι := Fin 1) (WithLp.ofLp h)

theorem jac_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (x h : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (jacobian f x) h = fderiv ℝ f x h := by
  unfold jacobian
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem fderiv_sub_le {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖jacobian f y - jacobian f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro h
  have : (fderiv ℝ f y - fderiv ℝ f x) h =
      Matrix.toEuclideanLin (jacobian f y - jacobian f x) h := by
    rw [map_sub, LinearMap.sub_apply, jac_apply, jac_apply]
    rfl
  rw [this]
  exact frob_apply_le _ _

theorem sum_smul_sub_eq_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (hw : ∑ i ∈ s, w i = 1) (hx : x = ∑ i ∈ s, w i • v i) :
    ∑ i ∈ s, w i • (v i - x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [← hx, sub_self]

theorem solution_main : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hdiff hlip x hx
  have hKc : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  have hKb : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    ((Set.finite_range v).isCompact_convexHull ℝ).isBounded
  have hvK : ∀ i, v i ∈ convexHull ℝ (Set.range v) :=
    fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  set d := Metric.diam (convexHull ℝ (Set.range v)) with hd
  have hd0 : 0 ≤ d := Metric.diam_nonneg
  have bound : ∀ y ∈ convexHull ℝ (Set.range v),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (C : ℝ) * d := by
    intro y hy
    refine (fderiv_sub_le f x y).trans ?_
    rw [← dist_eq_norm]
    refine (hlip.dist_le_mul y hy x hx).trans ?_
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hKb hy hx) C.2
  have key : ∀ i, ‖f (v i) - f x - fderiv ℝ f x (v i - x)‖ ≤ (C : ℝ) * d ^ 2 := by
    intro i
    have h1 := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fun y => fderiv ℝ f y) (φ := fderiv ℝ f x)
      (fun y hy => (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) bound hx (hvK i)
    have h2 : ‖v i - x‖ ≤ d := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hKb (hvK i) hx
    calc _ ≤ (C : ℝ) * d * ‖v i - x‖ := h1
      _ ≤ (C : ℝ) * d * d := mul_le_mul_of_nonneg_left h2 (mul_nonneg C.2 hd0)
      _ = (C : ℝ) * d ^ 2 := by ring
  have hx' := hx
  rw [convexHull_range_eq_exists_affineCombination] at hx'
  obtain ⟨s, w, hw0, hw1, hxeq⟩ := hx'
  have hmem := affineCombination_mem_affineSpan (k := ℝ) hw1 (f ∘ v)
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hmem ⊢
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxeq
  rw [dist_comm, dist_eq_norm]
  have hz := sum_smul_sub_eq_zero s w v x hw1 hxeq.symm
  have hrepr : ∑ i ∈ s, w i • (f ∘ v) i - f x =
      ∑ i ∈ s, w i • (f (v i) - f x - fderiv ℝ f x (v i - x)) := by
    have e1 : ∑ i ∈ s, w i • fderiv ℝ f x (v i - x) = 0 := by
      rw [← map_zero (fderiv ℝ f x), ← hz, map_sum]
      simp only [map_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, e1, sub_zero, ← Finset.sum_smul, hw1,
      one_smul, Function.comp_apply]
  rw [hrepr]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ s, ‖w i • (f (v i) - f x - fderiv ℝ f x (v i - x))‖
      ≤ ∑ i ∈ s, w i * ((C : ℝ) * d ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
        exact mul_le_mul_of_nonneg_left (key i) (hw0 i hi)
    _ = (C : ℝ) * d ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

end OMA.P_arxiv_2210_10990

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main :=
  OMA.P_arxiv_2210_10990.solution_main
