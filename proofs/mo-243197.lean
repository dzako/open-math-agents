import OMAStatements.S_mo_243197
import Mathlib

open Filter Set OMA.S_mo_243197
open scoped Topology

namespace MO243197Proof

/-- Real part of the standard Hermitian inner product on `ℂⁿ`. -/
def reInnerC {n : ℕ} (u v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im)

lemma sqNormC_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ sqNormC v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNormC_eq_re_im {n : ℕ} (v : Fin n → ℂ) :
    sqNormC v = ∑ j : Fin n, ((v j).re ^ 2 + (v j).im ^ 2) := by
  unfold sqNormC
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma reInnerC_self {n : ℕ} (v : Fin n → ℂ) : reInnerC v v = sqNormC v := by
  rw [reInnerC, sqNormC_eq_re_im]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma reInnerC_add_right {n : ℕ} (u v w : Fin n → ℂ) :
    reInnerC u (v + w) = reInnerC u v + reInnerC u w := by
  simp only [reInnerC, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma reInnerC_neg_right {n : ℕ} (u v : Fin n → ℂ) :
    reInnerC u (-v) = -reInnerC u v := by
  simp only [reInnerC, Pi.neg_apply, Complex.neg_re, Complex.neg_im, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma reInnerC_zero_right {n : ℕ} (u : Fin n → ℂ) : reInnerC u 0 = 0 := by
  simp [reInnerC]

lemma reInnerC_sum_right {ι : Type*} {n : ℕ} (s : Finset ι) (u : Fin n → ℂ)
    (f : ι → Fin n → ℂ) :
    reInnerC u (∑ i ∈ s, f i) = ∑ i ∈ s, reInnerC u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reInnerC_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reInnerC_add_right, ih]

lemma reInnerC_real_smul_right {n : ℕ} (c : ℝ) (u : Fin n → ℂ) :
    reInnerC u ((c : ℂ) • u) = c * sqNormC u := by
  rw [reInnerC, sqNormC_eq_re_im, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Cauchy–Schwarz inequality for `reInnerC`. -/
lemma abs_reInnerC_le {n : ℕ} (u v : Fin n → ℂ) :
    |reInnerC u v| ≤ Real.sqrt (sqNormC u) * Real.sqrt (sqNormC v) := by
  have hu : 0 ≤ sqNormC u := sqNormC_nonneg u
  have hv : 0 ≤ sqNormC v := sqNormC_nonneg v
  have hsq : (reInnerC u v) ^ 2 ≤ sqNormC u * sqNormC v := by
    have hquad : ∀ t : ℝ, 0 ≤ sqNormC u * t ^ 2 + 2 * reInnerC u v * t + sqNormC v := by
      intro t
      have hsum : sqNormC u * t ^ 2 + 2 * reInnerC u v * t + sqNormC v =
          ∑ j : Fin n, (((u j).re * t + (v j).re) ^ 2 + ((u j).im * t + (v j).im) ^ 2) := by
        rw [sqNormC_eq_re_im u, sqNormC_eq_re_im v, reInnerC,
          Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      exact Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hu0 : sqNormC u = 0
    · rw [hu0, zero_mul]
      have hlin : ∀ t : ℝ, 0 ≤ 2 * reInnerC u v * t + sqNormC v := by
        intro t; have := hquad t; rw [hu0, zero_mul, zero_add] at this; exact this
      have hr0 : reInnerC u v = 0 := by
        by_contra hne
        have hbad := hlin (-(sqNormC v + 1) / (2 * reInnerC u v))
        have h2 : 2 * reInnerC u v ≠ 0 := mul_ne_zero two_ne_zero hne
        have hcalc : 2 * reInnerC u v * (-(sqNormC v + 1) / (2 * reInnerC u v)) + sqNormC v = -1 := by
          field_simp [h2]; ring
        linarith
      rw [hr0]; norm_num
    · have hupos : 0 < sqNormC u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hmin := hquad (-reInnerC u v / sqNormC u)
      have hcalc : sqNormC u * (-reInnerC u v / sqNormC u) ^ 2 +
          2 * reInnerC u v * (-reInnerC u v / sqNormC u) + sqNormC v =
          (sqNormC u * sqNormC v - (reInnerC u v) ^ 2) / sqNormC u := by
        field_simp [hu0]; ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ sqNormC u * sqNormC v - (reInnerC u v) ^ 2 := by
        have := mul_nonneg hmin (le_of_lt hupos)
        rwa [div_mul_cancel₀ _ hu0] at this
      linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] at h1
  exact h1

/-- Operator-norm bound from uniform entrywise matrix bound. -/
lemma sqNormC_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (M₀ : ℝ)
    (_hM0 : 0 ≤ M₀) (hM : ∀ j k, ‖M j k‖ ≤ M₀) (v : Fin n → ℂ) :
    sqNormC (M.mulVec v) ≤ ((n : ℝ) * M₀) ^ 2 * sqNormC v := by
  unfold sqNormC
  have hrow : ∀ j : Fin n, ‖M.mulVec v j‖ ^ 2 ≤ (n : ℝ) * M₀ ^ 2 * ∑ k : Fin n, ‖v k‖ ^ 2 := by
    intro j
    have hnorm : ‖M.mulVec v j‖ ≤ M₀ * ∑ k : Fin n, ‖v k‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ k : Fin n, M j k * v k‖
          ≤ ∑ k : Fin n, ‖M j k * v k‖ := norm_sum_le _ _
        _ = ∑ k : Fin n, ‖M j k‖ * ‖v k‖ := by simp
        _ ≤ ∑ k : Fin n, M₀ * ‖v k‖ :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hM j k) (norm_nonneg _)
        _ = M₀ * ∑ k : Fin n, ‖v k‖ := (Finset.mul_sum _ _ _).symm
    have hsq1 : ‖M.mulVec v j‖ ^ 2 ≤ (M₀ * ∑ k : Fin n, ‖v k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (∑ k : Fin n, ‖v k‖) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, ‖v k‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin n => ‖v k‖)
      simpa using this
    calc ‖M.mulVec v j‖ ^ 2 ≤ M₀ ^ 2 * (∑ k : Fin n, ‖v k‖) ^ 2 := by linarith [mul_pow M₀ (∑ k : Fin n, ‖v k‖) 2]
      _ ≤ M₀ ^ 2 * ((n : ℝ) * ∑ k : Fin n, ‖v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M₀)
      _ = (n : ℝ) * M₀ ^ 2 * ∑ k : Fin n, ‖v k‖ ^ 2 := by ring
  calc ∑ j : Fin n, ‖M.mulVec v j‖ ^ 2
      ≤ ∑ _j : Fin n, ((n : ℝ) * M₀ ^ 2 * ∑ k : Fin n, ‖v k‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hrow j
    _ = ((n : ℝ) * M₀) ^ 2 * ∑ k : Fin n, ‖v k‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma neg_le_reInnerC_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (M₀ : ℝ)
    (hM0 : 0 ≤ M₀) (hM : ∀ j k, ‖M j k‖ ≤ M₀) (v : Fin n → ℂ) :
    -((n : ℝ) * M₀) * sqNormC v ≤ reInnerC v (M.mulVec v) := by
  have hcs := abs_reInnerC_le v (M.mulVec v)
  have hmv := sqNormC_mulVec_le M M₀ hM0 hM v
  have hsq : Real.sqrt (sqNormC (M.mulVec v)) ≤ (n : ℝ) * M₀ * Real.sqrt (sqNormC v) := by
    have h1 := Real.sqrt_le_sqrt hmv
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have habs : |reInnerC v (M.mulVec v)| ≤ (n : ℝ) * M₀ * sqNormC v := by
    calc |reInnerC v (M.mulVec v)|
        ≤ Real.sqrt (sqNormC v) * Real.sqrt (sqNormC (M.mulVec v)) := hcs
      _ ≤ Real.sqrt (sqNormC v) * ((n : ℝ) * M₀ * Real.sqrt (sqNormC v)) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = (n : ℝ) * M₀ * (Real.sqrt (sqNormC v) * Real.sqrt (sqNormC v)) := by ring
      _ = (n : ℝ) * M₀ * sqNormC v := by rw [Real.mul_self_sqrt (sqNormC_nonneg v)]
  linarith [(abs_le.mp habs).1]

lemma young_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (M₀ : ℝ)
    (hM0 : 0 ≤ M₀) (hM : ∀ j k, ‖M j k‖ ≤ M₀) (u v : Fin n → ℂ) :
    -((n : ℝ) * M₀) ^ 2 / 4 * sqNormC u - sqNormC v ≤ reInnerC u (M.mulVec v) := by
  have hcs := abs_reInnerC_le u (M.mulVec v)
  have hmv := sqNormC_mulVec_le M M₀ hM0 hM v
  have hsq : Real.sqrt (sqNormC (M.mulVec v)) ≤ (n : ℝ) * M₀ * Real.sqrt (sqNormC v) := by
    have h1 := Real.sqrt_le_sqrt hmv
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have habs : |reInnerC u (M.mulVec v)| ≤
      ((n : ℝ) * M₀ * Real.sqrt (sqNormC u)) * Real.sqrt (sqNormC v) := by
    calc |reInnerC u (M.mulVec v)|
        ≤ Real.sqrt (sqNormC u) * Real.sqrt (sqNormC (M.mulVec v)) := hcs
      _ ≤ Real.sqrt (sqNormC u) * ((n : ℝ) * M₀ * Real.sqrt (sqNormC v)) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = ((n : ℝ) * M₀ * Real.sqrt (sqNormC u)) * Real.sqrt (sqNormC v) := by ring
  have hyoung : ((n : ℝ) * M₀ * Real.sqrt (sqNormC u)) * Real.sqrt (sqNormC v) ≤
      ((n : ℝ) * M₀) ^ 2 / 4 * sqNormC u + sqNormC v := by
    have h1 : 0 ≤ (Real.sqrt (sqNormC v) - (n : ℝ) * M₀ / 2 * Real.sqrt (sqNormC u)) ^ 2 :=
      sq_nonneg _
    have hsu : Real.sqrt (sqNormC u) ^ 2 = sqNormC u := Real.sq_sqrt (sqNormC_nonneg u)
    have hsv : Real.sqrt (sqNormC v) ^ 2 = sqNormC v := Real.sq_sqrt (sqNormC_nonneg v)
    nlinarith
  linarith [(abs_le.mp habs).1]

/-- First and second derivative conditions at a 1D local maximum at `0`. -/
lemma localMax_deriv_eq_zero {h h' : ℝ → ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (hmax : IsLocalMax h 0) :
    h' 0 = 0 :=
  hmax.hasDerivAt_eq_zero (hh 0)

lemma localMax_second_deriv_nonpos {h h' : ℝ → ℝ} {d2 : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (hh' : HasDerivAt h' d2 0)
    (hmax : IsLocalMax h 0) :
    d2 ≤ 0 := by
  have h0 : h' 0 = 0 := localMax_deriv_eq_zero hh hmax
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (fun t : ℝ => (h' t - h' 0) / t) (𝓝[>] 0) (𝓝 d2) := by
    have := hh'.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h' t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
    rw [h0, sub_zero] at ht
    have htpos : 0 < t := ht0
    exact (div_pos_iff_of_pos_right htpos).mp ht
  have hev_max : ∀ᶠ t : ℝ in 𝓝[>] 0, h t ≤ h 0 :=
    nhdsWithin_le_nhds hmax
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev_pos.and hev_max))
  have hcont : ContinuousOn h (Set.Icc 0 (δ / 2)) :=
    fun t _ => (hh t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 (δ / 2)) :=
    fun t _ => (hh t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope h (by linarith : (0 : ℝ) < δ / 2) hcont hdiff
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]
  have hc_pos : 0 < h' c := (hδ hc_dist hc.1).1
  have hδ2_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hle : h (δ / 2) ≤ h 0 := (hδ hδ2_dist (by show (0 : ℝ) < δ / 2; linarith)).2
  have hderiv_c : deriv h c = h' c := (hh c).deriv
  rw [hderiv_c] at hslope_eq
  have hnonpos : (h (δ / 2) - h 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- One-variable real and imaginary coordinate derivatives along `t ↦ y + t • e_i`. -/
lemma hasDerivAt_line {m : ℕ} (y : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y + s • (Pi.single i 1 : Fin m → ℝ)) (Pi.single i 1) t := by
  simpa using ((hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)).const_add y

lemma hasDerivAt_comp_re {m n : ℕ} {G : (Fin m → ℝ) → (Fin n → ℂ)}
    (hG : Differentiable ℝ G) (y : Fin m → ℝ) (i : Fin m) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G (y + s • (Pi.single i 1 : Fin m → ℝ)) j).re)
      (partialDerivC i G (y + t • (Pi.single i 1 : Fin m → ℝ)) j).re t := by
  let L : (Fin n → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)
  have h1 : HasDerivAt (fun s : ℝ => G (y + s • (Pi.single i 1 : Fin m → ℝ)))
      (partialDerivC i G (y + t • (Pi.single i 1 : Fin m → ℝ))) t :=
    (hG _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y i t)
  exact L.hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_comp_im {m n : ℕ} {G : (Fin m → ℝ) → (Fin n → ℂ)}
    (hG : Differentiable ℝ G) (y : Fin m → ℝ) (i : Fin m) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G (y + s • (Pi.single i 1 : Fin m → ℝ)) j).im)
      (partialDerivC i G (y + t • (Pi.single i 1 : Fin m → ℝ)) j).im t := by
  let L : (Fin n → ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)
  have h1 : HasDerivAt (fun s : ℝ => G (y + s • (Pi.single i 1 : Fin m → ℝ)))
      (partialDerivC i G (y + t • (Pi.single i 1 : Fin m → ℝ))) t :=
    (hG _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y i t)
  exact L.hasFDerivAt.comp_hasDerivAt t h1

lemma differentiable_partialDerivC {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℂ)}
    (hF : ContDiff ℝ 2 F) (i : Fin m) :
    Differentiable ℝ (partialDerivC i F) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_fderiv] at hF
  have hfd : ContDiff ℝ 1 (fderiv ℝ F) := hF.2.2
  have hcd : ContDiff ℝ 1 (partialDerivC i F) :=
    (ContinuousLinearMap.apply ℝ (Fin n → ℂ) (Pi.single i (1 : ℝ) : Fin m → ℝ)).contDiff.comp hfd
  exact hcd.differentiable (by simp)

/-- Key Keller–Osserman barrier inequality at an interior maximum of `η(x)² |F(x)|²` on `B_R(x₀)`. -/
lemma barrier_bound {m n : ℕ}
    (A : Fin m → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (B : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (M_A M_B : ℝ) (hMA0 : 0 ≤ M_A) (hMB0 : 0 ≤ M_B)
    (hA : ∀ i x j k, ‖A i x j k‖ ≤ M_A)
    (hB : ∀ x j k, ‖B x j k‖ ≤ M_B)
    (F : (Fin m → ℝ) → (Fin n → ℂ))
    (hsol : IsVectorPoissonSol A B F)
    (x₀ : Fin m → ℝ) (R : ℝ) (hR : 0 < R) :
    sqNormC (F x₀) ≤
      (n : ℝ) * M_B + (m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4 + (12 + 2 * (m : ℝ)) / R ^ 2 := by
  have hF_cd : ContDiff ℝ 2 F := hsol.1
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by simp)
  have hF_cont : Continuous F := hF_diff.continuous
  let η : (Fin m → ℝ) → ℝ := fun x => R ^ 2 - ∑ i : Fin m, (x i - x₀ i) ^ 2
  let u : (Fin m → ℝ) → ℝ := fun x => sqNormC (F x)
  let h : (Fin m → ℝ) → ℝ := fun x => (η x) ^ 2 * u x
  let K : Set (Fin m → ℝ) := {x | ∑ i : Fin m, (x i - x₀ i) ^ 2 ≤ R ^ 2}
  have hη_cont : Continuous η :=
    continuous_const.sub (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).pow 2)
  have hu_cont : Continuous u := by
    unfold u sqNormC
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp hF_cont).norm.pow 2
  have hh_cont : Continuous h := (hη_cont.pow 2).mul hu_cont
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).pow 2) continuous_const
  have hK_sub : K ⊆ Metric.closedBall x₀ R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_of_lt hR)]
    intro i
    have hi : (x i - x₀ i) ^ 2 ≤ R ^ 2 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)) hx
    rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    have h1 := Real.sqrt_le_sqrt hi
    rwa [Real.sqrt_sq (le_of_lt hR)] at h1
  have hK_compact : IsCompact K := (isCompact_closedBall x₀ R).of_isClosed_subset hK_closed hK_sub
  have hx₀K : x₀ ∈ K := by simp [K]; positivity
  obtain ⟨y, hyK, hymax⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀K⟩ hh_cont.continuousOn
  set C₀ : ℝ := (n : ℝ) * M_B + (m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hhy_nn : 0 ≤ h y := mul_nonneg (sq_nonneg _) (sqNormC_nonneg _)
  have hx₀_le_hy : R ^ 4 * u x₀ ≤ h y := by
    have hx₀_eq : h x₀ = R ^ 4 * u x₀ := by
      simp only [h, η, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, sub_zero]
      ring
    rw [← hx₀_eq]
    exact hymax hx₀K
  by_cases hhy0 : h y = 0
  · rw [hhy0] at hx₀_le_hy
    have hu0 : u x₀ ≤ 0 := by nlinarith [pow_pos hR 4]
    have hrem : 0 ≤ (12 + 2 * (m : ℝ)) / R ^ 2 := by positivity
    exact le_trans hu0 (by linarith)
  · have hhy_pos : 0 < h y := lt_of_le_of_ne hhy_nn (Ne.symm hhy0)
    have hηy_nn : 0 ≤ η y := by
      have : ∑ i : Fin m, (y i - x₀ i) ^ 2 ≤ R ^ 2 := hyK
      linarith
    have hηy_pos : 0 < η y := by
      by_contra hle
      have h0 : η y = 0 := le_antisymm (not_lt.mp hle) hηy_nn
      simp only [h, h0, zero_pow two_ne_zero, zero_mul] at hhy_pos
      exact lt_irrefl 0 hhy_pos
    have huy_pos : 0 < u y := by
      by_contra hle
      have h0 : u y = 0 := le_antisymm (not_lt.mp hle) (sqNormC_nonneg _)
      simp only [h, h0, mul_zero] at hhy_pos
      exact lt_irrefl 0 hhy_pos
    have hηy_le : η y ≤ R ^ 2 := by
      have : 0 ≤ ∑ i : Fin m, (y i - x₀ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    -- y lies in the open set {x | 0 < η x} ⊆ K, so h has a local maximum at y
    have hy_open : IsOpen {x : Fin m → ℝ | 0 < η x} := isOpen_lt continuous_const hη_cont
    have hy_locmax : IsLocalMax h y := by
      filter_upwards [hy_open.mem_nhds hηy_pos] with x hx
      have hxK : x ∈ K := by
        show ∑ i : Fin m, (x i - x₀ i) ^ 2 ≤ R ^ 2
        have : 0 < R ^ 2 - ∑ i : Fin m, (x i - x₀ i) ^ 2 := hx
        linarith
      exact hymax hxK
    -- For each coordinate i, apply 1D first & second derivative tests at t = 0
    have hcoord : ∀ i : Fin m,
        2 * (η y) ^ 2 * (sqNormC (partialDerivC i F y) +
          reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) ≤
        (24 * (y i - x₀ i) ^ 2 + 4 * η y) * u y := by
      intro i
      let γ : ℝ → Fin m → ℝ := fun t => y + t • (Pi.single i 1 : Fin m → ℝ)
      let ηi : ℝ → ℝ := fun t => η (γ t)
      let ηi' : ℝ → ℝ := fun t => -2 * (y i - x₀ i) - 2 * t
      let ui : ℝ → ℝ := fun t => u (γ t)
      let ui' : ℝ → ℝ := fun t =>
        ∑ j : Fin n,
          (2 * (F (γ t) j).re * (partialDerivC i F (γ t) j).re +
           2 * (F (γ t) j).im * (partialDerivC i F (γ t) j).im)
      let hi : ℝ → ℝ := fun t => h (γ t)
      let hi' : ℝ → ℝ := fun t => 2 * ηi t * ηi' t * ui t + (ηi t) ^ 2 * ui' t
      have hηi_eq : ∀ t : ℝ, ηi t = η y - 2 * (y i - x₀ i) * t - t ^ 2 := by
        intro t
        have hsum_diff :
            (∑ k : Fin m, (γ t k - x₀ k) ^ 2) - (∑ k : Fin m, (y k - x₀ k) ^ 2) =
            2 * (y i - x₀ i) * t + t ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hsingle : ∀ k ∈ (Finset.univ : Finset (Fin m)),
              (γ t k - x₀ k) ^ 2 - (y k - x₀ k) ^ 2 =
                if k = i then 2 * (y i - x₀ i) * t + t ^ 2 else 0 := by
            intro k _
            by_cases hki : k = i
            · subst hki
              simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
                ↓reduceIte]
              ring
            · simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hki, smul_eq_mul,
                mul_zero, add_zero, sub_self, ↓reduceIte, hki]
          rw [Finset.sum_congr rfl hsingle]
          simp
        show R ^ 2 - ∑ k : Fin m, (γ t k - x₀ k) ^ 2 =
          (R ^ 2 - ∑ k : Fin m, (y k - x₀ k) ^ 2) - 2 * (y i - x₀ i) * t - t ^ 2
        linarith
      have hd_ηi : ∀ t : ℝ, HasDerivAt ηi (ηi' t) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => η y - 2 * (y i - x₀ i) * s - s ^ 2)
            (0 - 2 * (y i - x₀ i) * 1 - (2 : ℕ) * t ^ (2 - 1) * 1) t :=
          ((hasDerivAt_const t (η y)).fun_sub
            ((hasDerivAt_id' t).const_mul (2 * (y i - x₀ i)))).fun_sub ((hasDerivAt_id' t).pow 2)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall hηi_eq)).congr_deriv ?_
        unfold ηi'; ring
      have hd_ηi' : HasDerivAt ηi' (-2) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) (-2 * (y i - x₀ i))).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ))
        exact h1.congr_deriv (by ring)
      have hd_ui : ∀ t : ℝ, HasDerivAt ui (ui' t) t := by
        intro t
        have heq : ∀ s : ℝ, ui s = ∑ j : Fin n, ((F (γ s) j).re ^ 2 + (F (γ s) j).im ^ 2) :=
          fun s => sqNormC_eq_re_im (F (γ s))
        have hsum : HasDerivAt (fun s => ∑ j : Fin n, ((F (γ s) j).re ^ 2 + (F (γ s) j).im ^ 2))
            (ui' t) t := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hre := hasDerivAt_comp_re hF_diff y i j t
          have him := hasDerivAt_comp_im hF_diff y i j t
          have hre2 := (hre.fun_mul hre).congr_of_eventuallyEq (Eventually.of_forall fun s => sq _)
          have him2 := (him.fun_mul him).congr_of_eventuallyEq (Eventually.of_forall fun s => sq _)
          exact (hre2.fun_add him2).congr_deriv (by ring)
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall heq)
      have hDF_diff : Differentiable ℝ (partialDerivC i F) := differentiable_partialDerivC hF_cd i
      have hd_ui' : HasDerivAt ui'
          (2 * sqNormC (partialDerivC i F y) +
            2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) 0 := by
        have hγ0 : γ 0 = y := by simp [γ]
        have hsum : HasDerivAt ui'
            (∑ j : Fin n,
              ((2 * (partialDerivC i F (γ 0) j).re * (partialDerivC i F (γ 0) j).re +
                2 * (F (γ 0) j).re * (partialDerivC i (partialDerivC i F) (γ 0) j).re) +
               (2 * (partialDerivC i F (γ 0) j).im * (partialDerivC i F (γ 0) j).im +
                2 * (F (γ 0) j).im * (partialDerivC i (partialDerivC i F) (γ 0) j).im))) 0 := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hre1 := hasDerivAt_comp_re hF_diff y i j 0
          have him1 := hasDerivAt_comp_im hF_diff y i j 0
          have hre2 := hasDerivAt_comp_re hDF_diff y i j 0
          have him2 := hasDerivAt_comp_im hDF_diff y i j 0
          have ht1 := (hre1.const_mul 2).fun_mul hre2
          have ht2 := (him1.const_mul 2).fun_mul him2
          exact (ht1.fun_add ht2).congr_deriv (by ring)
        refine hsum.congr_deriv ?_
        rw [hγ0, sqNormC_eq_re_im, reInnerC, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hd_hi : ∀ t : ℝ, HasDerivAt hi (hi' t) t := by
        intro t
        have hη2 := ((hd_ηi t).fun_mul (hd_ηi t)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => sq _)
        exact (hη2.fun_mul (hd_ui t)).congr_deriv (by unfold hi'; ring)
      have hd_hi' : HasDerivAt hi'
          ((2 * (ηi' 0) ^ 2 - 4 * ηi 0) * ui 0 + 4 * ηi 0 * ηi' 0 * ui' 0 +
            (ηi 0) ^ 2 * (2 * sqNormC (partialDerivC i F y) +
              2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y))) 0 := by
        have ht1 : HasDerivAt (fun s => 2 * ηi s * ηi' s * ui s)
            (((2 * ηi' 0 * ηi' 0 + 2 * ηi 0 * (-2)) * ui 0) +
              (2 * ηi 0 * ηi' 0) * ui' 0) 0 :=
          (((hd_ηi 0).const_mul 2).fun_mul hd_ηi').fun_mul (hd_ui 0)
        have hη2 := ((hd_ηi 0).fun_mul (hd_ηi 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => sq _)
        have ht2 : HasDerivAt (fun s => (ηi s) ^ 2 * ui' s)
            ((ηi' 0 * ηi 0 + ηi 0 * ηi' 0) * ui' 0 +
              (ηi 0) ^ 2 * (2 * sqNormC (partialDerivC i F y) +
                2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y))) 0 :=
          hη2.fun_mul hd_ui'
        exact (ht1.fun_add ht2).congr_deriv (by ring)
      have hγ_cont : ContinuousAt γ 0 := (hasDerivAt_line y i 0).continuousAt
      have hγ0 : γ 0 = y := by simp [γ]
      have hi_max : IsLocalMax hi 0 := by
        have ht : Tendsto γ (𝓝 0) (𝓝 y) := by rw [← hγ0]; exact hγ_cont.tendsto
        filter_upwards [ht.eventually hy_locmax] with t ht
        simpa only [hi, hγ0] using ht
      have hfirst : hi' 0 = 0 := localMax_deriv_eq_zero hd_hi hi_max
      have hsec : (2 * (ηi' 0) ^ 2 - 4 * ηi 0) * ui 0 + 4 * ηi 0 * ηi' 0 * ui' 0 +
          (ηi 0) ^ 2 * (2 * sqNormC (partialDerivC i F y) +
            2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) ≤ 0 :=
        localMax_second_deriv_nonpos hd_hi hd_hi' hi_max
      have hη0 : ηi 0 = η y := by simp [ηi, hγ0]
      have hu0 : ui 0 = u y := by simp [ui, hγ0]
      have hη'0 : ηi' 0 = -2 * (y i - x₀ i) := by simp [ηi']
      rw [hη0, hu0, hη'0] at hsec
      have hηu' : η y * ui' 0 = 4 * (y i - x₀ i) * u y := by
        have hf0 : 2 * η y * (-2 * (y i - x₀ i)) * u y + (η y) ^ 2 * ui' 0 = 0 := by
          have hfirst' : 2 * ηi 0 * ηi' 0 * ui 0 + (ηi 0) ^ 2 * ui' 0 = 0 := hfirst
          rw [hη0, hu0, hη'0] at hfirst'
          exact hfirst'
        have hfac : η y * (η y * ui' 0 - 4 * (y i - x₀ i) * u y) = 0 := by
          linear_combination hf0
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 (ne_of_gt hηy_pos)
        · linarith only [h0]
      have hsec' :
          (2 * (-2 * (y i - x₀ i)) ^ 2 - 4 * η y) * u y - 8 * (y i - x₀ i) * (η y * ui' 0) +
            (η y) ^ 2 * (2 * sqNormC (partialDerivC i F y) +
              2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) ≤ 0 := by
        have hrew : 4 * η y * (-2 * (y i - x₀ i)) * ui' 0 = -8 * (y i - x₀ i) * (η y * ui' 0) := by
          ring
        linarith only [hsec, hrew]
      rw [hηu'] at hsec'
      have hpol :
          2 * (η y) ^ 2 * (sqNormC (partialDerivC i F y) +
            reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) -
          (24 * (y i - x₀ i) ^ 2 + 4 * η y) * u y =
          (2 * (-2 * (y i - x₀ i)) ^ 2 - 4 * η y) * u y -
            8 * (y i - x₀ i) * (4 * (y i - x₀ i) * u y) +
            (η y) ^ 2 * (2 * sqNormC (partialDerivC i F y) +
              2 * reInnerC (F y) (partialDerivC i (partialDerivC i F) y)) := by ring
      linarith only [hsec', hpol]
    -- Sum coordinatewise inequalities over i : Fin m
    have hsum_coord :
        2 * (η y) ^ 2 * (∑ i : Fin m, sqNormC (partialDerivC i F y)) +
        2 * (η y) ^ 2 * reInnerC (F y) (laplacianC F y) ≤
        (24 + 4 * (m : ℝ)) * R ^ 2 * u y := by
      have h1 : ∑ i : Fin m,
          (2 * (η y) ^ 2 * (sqNormC (partialDerivC i F y) +
            reInnerC (F y) (partialDerivC i (partialDerivC i F) y))) ≤
          ∑ i : Fin m, ((24 * (y i - x₀ i) ^ 2 + 4 * η y) * u y) :=
        Finset.sum_le_sum fun i _ => hcoord i
      have hlhs : ∑ i : Fin m,
          (2 * (η y) ^ 2 * (sqNormC (partialDerivC i F y) +
            reInnerC (F y) (partialDerivC i (partialDerivC i F) y))) =
          2 * (η y) ^ 2 * (∑ i : Fin m, sqNormC (partialDerivC i F y)) +
          2 * (η y) ^ 2 * reInnerC (F y) (laplacianC F y) := by
        rw [laplacianC, reInnerC_sum_right, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      have hrhs : ∑ i : Fin m, ((24 * (y i - x₀ i) ^ 2 + 4 * η y) * u y) ≤
          (24 + 4 * (m : ℝ)) * R ^ 2 * u y := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hy_sum : ∑ i : Fin m, (y i - x₀ i) ^ 2 ≤ R ^ 2 := hyK
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hmul : (m : ℝ) * (4 * η y) ≤ (m : ℝ) * (4 * R ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hηy_le]) hm_nn
        have hcoeff : 24 * (∑ i : Fin m, (y i - x₀ i) ^ 2) + (m : ℝ) * (4 * η y) ≤
            (24 + 4 * (m : ℝ)) * R ^ 2 := by
          have : (24 + 4 * (m : ℝ)) * R ^ 2 = 24 * R ^ 2 + (m : ℝ) * (4 * R ^ 2) := by ring
          linarith only [hy_sum, hmul, this]
        exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt huy_pos)
      linarith only [h1, hlhs, hrhs]
    -- Take inner product of the PDE at y with F y
    have hpde_re :
        -reInnerC (F y) (laplacianC F y) +
        (∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y))) +
        reInnerC (F y) ((B y).mulVec (F y)) + (u y) ^ 2 = 0 := by
      have h0 := congrArg (reInnerC (F y)) (hsol.2 y)
      rw [reInnerC_zero_right, reInnerC_add_right, reInnerC_add_right, reInnerC_add_right,
        reInnerC_neg_right, reInnerC_sum_right, reInnerC_real_smul_right] at h0
      simpa [u, sq] using h0
    have hdrift :
        -(m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4 * u y -
        (∑ i : Fin m, sqNormC (partialDerivC i F y)) ≤
        ∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y)) := by
      have h1 : ∑ i : Fin m, (-((n : ℝ) * M_A) ^ 2 / 4 * u y - sqNormC (partialDerivC i F y)) ≤
          ∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y)) :=
        Finset.sum_le_sum fun i _ => young_mulVec (A i y) M_A hMA0 (hA i y) (F y) (partialDerivC i F y)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      linarith
    have hB_lb : -((n : ℝ) * M_B) * u y ≤ reInnerC (F y) ((B y).mulVec (F y)) :=
      neg_le_reInnerC_mulVec (B y) M_B hMB0 (hB y) (F y)
    -- Combine: η(y)² (u(y))² ≤ C₀ η(y)² u(y) + (12 + 2 m) R² u(y)
    have hη_sq_nn : 0 ≤ (η y) ^ 2 := sq_nonneg _
    have hcomb : (η y) ^ 2 * (u y) ^ 2 ≤
        C₀ * (η y) ^ 2 * u y + (12 + 2 * (m : ℝ)) * R ^ 2 * u y := by
      have hpde_mul :
          -(η y) ^ 2 * reInnerC (F y) (laplacianC F y) +
          (η y) ^ 2 * (∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y))) +
          (η y) ^ 2 * reInnerC (F y) ((B y).mulVec (F y)) + (η y) ^ 2 * (u y) ^ 2 = 0 := by
        linear_combination (η y) ^ 2 * hpde_re
      have hdrift_mul :
          (η y) ^ 2 * (-(m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4 * u y -
            (∑ i : Fin m, sqNormC (partialDerivC i F y))) ≤
          (η y) ^ 2 * (∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y))) :=
        mul_le_mul_of_nonneg_left hdrift hη_sq_nn
      have hB_mul : (η y) ^ 2 * (-((n : ℝ) * M_B) * u y) ≤
          (η y) ^ 2 * reInnerC (F y) ((B y).mulVec (F y)) :=
        mul_le_mul_of_nonneg_left hB_lb hη_sq_nn
      have hC₀_eq : C₀ = (n : ℝ) * M_B + (m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4 := rfl
      have halg :
          (η y) ^ 2 * (u y) ^ 2 -
            (C₀ * (η y) ^ 2 * u y + (12 + 2 * (m : ℝ)) * R ^ 2 * u y) =
          (2 * (η y) ^ 2 * (∑ i : Fin m, sqNormC (partialDerivC i F y)) +
            2 * (η y) ^ 2 * reInnerC (F y) (laplacianC F y) -
            (24 + 4 * (m : ℝ)) * R ^ 2 * u y) / 2 +
          (-(η y) ^ 2 * reInnerC (F y) (laplacianC F y) +
            (η y) ^ 2 * (∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y))) +
            (η y) ^ 2 * reInnerC (F y) ((B y).mulVec (F y)) + (η y) ^ 2 * (u y) ^ 2) +
          ((η y) ^ 2 * (-(m : ℝ) * ((n : ℝ) * M_A) ^ 2 / 4 * u y -
            (∑ i : Fin m, sqNormC (partialDerivC i F y))) -
            (η y) ^ 2 * (∑ i : Fin m, reInnerC (F y) ((A i y).mulVec (partialDerivC i F y)))) +
          ((η y) ^ 2 * (-((n : ℝ) * M_B) * u y) -
            (η y) ^ 2 * reInnerC (F y) ((B y).mulVec (F y))) := by
        rw [hC₀_eq]; ring
      linarith only [halg, hsum_coord, hpde_mul, hdrift_mul, hB_mul]
    have hhy_le : h y ≤ C₀ * R ^ 4 + (12 + 2 * (m : ℝ)) * R ^ 2 := by
      have h1 : (η y) ^ 2 * u y ≤ C₀ * (η y) ^ 2 + (12 + 2 * (m : ℝ)) * R ^ 2 := by
        nlinarith [huy_pos]
      have hη4 : (η y) ^ 2 ≤ R ^ 4 := by
        have : (η y) ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hηy_nn hηy_le 2
        linarith
      have : C₀ * (η y) ^ 2 ≤ C₀ * R ^ 4 := mul_le_mul_of_nonneg_left hη4 hC₀_nn
      linarith
    have hR4 : 0 < R ^ 4 := pow_pos hR 4
    have hfin : R ^ 4 * u x₀ ≤ R ^ 4 * (C₀ + (12 + 2 * (m : ℝ)) / R ^ 2) := by
      have hdiv : R ^ 4 * (C₀ + (12 + 2 * (m : ℝ)) / R ^ 2) =
          C₀ * R ^ 4 + (12 + 2 * (m : ℝ)) * R ^ 2 := by
        field_simp [ne_of_gt hR]
      linarith
    exact le_of_mul_le_mul_left hfin hR4

end MO243197Proof

theorem OMA.solution : type_of% @OMA.S_mo_243197.main := by
  intro m n A B _ _ _ _ ⟨M_A, hA⟩ ⟨M_B, hB⟩
  set M_A' := max M_A 0
  set M_B' := max M_B 0
  have hMA0 : 0 ≤ M_A' := le_max_right _ _
  have hMB0 : 0 ≤ M_B' := le_max_right _ _
  have hA' : ∀ i x j k, ‖A i x j k‖ ≤ M_A' :=
    fun i x j k => le_trans (hA i x j k) (le_max_left _ _)
  have hB' : ∀ x j k, ‖B x j k‖ ≤ M_B' :=
    fun x j k => le_trans (hB x j k) (le_max_left _ _)
  refine ⟨(n : ℝ) * M_B' + (m : ℝ) * ((n : ℝ) * M_A') ^ 2 / 4, fun F hsol x₀ => ?_⟩
  set C₀ := (n : ℝ) * M_B' + (m : ℝ) * ((n : ℝ) * M_A') ^ 2 / 4
  by_contra hgt
  push Not at hgt
  set ε := sqNormC (F x₀) - C₀
  have hε : 0 < ε := by linarith
  set R := Real.sqrt ((12 + 2 * (m : ℝ)) / ε) + 1
  have hR : 0 < R := by positivity
  have hR2 : (12 + 2 * (m : ℝ)) / ε < R ^ 2 := by
    have hnn : 0 ≤ (12 + 2 * (m : ℝ)) / ε := by positivity
    have hsq : (Real.sqrt ((12 + 2 * (m : ℝ)) / ε)) ^ 2 = (12 + 2 * (m : ℝ)) / ε :=
      Real.sq_sqrt hnn
    have hs : 0 ≤ Real.sqrt ((12 + 2 * (m : ℝ)) / ε) := Real.sqrt_nonneg _
    nlinarith
  have hbd := MO243197Proof.barrier_bound A B M_A' M_B' hMA0 hMB0 hA' hB' F hsol x₀ R hR
  have hlt : (12 + 2 * (m : ℝ)) / R ^ 2 < ε := by
    rw [div_lt_iff₀ (pow_pos hR 2)]
    have := (div_lt_iff₀ hε).mp hR2
    linarith
  have hC₀_def : C₀ = (n : ℝ) * M_B' + (m : ℝ) * ((n : ℝ) * M_A') ^ 2 / 4 := rfl
  have hε_def : ε = sqNormC (F x₀) - C₀ := rfl
  linarith only [hbd, hlt, hC₀_def, hε_def]
