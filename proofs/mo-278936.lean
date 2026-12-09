import OMAStatements.S_mo_278936
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open OMA.S_mo_278936

namespace OMA.P_mo_278936

private theorem poisson_count (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r)) = (r : ℝ) := by
  let term (n : ℕ) : ℝ :=
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)
  have hshift (n : ℕ) :
      term (n + 1) =
        (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) := by
    dsimp only [term]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hfactorial : (n.factorial : ℝ) ≠ 0 := by positivity
    have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfactorial, hsucc]
  have htail : HasSum (fun n => term (n + 1)) (r : ℝ) := by
    simp_rw [hshift]
    simpa only [mul_one] using (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have hzero : term 0 = 0 := by simp [term]
  have hsum : HasSum term (r : ℝ) := by
    simpa only [Finset.sum_range_one, hzero, add_zero] using
      (hasSum_nat_add_iff (f := term) 1).mp htail
  constructor
  · apply integrable_poissonMeasure_iff.mpr
    simpa only [Real.norm_natCast, term] using hsum.summable
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul, term] using hsum.tsum_eq

private theorem path_bounds (n : ℕ) (x : Fin n → ℝ) :
    ‖pathMinimum n x‖ ≤ ∑ i, ‖x i‖ ∧ pathMinimum n x ≤ ∑ i, x i := by
  have hzero : pathMinimum n x ≤ 0 := by
    have hposition : position n x 0 = 0 := by simp [position]
    rw [← hposition]
    exact Finset.inf'_le (position n x) (show 0 ∈ Finset.range (n + 1) by simp)
  have hlower : -(∑ i, ‖x i‖) ≤ pathMinimum n x := by
    unfold pathMinimum
    apply Finset.le_inf'
    intro j _
    rw [position, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · simpa only [Real.norm_eq_abs] using neg_abs_le (x i)
    · exact neg_nonpos.mpr (norm_nonneg _)
  have hfinal : pathMinimum n x ≤ position n x n :=
    Finset.inf'_le (position n x) (show n ∈ Finset.range (n + 1) by simp)
  have hposition : position n x n = ∑ i, x i := by simp [position, Fin.isLt]
  rw [hposition] at hfinal
  exact ⟨by rw [Real.norm_eq_abs, abs_of_nonpos hzero]; linarith, hfinal⟩

private theorem conditional_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    ‖∫ x : Fin n → ℝ, pathMinimum n x ∂(Measure.pi fun _ => μ)‖ ≤
        (n : ℝ) * (∫ x : ℝ, ‖x‖ ∂μ) ∧
      (∫ x : Fin n → ℝ, pathMinimum n x ∂(Measure.pi fun _ => μ)) ≤
        (n : ℝ) * (∫ x : ℝ, x ∂μ) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  have hcoord (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) ν :=
    integrable_eval (i := i) hint
  have habs (i : Fin n) : Integrable (fun x : Fin n → ℝ => ‖x i‖) ν :=
    (hcoord i).norm
  have hsumNorm := integrable_finsetSum Finset.univ (fun i _ => habs i)
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hcoord i)
  have hcont : Continuous (pathMinimum n) := by
    unfold pathMinimum
    apply Continuous.finset_inf'_apply
    intro j _
    unfold position
    apply continuous_finsetSum
    intro i _
    by_cases hij : (i : ℕ) < j
    · simp only [if_pos hij]
      exact continuous_apply i
    · simp only [if_neg hij]
      exact continuous_const
  have hmin : Integrable (pathMinimum n) ν :=
    hsumNorm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => (path_bounds n x).1)
  have hnormMean (i : Fin n) :
      (∫ x : Fin n → ℝ, ‖x i‖ ∂ν) = (∫ x : ℝ, ‖x‖ ∂μ) :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (i := i)
      continuous_norm.aestronglyMeasurable
  have hmean (i : Fin n) : (∫ x : Fin n → ℝ, x i ∂ν) = (∫ x : ℝ, x ∂μ) :=
    integral_eval (μ := fun _ : Fin n => μ) (i := i)
  constructor
  · calc
      ‖∫ x, pathMinimum n x ∂ν‖ ≤ ∫ x, ‖pathMinimum n x‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, ∑ i, ‖x i‖ ∂ν :=
        integral_mono hmin.norm hsumNorm (fun x => (path_bounds n x).1)
      _ = (n : ℝ) * (∫ x : ℝ, ‖x‖ ∂μ) := by
        rw [integral_finsetSum _ (fun i _ => habs i)]
        simp only [hnormMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · calc
      (∫ x, pathMinimum n x ∂ν) ≤ ∫ x, ∑ i, x i ∂ν :=
        integral_mono hmin hsum (fun x => (path_bounds n x).2)
      _ = (n : ℝ) * (∫ x : ℝ, x ∂μ) := by
        rw [integral_finsetSum _ (fun i _ => hcoord i)]
        simp [hmean]

theorem expectedMinimum_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (r : ℝ≥0) :
    expectedMinimum μ r ≤ (r : ℝ) * (∫ x : ℝ, x ∂μ) := by
  obtain ⟨hcount, hmean⟩ := poisson_count r
  let conditionalMean (n : ℕ) : ℝ :=
    ∫ x : Fin n → ℝ, pathMinimum n x ∂(Measure.pi fun _ => μ)
  have hcond : Integrable conditionalMean (poissonMeasure r) :=
    (hcount.mul_const (∫ x : ℝ, ‖x‖ ∂μ)).mono'
      StronglyMeasurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n => (conditional_bounds μ hint n).1)
  calc
    expectedMinimum μ r ≤ ∫ n : ℕ, (n : ℝ) * (∫ x : ℝ, x ∂μ) ∂(poissonMeasure r) :=
      integral_mono hcond (hcount.mul_const _) (fun n => (conditional_bounds μ hint n).2)
    _ = (r : ℝ) * (∫ x : ℝ, x ∂μ) := by rw [integral_mul_const, hmean]

end OMA.P_mo_278936

open OMA.P_mo_278936

theorem OMA.solution : type_of% @OMA.S_mo_278936.main := by
  intro μ _ _ hint hneg k hk
  have hcoef : (k : ℝ) * (∫ x : ℝ, x ∂μ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hk) hneg
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine tendsto_atBot_mono ?_ ((tendsto_mul_const_atBot_of_neg hcoef).mpr ht)
  intro t
  simpa only [NNReal.coe_mul, mul_assoc, mul_left_comm, mul_comm] using
    expectedMinimum_le μ hint (k * t)
