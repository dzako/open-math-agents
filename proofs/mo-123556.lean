import OMAStatements.S_mo_123556
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_mo_123556

private lemma hull_nonempty {d N : ℕ} (hN : 0 < N) (X : Sample d N) :
    (hull X).Nonempty := by
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨X i₀.succ, Pi.single i₀ (1 : ℝ), ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = i₀ <;> simp [Pi.single_apply, h]
    · simp
  · simp [barycenter]

private lemma hull_convex {d N : ℕ} (X : Sample d N) :
    Convex ℝ (hull X) :=
  (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)

private lemma hullDist_lipschitz {d N : ℕ} (hN : 0 < N) (shift : Vec d) :
    LipschitzWith 2 (fun X : Sample d N => hullDist X shift) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  have hle : ∀ A B : Sample d N, hullDist A shift ≤ hullDist B shift + 2 * dist A B := by
    intro A B
    rw [hullDist, hullDist]
    have hsub : Metric.infDist (A 0 + shift) (hull A) - 2 * dist A B ≤
        Metric.infDist (B 0 + shift) (hull B) := by
      rw [Metric.le_infDist (hull_nonempty hN B)]
      rintro y ⟨w, hw, rfl⟩
      have h1 : Metric.infDist (A 0 + shift) (hull A) ≤ dist (A 0 + shift) (barycenter A w) :=
        Metric.infDist_le_dist_of_mem ⟨w, hw, rfl⟩
      have h2 : dist (A 0 + shift) (B 0 + shift) ≤ dist A B := by
        simpa [dist_eq_norm] using dist_le_pi_dist A B 0
      have h3 : dist (barycenter B w) (barycenter A w) ≤ dist A B := by
        rw [dist_eq_norm]
        have hsum : barycenter B w - barycenter A w = ∑ i : Fin N, w i • (B i.succ - A i.succ) := by
          simp [barycenter, ← Finset.sum_sub_distrib, smul_sub]
        rw [hsum]
        calc ‖∑ i : Fin N, w i • (B i.succ - A i.succ)‖
            ≤ ∑ i : Fin N, ‖w i • (B i.succ - A i.succ)‖ := norm_sum_le _ _
          _ = ∑ i : Fin N, w i * dist (B i.succ) (A i.succ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hw.1 i), dist_eq_norm]
          _ ≤ ∑ i : Fin N, w i * dist A B := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
            rw [dist_comm]
            exact dist_le_pi_dist A B i.succ
          _ = dist A B := by rw [← Finset.sum_mul, hw.2, one_mul]
      have htri : dist (A 0 + shift) (barycenter A w) ≤
          dist (A 0 + shift) (B 0 + shift) + dist (B 0 + shift) (barycenter B w) +
          dist (barycenter B w) (barycenter A w) :=
        dist_triangle4 _ _ _ _
      linarith
    linarith
  rw [Real.dist_eq, abs_le]
  push_cast
  constructor <;> linarith [hle X Y, hle Y X, dist_comm X Y]

private lemma hullDist_midpoint {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    hullDist X 0 ≤ (hullDist X shift + hullDist X (-shift)) / 2 := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨a, ha, hda⟩ :=
    (Metric.infDist_lt_iff (hull_nonempty hN X)).1 (lt_add_of_pos_right (hullDist X shift) hε)
  obtain ⟨b, hb, hdb⟩ :=
    (Metric.infDist_lt_iff (hull_nonempty hN X)).1 (lt_add_of_pos_right (hullDist X (-shift)) hε)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ hull X :=
    (hull_convex X) ha hb (by norm_num) (by norm_num) (by norm_num)
  have h0 : hullDist X 0 ≤ dist (X 0) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
    simpa [hullDist] using Metric.infDist_le_dist_of_mem hm
  have heq : X 0 - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
      (1 / 2 : ℝ) • ((X 0 + shift) - a) + (1 / 2 : ℝ) • ((X 0 + (-shift)) - b) := by
    module
  have hnorm : dist (X 0) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ≤
      (1 / 2 : ℝ) * dist (X 0 + shift) a + (1 / 2 : ℝ) * dist (X 0 + (-shift)) b := by
    rw [dist_eq_norm, heq]
    calc ‖(1 / 2 : ℝ) • ((X 0 + shift) - a) + (1 / 2 : ℝ) • ((X 0 + (-shift)) - b)‖
        ≤ ‖(1 / 2 : ℝ) • ((X 0 + shift) - a)‖ + ‖(1 / 2 : ℝ) • ((X 0 + (-shift)) - b)‖ :=
          norm_add_le _ _
      _ = (1 / 2 : ℝ) * dist (X 0 + shift) a + (1 / 2 : ℝ) * dist (X 0 + (-shift)) b := by
        simp [norm_smul, dist_eq_norm]
  linarith

private lemma hullDist_neg {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    hullDist (-X) shift = hullDist X (-shift) := by
  have hhull : hull (-X) = Neg.neg '' hull X := by
    ext y
    simp only [hull, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨barycenter X w, ⟨w, hw, rfl⟩, ?_⟩
      simp [barycenter, Finset.sum_neg_distrib]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      simp [barycenter, Finset.sum_neg_distrib]
  simp only [hullDist, hhull, Pi.neg_apply]
  have h1 : Metric.infDist (-X 0 + shift) (Neg.neg '' hull X) =
      Metric.infDist (-(X 0 + (-shift))) (Neg.neg '' hull X) := by
    congr 1; abel
  rw [h1]
  apply le_antisymm
  · rw [Metric.le_infDist (hull_nonempty hN X)]
    intro y hy
    calc Metric.infDist (-(X 0 + (-shift))) (Neg.neg '' hull X)
        ≤ dist (-(X 0 + (-shift))) (-y) := Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
      _ = dist (X 0 + (-shift)) y := dist_neg_neg _ _
  · rw [Metric.le_infDist ((hull_nonempty hN X).image Neg.neg)]
    rintro _ ⟨y, hy, rfl⟩
    calc Metric.infDist (X 0 + (-shift)) (hull X)
        ≤ dist (X 0 + (-shift)) y := Metric.infDist_le_dist_of_mem hy
      _ = dist (-(X 0 + (-shift))) (-y) := (dist_neg_neg _ _).symm

private lemma gaussian_map_neg {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian (0 : Vec d) cov).map Neg.neg = multivariateGaussian 0 cov := by
  let μ := multivariateGaussian (0 : Vec d) cov
  apply Measure.ext_of_charFunDual
  ext L
  have hm : ∫ x : Vec d, L x ∂μ = 0 := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero]
  have h1 : Measure.map L (μ.map Neg.neg) = gaussianReal 0 (Var[⇑L; μ]).toNNReal := by
    rw [Measure.map_map L.continuous.measurable measurable_neg]
    have hcomp : (⇑L ∘ Neg.neg) = ⇑(-L) := by ext x; simp
    rw [hcomp, IsGaussian.map_eq_gaussianReal]
    have hm2 : ∫ x : Vec d, (-L) x ∂μ = 0 := by
      rw [ContinuousLinearMap.coe_neg']
      change ∫ x : Vec d, -(L x) ∂μ = 0
      rw [integral_neg, hm, neg_zero]
    have hv : Var[⇑(-L); μ] = Var[⇑L; μ] := by
      rw [ContinuousLinearMap.coe_neg']
      exact variance_neg
    rw [hm2, hv]
  have h2 : Measure.map L μ = gaussianReal 0 (Var[⇑L; μ]).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, hm]
  simp only [charFunDual_eq_charFun_map_one]
  rw [h1, h2]

private lemma joint_map_neg {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    (joint N cov).map Neg.neg = joint N cov := by
  have hneg : (Neg.neg : Sample d N → Sample d N) = fun X i => -X i := rfl
  rw [joint, hneg, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  simp_rw [gaussian_map_neg]

private lemma hullDist_integrable {d N : ℕ} (hN : 0 < N) (cov : Matrix (Fin d) (Fin d) ℝ)
    (shift : Vec d) : Integrable (fun X : Sample d N => hullDist X shift) (joint N cov) := by
  haveI : IsProbabilityMeasure (joint N cov) := by unfold joint; infer_instance
  have hnorm : Integrable (fun x : Vec d => ‖x‖) (multivariateGaussian 0 cov) :=
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : Vec d) cov)).integrable
      (by norm_num)).norm
  have hcoord : ∀ i : Fin (N + 1), Integrable (fun X : Sample d N => ‖X i‖) (joint N cov) := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov) i).integrable_comp
      hnorm.aestronglyMeasurable |>.2 hnorm
  let i₀ : Fin N := ⟨0, hN⟩
  have hbound : Integrable (fun X : Sample d N => ‖X 0‖ + ‖shift‖ + ‖X i₀.succ‖) (joint N cov) :=
    ((hcoord 0).add (integrable_const _)).add (hcoord i₀.succ)
  refine hbound.mono (hullDist_lipschitz hN shift).continuous.aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (by unfold hullDist; exact Metric.infDist_nonneg),
    Real.norm_of_nonneg (by positivity)]
  have hmem : X i₀.succ ∈ hull X := by
    refine ⟨Pi.single i₀ (1 : ℝ), ⟨fun i => ?_, ?_⟩, ?_⟩
    · by_cases h : i = i₀ <;> simp [Pi.single_apply, h]
    · simp
    · simp [barycenter]
  calc hullDist X shift
      ≤ dist (X 0 + shift) (X i₀.succ) := Metric.infDist_le_dist_of_mem hmem
    _ ≤ ‖X 0 + shift‖ + ‖X i₀.succ‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ ‖X 0‖ + ‖shift‖ + ‖X i₀.succ‖ := by linarith [norm_add_le (X 0) shift]

theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N hd hN cov hcov shift
  haveI : IsProbabilityMeasure (joint N cov) := by unfold joint; infer_instance
  have hi0 := hullDist_integrable hN cov 0
  have his := hullDist_integrable hN cov shift
  have hin := hullDist_integrable hN cov (-shift)
  refine ⟨hi0, his, ?_⟩
  have hsym : ∫ X, hullDist X (-shift) ∂(joint N cov) = ∫ X, hullDist X shift ∂(joint N cov) := by
    calc ∫ X, hullDist X (-shift) ∂(joint N cov)
        = ∫ X, hullDist (-X) shift ∂(joint N cov) := by simp_rw [hullDist_neg hN]
      _ = ∫ X, hullDist X shift ∂((joint N cov).map Neg.neg) := by
          rw [integral_map measurable_neg.aemeasurable
            (hullDist_lipschitz hN shift).continuous.aestronglyMeasurable]
      _ = ∫ X, hullDist X shift ∂(joint N cov) := by rw [joint_map_neg]
  have hle : ∫ X, hullDist X 0 ∂(joint N cov) ≤
      ∫ X, (hullDist X shift + hullDist X (-shift)) / 2 ∂(joint N cov) := by
    apply integral_mono hi0 ((his.add hin).div_const 2)
    intro X
    exact hullDist_midpoint hN X shift
  have hcalc : ∫ X, (hullDist X shift + hullDist X (-shift)) / 2 ∂(joint N cov) =
      (∫ X, hullDist X shift ∂(joint N cov) + ∫ X, hullDist X (-shift) ∂(joint N cov)) / 2 := by
    rw [integral_div, integral_add his hin]
  linarith
