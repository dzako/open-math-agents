import OMAStatements.S_mo_444316
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

namespace OMA.S_mo_444316.Proof

noncomputable section

open OMA.S_mo_444316 MeasureTheory Set Filter
open scoped ContDiff Classical

lemma sum_univ_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-! ### 1. Euclidean inner product and generic stereographic sphere atlas -/

def sqNorm {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (x i) ^ 2

def euclDot {K : ℕ} (v w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, v i * w i

lemma sqNorm_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_euclDot {K : ℕ} (x : Fin K → ℝ) : sqNorm x = euclDot x x := by
  simp [sqNorm, euclDot, sq]

lemma sqNorm_pos_of_ne_zero {K : ℕ} {x : Fin K → ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  have hne : ∃ i : Fin K, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma metricInner_one {K : ℕ} (v w : Fin K → ℝ) :
    metricInner (1 : Matrix (Fin K) (Fin K) ℝ) v w = euclDot v w := by
  unfold metricInner euclDot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji
    simp [Matrix.one_apply_ne' hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma contDiff_sqNorm {K : ℕ} : ContDiff ℝ ∞ (sqNorm (K := K)) := by
  unfold sqNorm
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

def sphereSet (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | sqNorm x = 1}

lemma isCompact_sphereSet (d : ℕ) : IsCompact (sphereSet d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq contDiff_sqNorm.continuous continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (d + 1) → ℝ)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : (x i) ^ 2 ≤ 1 := by
      have hle : (x i) ^ 2 ≤ ∑ j : Fin (d + 1), (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      exact hle.trans_eq hx
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i)]

/-- Two stereographic charts `ℝ^d → S^d ⊂ ℝ^{d+1}`:
`α = 0` misses the north pole `(0,…,0,1)`; `α = 1` misses the south pole `(0,…,0,-1)`. -/
def sphereChart (d : ℕ) (α : Fin 2) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun i : Fin d => 2 * u i / (1 + sqNorm u))
    (if α = 0 then (sqNorm u - 1) / (1 + sqNorm u) else (1 - sqNorm u) / (1 + sqNorm u))

def sphereAmb (d : ℕ) (α : Fin 2) : Set (Fin (d + 1) → ℝ) :=
  if α = 0 then {x | x (Fin.last d) < 1} else {x | -1 < x (Fin.last d)}

def sphereInv (d : ℕ) (α : Fin 2) (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i =>
    if α = 0 then x i.castSucc / (1 - x (Fin.last d))
    else x i.castSucc / (1 + x (Fin.last d))

lemma one_add_sqNorm_pos {d : ℕ} (u : Fin d → ℝ) : 0 < 1 + sqNorm u := by
  linarith [sqNorm_nonneg u]

lemma sphereChart_mem_sphereSet (d : ℕ) (α : Fin 2) (u : Fin d → ℝ) :
    sphereChart d α u ∈ sphereSet d := by
  change sqNorm (sphereChart d α u) = 1
  unfold sqNorm sphereChart
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hs : 1 + sqNorm u ≠ 0 := (one_add_sqNorm_pos u).ne'
  have hsum : ∑ i : Fin d, (2 * u i / (1 + sqNorm u)) ^ 2 =
      4 * sqNorm u / (1 + sqNorm u) ^ 2 := by
    have h1 : ∀ i : Fin d, (2 * u i / (1 + sqNorm u)) ^ 2 =
        (4 / (1 + sqNorm u) ^ 2) * (u i) ^ 2 := fun i => by rw [div_pow]; ring
    simp_rw [h1, ← Finset.mul_sum]
    unfold sqNorm; ring
  rw [hsum]
  split_ifs <;> field_simp [hs] <;> ring

lemma sphereChart_mem_amb (d : ℕ) (α : Fin 2) (u : Fin d → ℝ) :
    sphereChart d α u ∈ sphereAmb d α := by
  have hs : 0 < 1 + sqNorm u := one_add_sqNorm_pos u
  unfold sphereAmb sphereChart
  split_ifs with hα
  · change (Fin.snoc _ _ : Fin (d + 1) → ℝ) (Fin.last d) < 1
    simp only [Fin.snoc_last]
    rw [div_lt_one hs]; linarith
  · change -1 < (Fin.snoc _ _ : Fin (d + 1) → ℝ) (Fin.last d)
    simp only [Fin.snoc_last]
    rw [lt_div_iff₀ hs]; linarith

lemma sphereAmb_open (d : ℕ) (α : Fin 2) : IsOpen (sphereAmb d α) := by
  unfold sphereAmb
  split_ifs
  · exact isOpen_lt (continuous_apply (Fin.last d)) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply (Fin.last d))

lemma sphereChart_contDiff (d : ℕ) (α : Fin 2) : ContDiff ℝ ∞ (sphereChart d α) := by
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [sphereChart, Fin.snoc_last]
    split_ifs
    · exact (contDiff_sqNorm.sub contDiff_const).div (contDiff_const.add contDiff_sqNorm)
        fun u => (one_add_sqNorm_pos u).ne'
    · exact (contDiff_const.sub contDiff_sqNorm).div (contDiff_const.add contDiff_sqNorm)
        fun u => (one_add_sqNorm_pos u).ne'
  · intro j
    simp only [sphereChart, Fin.snoc_castSucc]
    exact (contDiff_const.mul (contDiff_apply ℝ ℝ j)).div (contDiff_const.add contDiff_sqNorm)
      fun u => (one_add_sqNorm_pos u).ne'

lemma sphereInv_contDiffOn (d : ℕ) (α : Fin 2) :
    ContDiffOn ℝ ∞ (sphereInv d α) (sphereAmb d α) := by
  rw [contDiffOn_pi]
  intro i
  unfold sphereInv sphereAmb
  split_ifs with hα
  · refine (contDiff_apply ℝ ℝ i.castSucc).contDiffOn.div
      (contDiffOn_const.sub (contDiff_apply ℝ ℝ (Fin.last d)).contDiffOn) ?_
    intro x hx; exact sub_ne_zero.mpr (ne_of_gt hx)
  · refine (contDiff_apply ℝ ℝ i.castSucc).contDiffOn.div
      (contDiffOn_const.add (contDiff_apply ℝ ℝ (Fin.last d)).contDiffOn) ?_
    intro x hx; linarith [show -1 < x (Fin.last d) from hx]

lemma sphere_left_inv (d : ℕ) (α : Fin 2) (u : Fin d → ℝ) :
    sphereInv d α (sphereChart d α u) = u := by
  funext i
  have hs : 1 + sqNorm u ≠ 0 := (one_add_sqNorm_pos u).ne'
  unfold sphereInv sphereChart
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs <;> field_simp [hs] <;> ring

lemma sphere_right_inv (d : ℕ) (α : Fin 2) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ sphereAmb d α ∩ sphereSet d) :
    sphereChart d α (sphereInv d α x) = x := by
  rcases hx with ⟨hamb, hsph⟩
  change sqNorm x = 1 at hsph
  have hsum : (∑ i : Fin d, (x i.castSucc) ^ 2) + (x (Fin.last d)) ^ 2 = 1 := by
    simpa [sqNorm, Fin.sum_univ_castSucc] using hsph
  unfold sphereAmb at hamb
  have hsq0 : x (Fin.last d) < 1 →
      sqNorm (fun i : Fin d => x i.castSucc / (1 - x (Fin.last d))) =
        (1 + x (Fin.last d)) / (1 - x (Fin.last d)) := by
    intro hlt
    have hd : 1 - x (Fin.last d) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    unfold sqNorm
    simp_rw [div_pow, ← Finset.sum_div]
    have hnum : ∑ i : Fin d, (x i.castSucc) ^ 2 = 1 - (x (Fin.last d)) ^ 2 := by linarith
    rw [hnum]; field_simp [hd]; ring
  have hsq1 : -1 < x (Fin.last d) →
      sqNorm (fun i : Fin d => x i.castSucc / (1 + x (Fin.last d))) =
        (1 - x (Fin.last d)) / (1 + x (Fin.last d)) := by
    intro hgt
    have hd : 1 + x (Fin.last d) ≠ 0 := by linarith
    unfold sqNorm
    simp_rw [div_pow, ← Finset.sum_div]
    have hnum : ∑ i : Fin d, (x i.castSucc) ^ 2 = 1 - (x (Fin.last d)) ^ 2 := by linarith
    rw [hnum]; field_simp [hd]; ring
  funext k
  refine Fin.lastCases ?_ ?_ k
  · unfold sphereChart sphereInv
    simp only [Fin.snoc_last]
    split_ifs at hamb ⊢
    · have hd : 1 - x (Fin.last d) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hamb)
      rw [hsq0 hamb]; field_simp [hd]; ring
    · have hd : 1 + x (Fin.last d) ≠ 0 := by linarith [show -1 < x (Fin.last d) from hamb]
      rw [hsq1 hamb]; field_simp [hd]; ring
  · intro j
    unfold sphereChart sphereInv
    simp only [Fin.snoc_castSucc]
    split_ifs at hamb ⊢
    · have hd : 1 - x (Fin.last d) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hamb)
      rw [hsq0 hamb]; field_simp [hd]; ring
    · have hd : 1 + x (Fin.last d) ≠ 0 := by linarith [show -1 < x (Fin.last d) from hamb]
      rw [hsq1 hamb]; field_simp [hd]; ring

lemma sphereChart_image (d : ℕ) (α : Fin 2) :
    sphereChart d α '' Set.univ = sphereAmb d α ∩ sphereSet d := by
  ext x
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ⟨sphereChart_mem_amb d α u, sphereChart_mem_sphereSet d α u⟩
  · intro hx
    exact ⟨sphereInv d α x, Set.mem_univ _, sphere_right_inv d α hx⟩

lemma sphereChart_cover (d : ℕ) :
    (⋃ α : Fin 2, sphereChart d α '' Set.univ) = sphereSet d := by
  ext x
  simp only [Set.mem_iUnion, sphereChart_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨_, _, hx⟩; exact hx
  · intro hx
    by_cases h : x (Fin.last d) < 1
    · exact ⟨0, h, hx⟩
    · refine ⟨1, ?_, hx⟩
      change -1 < x (Fin.last d)
      linarith

lemma isConnected_sphereSet {d : ℕ} (hd : 1 ≤ d) : IsConnected (sphereSet d) := by
  have hc0 : IsConnected (sphereChart d 0 '' Set.univ) :=
    isConnected_univ.image _ (sphereChart_contDiff d 0).continuous.continuousOn
  have hc1 : IsConnected (sphereChart d 1 '' Set.univ) :=
    isConnected_univ.image _ (sphereChart_contDiff d 1).continuous.continuousOn
  have hunion : sphereSet d =
      (sphereChart d 0 '' Set.univ) ∪ (sphereChart d 1 '' Set.univ) := by
    rw [← sphereChart_cover d]
    ext x; simp [Fin.exists_fin_two]
  rw [hunion]
  let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he0 : sqNorm e0 = 1 := by
    unfold sqNorm e0
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsame : sphereChart d 0 e0 = sphereChart d 1 e0 := by
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp [sphereChart, he0]
    · intro j; simp [sphereChart]
  exact hc0.union ⟨sphereChart d 0 e0, ⟨e0, Set.mem_univ _, rfl⟩, ⟨e0, Set.mem_univ _, hsame.symm⟩⟩ hc1

/-- Smooth 1D bump function equal to `1` on `[-9/4, 1/4]` and `0` outside `(-5/2, 1/2)`. -/
def pouBump : ContDiffBump (-1 : ℝ) :=
  ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩

noncomputable def spherePou (d : ℕ) (α : Fin 2) (x : Fin (d + 1) → ℝ) : ℝ :=
  if α = 0 then pouBump (x (Fin.last d)) else 1 - pouBump (x (Fin.last d))

lemma spherePou_contDiff (d : ℕ) (α : Fin 2) : ContDiff ℝ ∞ (spherePou d α) := by
  unfold spherePou
  split_ifs
  · exact pouBump.contDiff.comp (contDiff_apply ℝ ℝ (Fin.last d))
  · exact contDiff_const.sub (pouBump.contDiff.comp (contDiff_apply ℝ ℝ (Fin.last d)))

lemma spherePou_nonneg (d : ℕ) (α : Fin 2) (x : Fin (d + 1) → ℝ) : 0 ≤ spherePou d α x := by
  unfold spherePou
  split_ifs
  · exact pouBump.nonneg
  · linarith [pouBump.le_one (x := x (Fin.last d))]

lemma spherePou_sum (d : ℕ) (x : Fin (d + 1) → ℝ) : ∑ α : Fin 2, spherePou d α x = 1 := by
  simp [Fin.sum_univ_two, spherePou]

lemma spherePou_support_compact (d : ℕ) (α : Fin 2) :
    IsCompact (tsupport (fun u : Fin d → ℝ => spherePou d α (sphereChart d α u))) := by
  have hsub : Function.support (fun u => spherePou d α (sphereChart d α u)) ⊆
      Metric.closedBall (0 : Fin d → ℝ) 2 := by
    intro u hu
    rw [Function.mem_support] at hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hs : 0 < 1 + sqNorm u := one_add_sqNorm_pos u
    have hsq_le : sqNorm u ≤ 4 := by
      by_contra hgt
      push Not at hgt
      unfold spherePou sphereChart at hu
      simp only [Fin.snoc_last] at hu
      split_ifs at hu with hα
      · have hval : (1 / 2 : ℝ) ≤ (sqNorm u - 1) / (1 + sqNorm u) := by
          rw [le_div_iff₀ hs]; linarith
        have hdist : pouBump.rOut ≤ dist ((sqNorm u - 1) / (1 + sqNorm u)) (-1) := by
          rw [Real.dist_eq]
          change (3 / 2 : ℝ) ≤ |(sqNorm u - 1) / (1 + sqNorm u) - (-1)|
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact hu (pouBump.zero_of_le_dist hdist)
      · have hval1 : -1 ≤ (1 - sqNorm u) / (1 + sqNorm u) := by
          rw [le_div_iff₀ hs]; linarith [sqNorm_nonneg u]
        have hval2 : (1 - sqNorm u) / (1 + sqNorm u) ≤ 0 := by
          rw [div_le_iff₀ hs]; linarith
        have hmem : (1 - sqNorm u) / (1 + sqNorm u) ∈ Metric.closedBall (-1 : ℝ) pouBump.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          change |(1 - sqNorm u) / (1 + sqNorm u) - (-1)| ≤ (5 / 4 : ℝ)
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h1 : pouBump ((1 - sqNorm u) / (1 + sqNorm u)) = 1 := pouBump.one_of_mem_closedBall hmem
        exact hu (by linarith)
    have hi : (u i) ^ 2 ≤ 4 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans hsq_le
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (u i)]
  exact (isCompact_closedBall (0 : Fin d → ℝ) 2).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsub Metric.isClosed_closedBall)

lemma spherePou0_eq_one_of_sqNorm_le {d : ℕ} {u : Fin d → ℝ} (hu : sqNorm u ≤ 5 / 3) :
    spherePou d 0 (sphereChart d 0 u) = 1 := by
  have hs : 0 < 1 + sqNorm u := one_add_sqNorm_pos u
  have h1 : -1 ≤ (sqNorm u - 1) / (1 + sqNorm u) := by
    rw [le_div_iff₀ hs]; linarith [sqNorm_nonneg u]
  have h2 : (sqNorm u - 1) / (1 + sqNorm u) ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]; linarith
  have hmem : (sqNorm u - 1) / (1 + sqNorm u) ∈ Metric.closedBall (-1 : ℝ) pouBump.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |(sqNorm u - 1) / (1 + sqNorm u) - (-1)| ≤ (5 / 4 : ℝ)
    rw [abs_of_nonneg (by linarith)]
    linarith
  simpa [spherePou, sphereChart] using pouBump.one_of_mem_closedBall hmem

/-! ### Tangent space lemmas for `sphereChart` -/

lemma sphereChart_fderiv_injective (d : ℕ) (α : Fin 2) (u w : Fin d → ℝ)
    (hw : fderiv ℝ (sphereChart d α) u w = 0) : w = 0 := by
  have hc : DifferentiableAt ℝ (sphereChart d α) u :=
    (sphereChart_contDiff d α).differentiable (by simp) u
  have hi : DifferentiableAt ℝ (sphereInv d α) (sphereChart d α u) :=
    ((sphereInv_contDiffOn d α).differentiableOn (by simp)).differentiableAt
      ((sphereAmb_open d α).mem_nhds (sphereChart_mem_amb d α u))
  have hcomp : fderiv ℝ (sphereInv d α ∘ sphereChart d α) u =
      (fderiv ℝ (sphereInv d α) (sphereChart d α u)).comp (fderiv ℝ (sphereChart d α) u) :=
    fderiv_comp u hi hc
  have hid : sphereInv d α ∘ sphereChart d α = id := funext (sphere_left_inv d α)
  rw [hid, fderiv_id] at hcomp
  have h0 := congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => L w) hcomp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hw, map_zero] at h0
  exact h0

lemma sphereChart_metric_pos (d : ℕ) (α : Fin 2) (u w : Fin d → ℝ) (hw : w ≠ 0) :
    0 < metricInner (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (fderiv ℝ (sphereChart d α) u w) (fderiv ℝ (sphereChart d α) u w) := by
  rw [metricInner_one, ← sqNorm_eq_euclDot]
  refine sqNorm_pos_of_ne_zero fun h0 => hw (sphereChart_fderiv_injective d α u w h0)

lemma sphereChart_dot_fderiv (d : ℕ) (α : Fin 2) (u w : Fin d → ℝ) :
    euclDot (sphereChart d α u) (fderiv ℝ (sphereChart d α) u w) = 0 := by
  have hc : DifferentiableAt ℝ (sphereChart d α) u :=
    (sphereChart_contDiff d α).differentiable (by simp) u
  let γ : ℝ → Fin (d + 1) → ℝ := fun t => sphereChart d α (u + t • w)
  have hγ : HasDerivAt γ (fderiv ℝ (sphereChart d α) u w) 0 := by
    have hline : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    have hc' : HasFDerivAt (sphereChart d α) (fderiv ℝ (sphereChart d α) u) (u + (0 : ℝ) • w) := by
      simpa using hc.hasFDerivAt
    exact hc'.comp_hasDerivAt 0 hline
  have hsq : HasDerivAt (fun t : ℝ => sqNorm (γ t))
      (∑ i : Fin (d + 1), 2 * γ 0 i * (fderiv ℝ (sphereChart d α) u w) i) 0 := by
    unfold sqNorm
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hproj : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i) (γ 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt
    have hi : HasDerivAt (fun t => γ t i) ((fderiv ℝ (sphereChart d α) u w) i) 0 :=
      hproj.comp_hasDerivAt 0 hγ
    have hp := hi.fun_pow 2
    simpa [pow_one, mul_assoc] using hp
  have hconst : (fun t : ℝ => sqNorm (γ t)) = fun _ => (1 : ℝ) := by
    funext t; exact sphereChart_mem_sphereSet d α (u + t • w)
  rw [hconst] at hsq
  have hzero : (∑ i : Fin (d + 1), 2 * γ 0 i * (fderiv ℝ (sphereChart d α) u w) i) = 0 :=
    hsq.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have h2 : 2 * euclDot (sphereChart d α u) (fderiv ℝ (sphereChart d α) u w) = 0 := by
    unfold euclDot
    rw [Finset.mul_sum]
    simpa [γ, mul_assoc] using hzero
  linarith

lemma sphereChart_range_of_dot_zero (d : ℕ) (α : Fin 2) (u : Fin d → ℝ)
    {v : Fin (d + 1) → ℝ} (hv : euclDot (sphereChart d α u) v = 0) :
    ∃ w : Fin d → ℝ, fderiv ℝ (sphereChart d α) u w = v := by
  let y := sphereChart d α u
  have hy : sqNorm y = 1 := sphereChart_mem_sphereSet d α u
  let s : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2 * sqNorm v)
  let γ : ℝ → Fin (d + 1) → ℝ := fun t => (s t)⁻¹ • (y + t • v)
  have hs_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 * sqNorm v := fun t => by
    nlinarith [sq_nonneg t, sqNorm_nonneg v]
  have hs0 : s 0 = 1 := by simp [s]
  have hs_deriv : HasDerivAt s 0 0 := by
    have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * sqNorm v) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      simpa using (h1.mul_const (sqNorm v)).const_add 1
    have hsq := hinner.sqrt (by norm_num)
    simpa [s] using hsq
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hinv : HasDerivAt (fun t => (s t)⁻¹) 0 0 := by
      have h := hs_deriv.fun_inv (by rw [hs0]; norm_num)
      simpa [hs0] using h
    have hlin : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hsm := hinv.fun_smul hlin
    simpa [γ, hs0] using hsm
  have hγ_sph : ∀ t : ℝ, γ t ∈ sphereSet d := by
    intro t
    change sqNorm (γ t) = 1
    unfold sqNorm γ
    have h1 : ∀ i : Fin (d + 1), ((s t)⁻¹ * (y i + t * v i)) ^ 2 =
        ((s t)⁻¹) ^ 2 * ((y i) ^ 2 + 2 * t * (y i * v i) + t ^ 2 * (v i) ^ 2) := fun i => by ring
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    have hdot : ∑ i : Fin (d + 1), y i * v i = 0 := hv
    have hy' : ∑ i : Fin (d + 1), (y i) ^ 2 = 1 := hy
    have hv' : ∑ i : Fin (d + 1), (v i) ^ 2 = sqNorm v := rfl
    rw [hy', hdot, hv']
    have hsq : (s t) ^ 2 = 1 + t ^ 2 * sqNorm v := Real.sq_sqrt (hs_pos t).le
    have hne : s t ≠ 0 := (Real.sqrt_pos.mpr (hs_pos t)).ne'
    field_simp [hne]
    nlinarith [hsq]
  have hγ0 : γ 0 = y := by simp [γ, hs0]
  have hγ_amb : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ sphereAmb d α :=
    hγ_deriv.continuousAt.eventually ((sphereAmb_open d α).mem_nhds (by rw [hγ0]; exact sphereChart_mem_amb d α u))
  have hcomp_eq : (fun t => sphereChart d α (sphereInv d α (γ t))) =ᶠ[nhds 0] γ := by
    filter_upwards [hγ_amb] with t ht
    exact sphere_right_inv d α ⟨ht, hγ_sph t⟩
  have hinv_diff : DifferentiableAt ℝ (sphereInv d α) y :=
    ((sphereInv_contDiffOn d α).differentiableOn (by simp)).differentiableAt
      ((sphereAmb_open d α).mem_nhds (sphereChart_mem_amb d α u))
  have hch_diff : DifferentiableAt ℝ (sphereChart d α) u :=
    (sphereChart_contDiff d α).differentiable (by simp) u
  have hinv_γ : HasDerivAt (fun t => sphereInv d α (γ t)) (fderiv ℝ (sphereInv d α) y v) 0 := by
    have hinv' : HasFDerivAt (sphereInv d α) (fderiv ℝ (sphereInv d α) y) (γ 0) := by
      rw [hγ0]; exact hinv_diff.hasFDerivAt
    exact hinv'.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hleft : HasDerivAt (fun t => sphereChart d α (sphereInv d α (γ t)))
      (fderiv ℝ (sphereChart d α) u (fderiv ℝ (sphereInv d α) y v)) 0 := by
    have hinv0 : sphereInv d α (γ 0) = u := by rw [hγ0]; exact sphere_left_inv d α u
    have hch' : HasFDerivAt (sphereChart d α) (fderiv ℝ (sphereChart d α) u) (sphereInv d α (γ 0)) := by
      rw [hinv0]; exact hch_diff.hasFDerivAt
    exact hch'.comp_hasDerivAt (0 : ℝ) hinv_γ
  have hright : HasDerivAt (fun t => sphereChart d α (sphereInv d α (γ t))) v 0 :=
    hγ_deriv.congr_of_eventuallyEq hcomp_eq
  exact ⟨fderiv ℝ (sphereInv d α) y v, hleft.unique hright⟩

/-! ### 2. Almost complex structures `J3` on `S²` and `J7` on `S⁶` -/

def J3 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match i, j with
    | 0, 1 => p 2  | 0, 2 => -p 1
    | 1, 0 => -p 2 | 1, 2 => p 0
    | 2, 0 => p 1  | 2, 1 => -p 0
    | _, _ => 0

def J7 (y : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j =>
    match i, j with
    | 0, 1 => y 2  | 0, 2 => -y 1 | 0, 3 => y 4  | 0, 4 => -y 3 | 0, 5 => -y 6 | 0, 6 => y 5
    | 1, 0 => -y 2 | 1, 2 => y 0  | 1, 3 => y 5  | 1, 4 => y 6  | 1, 5 => -y 3 | 1, 6 => -y 4
    | 2, 0 => y 1  | 2, 1 => -y 0 | 2, 3 => y 6  | 2, 4 => -y 5 | 2, 5 => y 4  | 2, 6 => -y 3
    | 3, 0 => -y 4 | 3, 1 => -y 5 | 3, 2 => -y 6 | 3, 4 => y 0  | 3, 5 => y 1  | 3, 6 => y 2
    | 4, 0 => y 3  | 4, 1 => -y 6 | 4, 2 => y 5  | 4, 3 => -y 0 | 4, 5 => -y 2 | 4, 6 => y 1
    | 5, 0 => y 6  | 5, 1 => y 3  | 5, 2 => -y 4 | 5, 3 => -y 1 | 5, 4 => y 2  | 5, 6 => -y 0
    | 6, 0 => -y 5 | 6, 1 => y 4  | 6, 2 => y 3  | 6, 3 => -y 2 | 6, 4 => -y 1 | 6, 5 => y 0
    | _, _ => 0

lemma J3_mulVec_0 (p v : Fin 3 → ℝ) : (J3 p).mulVec v 0 = p 2 * v 1 - p 1 * v 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change 0 * v 0 + p 2 * v 1 + -p 1 * v 2 = _; ring
lemma J3_mulVec_1 (p v : Fin 3 → ℝ) : (J3 p).mulVec v 1 = -p 2 * v 0 + p 0 * v 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change -p 2 * v 0 + 0 * v 1 + p 0 * v 2 = _; ring
lemma J3_mulVec_2 (p v : Fin 3 → ℝ) : (J3 p).mulVec v 2 = p 1 * v 0 - p 0 * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change p 1 * v 0 + -p 0 * v 1 + 0 * v 2 = _; ring

lemma J7_mulVec_0 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 0 = y 2 * v 1 - y 1 * v 2 + y 4 * v 3 - y 3 * v 4 - y 6 * v 5 + y 5 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change 0 * v 0 + y 2 * v 1 + -y 1 * v 2 + y 4 * v 3 + -y 3 * v 4 + -y 6 * v 5 + y 5 * v 6 = _; ring
lemma J7_mulVec_1 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 1 = -y 2 * v 0 + y 0 * v 2 + y 5 * v 3 + y 6 * v 4 - y 3 * v 5 - y 4 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change -y 2 * v 0 + 0 * v 1 + y 0 * v 2 + y 5 * v 3 + y 6 * v 4 + -y 3 * v 5 + -y 4 * v 6 = _; ring
lemma J7_mulVec_2 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 2 = y 1 * v 0 - y 0 * v 1 + y 6 * v 3 - y 5 * v 4 + y 4 * v 5 - y 3 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change y 1 * v 0 + -y 0 * v 1 + 0 * v 2 + y 6 * v 3 + -y 5 * v 4 + y 4 * v 5 + -y 3 * v 6 = _; ring
lemma J7_mulVec_3 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 3 = -y 4 * v 0 - y 5 * v 1 - y 6 * v 2 + y 0 * v 4 + y 1 * v 5 + y 2 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change -y 4 * v 0 + -y 5 * v 1 + -y 6 * v 2 + 0 * v 3 + y 0 * v 4 + y 1 * v 5 + y 2 * v 6 = _; ring
lemma J7_mulVec_4 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 4 = y 3 * v 0 - y 6 * v 1 + y 5 * v 2 - y 0 * v 3 - y 2 * v 5 + y 1 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change y 3 * v 0 + -y 6 * v 1 + y 5 * v 2 + -y 0 * v 3 + 0 * v 4 + -y 2 * v 5 + y 1 * v 6 = _; ring
lemma J7_mulVec_5 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 5 = y 6 * v 0 + y 3 * v 1 - y 4 * v 2 - y 1 * v 3 + y 2 * v 4 - y 0 * v 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change y 6 * v 0 + y 3 * v 1 + -y 4 * v 2 + -y 1 * v 3 + y 2 * v 4 + 0 * v 5 + -y 0 * v 6 = _; ring
lemma J7_mulVec_6 (y v : Fin 7 → ℝ) :
    (J7 y).mulVec v 6 = -y 5 * v 0 + y 4 * v 1 + y 3 * v 2 - y 2 * v 3 - y 1 * v 4 + y 0 * v 5 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven]
  change -y 5 * v 0 + y 4 * v 1 + y 3 * v 2 + -y 2 * v 3 + -y 1 * v 4 + y 0 * v 5 + 0 * v 6 = _; ring

lemma J3_smooth (i j : Fin 3) : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => J3 p i j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (by change ContDiff ℝ ∞ (fun _ : Fin 3 → ℝ => (0 : ℝ)); exact contDiff_const)
    | exact (by change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => p _); exact contDiff_apply ℝ ℝ _)
    | exact (by change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => -p _); exact (contDiff_apply ℝ ℝ _).neg)

lemma J7_smooth (i j : Fin 7) : ContDiff ℝ ∞ (fun y : Fin 7 → ℝ => J7 y i j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (by change ContDiff ℝ ∞ (fun _ : Fin 7 → ℝ => (0 : ℝ)); exact contDiff_const)
    | exact (by change ContDiff ℝ ∞ (fun y : Fin 7 → ℝ => y _); exact contDiff_apply ℝ ℝ _)
    | exact (by change ContDiff ℝ ∞ (fun y : Fin 7 → ℝ => -y _); exact (contDiff_apply ℝ ℝ _).neg)

lemma J3_dot_self (p v : Fin 3 → ℝ) : euclDot p ((J3 p).mulVec v) = 0 := by
  simp only [euclDot, Fin.sum_univ_three, J3_mulVec_0, J3_mulVec_1, J3_mulVec_2]
  ring

lemma J3_sq {p v : Fin 3 → ℝ} (hp : sqNorm p = 1) (hv : euclDot p v = 0) :
    (J3 p).mulVec ((J3 p).mulVec v) = -v := by
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by simpa [sqNorm, Fin.sum_univ_three] using hp
  have hv' : p 0 * v 0 + p 1 * v 1 + p 2 * v 2 = 0 := by simpa [euclDot, Fin.sum_univ_three] using hv
  funext i
  fin_cases i
  · change (J3 p).mulVec ((J3 p).mulVec v) 0 = -v 0
    rw [J3_mulVec_0, J3_mulVec_1, J3_mulVec_2]; linear_combination -v 0 * hp' + p 0 * hv'
  · change (J3 p).mulVec ((J3 p).mulVec v) 1 = -v 1
    rw [J3_mulVec_1, J3_mulVec_0, J3_mulVec_2]; linear_combination -v 1 * hp' + p 1 * hv'
  · change (J3 p).mulVec ((J3 p).mulVec v) 2 = -v 2
    rw [J3_mulVec_2, J3_mulVec_0, J3_mulVec_1]; linear_combination -v 2 * hp' + p 2 * hv'

lemma J3_hermitian {p v₁ v₂ : Fin 3 → ℝ} (hp : sqNorm p = 1)
    (h1 : euclDot p v₁ = 0) (_ : euclDot p v₂ = 0) :
    euclDot ((J3 p).mulVec v₁) ((J3 p).mulVec v₂) = euclDot v₁ v₂ := by
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by simpa [sqNorm, Fin.sum_univ_three] using hp
  have h1' : p 0 * v₁ 0 + p 1 * v₁ 1 + p 2 * v₁ 2 = 0 := by simpa [euclDot, Fin.sum_univ_three] using h1
  simp only [euclDot, Fin.sum_univ_three, J3_mulVec_0, J3_mulVec_1, J3_mulVec_2]
  linear_combination (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 + v₁ 2 * v₂ 2) * hp' -
    (p 0 * v₂ 0 + p 1 * v₂ 1 + p 2 * v₂ 2) * h1'

lemma J7_dot_self (y v : Fin 7 → ℝ) : euclDot y ((J7 y).mulVec v) = 0 := by
  simp only [euclDot, sum_univ_seven, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2,
    J7_mulVec_3, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
  ring

lemma J7_sq {y v : Fin 7 → ℝ} (hy : sqNorm y = 1) (hv : euclDot y v = 0) :
    (J7 y).mulVec ((J7 y).mulVec v) = -v := by
  have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 = 1 := by
    simpa [sqNorm, sum_univ_seven] using hy
  have hv' : y 0 * v 0 + y 1 * v 1 + y 2 * v 2 + y 3 * v 3 + y 4 * v 4 + y 5 * v 5 + y 6 * v 6 = 0 := by
    simpa [euclDot, sum_univ_seven] using hv
  funext i
  fin_cases i
  · change (J7 y).mulVec ((J7 y).mulVec v) 0 = -v 0
    rw [J7_mulVec_0, J7_mulVec_1, J7_mulVec_2, J7_mulVec_3, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
    linear_combination -v 0 * hy' + y 0 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 1 = -v 1
    rw [J7_mulVec_1, J7_mulVec_0, J7_mulVec_2, J7_mulVec_3, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
    linear_combination -v 1 * hy' + y 1 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 2 = -v 2
    rw [J7_mulVec_2, J7_mulVec_0, J7_mulVec_1, J7_mulVec_3, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
    linear_combination -v 2 * hy' + y 2 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 3 = -v 3
    rw [J7_mulVec_3, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
    linear_combination -v 3 * hy' + y 3 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 4 = -v 4
    rw [J7_mulVec_4, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2, J7_mulVec_3, J7_mulVec_5, J7_mulVec_6]
    linear_combination -v 4 * hy' + y 4 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 5 = -v 5
    rw [J7_mulVec_5, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2, J7_mulVec_3, J7_mulVec_4, J7_mulVec_6]
    linear_combination -v 5 * hy' + y 5 * hv'
  · change (J7 y).mulVec ((J7 y).mulVec v) 6 = -v 6
    rw [J7_mulVec_6, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2, J7_mulVec_3, J7_mulVec_4, J7_mulVec_5]
    linear_combination -v 6 * hy' + y 6 * hv'

lemma J7_hermitian {y v₁ v₂ : Fin 7 → ℝ} (hy : sqNorm y = 1)
    (h1 : euclDot y v₁ = 0) (_ : euclDot y v₂ = 0) :
    euclDot ((J7 y).mulVec v₁) ((J7 y).mulVec v₂) = euclDot v₁ v₂ := by
  have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 = 1 := by
    simpa [sqNorm, sum_univ_seven] using hy
  have h1' : y 0 * v₁ 0 + y 1 * v₁ 1 + y 2 * v₁ 2 + y 3 * v₁ 3 + y 4 * v₁ 4 + y 5 * v₁ 5 + y 6 * v₁ 6 = 0 := by
    simpa [euclDot, sum_univ_seven] using h1
  simp only [euclDot, sum_univ_seven, J7_mulVec_0, J7_mulVec_1, J7_mulVec_2,
    J7_mulVec_3, J7_mulVec_4, J7_mulVec_5, J7_mulVec_6]
  linear_combination
    (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 + v₁ 2 * v₂ 2 + v₁ 3 * v₂ 3 + v₁ 4 * v₂ 4 + v₁ 5 * v₂ 5 + v₁ 6 * v₂ 6) * hy' -
    (y 0 * v₂ 0 + y 1 * v₂ 1 + y 2 * v₂ 2 + y 3 * v₂ 3 + y 4 * v₂ 4 + y 5 * v₂ 5 + y 6 * v₂ 6) * h1'

/-- The Riemann sphere `(S², g_round, J_S²)`. -/
abbrev S2 : CompactAlmostHermitian 3 2 where
  carrier := sphereSet 2
  compact := isCompact_sphereSet 2
  connected := isConnected_sphereSet (by norm_num)
  nbhd := Set.univ
  nbhd_open := isOpen_univ
  carrier_sub_nbhd := Set.subset_univ _
  numCharts := 2
  dom := fun _ => Set.univ
  dom_open := fun _ => isOpen_univ
  chart := sphereChart 2
  chart_smooth := fun α => (sphereChart_contDiff 2 α).contDiffOn
  chart_mapsTo := fun α u _ => sphereChart_mem_sphereSet 2 α u
  chart_cover := sphereChart_cover 2
  ambientOpen := sphereAmb 2
  ambientOpen_open := sphereAmb_open 2
  chart_image := sphereChart_image 2
  invChart := sphereInv 2
  invChart_smooth := sphereInv_contDiffOn 2
  left_inv := fun α u _ => sphere_left_inv 2 α u
  right_inv := fun α _ hx => sphere_right_inv 2 α hx
  metric := fun _ => 1
  metric_smooth := fun _ _ => contDiffOn_const
  metric_symm := fun _ _ i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  metric_pos := fun α u _ w hw => sphereChart_metric_pos 2 α u w hw
  J := J3
  J_smooth := fun i j => (J3_smooth i j).contDiffOn
  J_maps_tangent := fun α u _ w => by
    rcases sphereChart_range_of_dot_zero 2 α u (J3_dot_self _ _) with ⟨w', hw'⟩
    exact ⟨w', hw'.symm⟩
  J_sq := fun α u _ w =>
    J3_sq (sphereChart_mem_sphereSet 2 α u) (sphereChart_dot_fderiv 2 α u w)
  J_hermitian := fun α u _ w₁ w₂ => by
    simp only [metricInner_one]
    exact J3_hermitian (sphereChart_mem_sphereSet 2 α u)
      (sphereChart_dot_fderiv 2 α u w₁) (sphereChart_dot_fderiv 2 α u w₂)
  pou := spherePou 2
  pou_smooth := fun α => (spherePou_contDiff 2 α).contDiffOn
  pou_nonneg := fun α x _ => spherePou_nonneg 2 α x
  pou_sum := fun x _ => spherePou_sum 2 x
  pou_support := fun α => ⟨by simpa using spherePou_support_compact 2 α, Set.subset_univ _⟩

/-- The octonionic 6-sphere `(S⁶, g_round, J_S⁶)`. -/
abbrev S6 : CompactAlmostHermitian 7 6 where
  carrier := sphereSet 6
  compact := isCompact_sphereSet 6
  connected := isConnected_sphereSet (by norm_num)
  nbhd := Set.univ
  nbhd_open := isOpen_univ
  carrier_sub_nbhd := Set.subset_univ _
  numCharts := 2
  dom := fun _ => Set.univ
  dom_open := fun _ => isOpen_univ
  chart := sphereChart 6
  chart_smooth := fun α => (sphereChart_contDiff 6 α).contDiffOn
  chart_mapsTo := fun α u _ => sphereChart_mem_sphereSet 6 α u
  chart_cover := sphereChart_cover 6
  ambientOpen := sphereAmb 6
  ambientOpen_open := sphereAmb_open 6
  chart_image := sphereChart_image 6
  invChart := sphereInv 6
  invChart_smooth := sphereInv_contDiffOn 6
  left_inv := fun α u _ => sphere_left_inv 6 α u
  right_inv := fun α _ hx => sphere_right_inv 6 α hx
  metric := fun _ => 1
  metric_smooth := fun _ _ => contDiffOn_const
  metric_symm := fun _ _ i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  metric_pos := fun α u _ w hw => sphereChart_metric_pos 6 α u w hw
  J := J7
  J_smooth := fun i j => (J7_smooth i j).contDiffOn
  J_maps_tangent := fun α u _ w => by
    rcases sphereChart_range_of_dot_zero 6 α u (J7_dot_self _ _) with ⟨w', hw'⟩
    exact ⟨w', hw'.symm⟩
  J_sq := fun α u _ w =>
    J7_sq (sphereChart_mem_sphereSet 6 α u) (sphereChart_dot_fderiv 6 α u w)
  J_hermitian := fun α u _ w₁ w₂ => by
    simp only [metricInner_one]
    exact J7_hermitian (sphereChart_mem_sphereSet 6 α u)
      (sphereChart_dot_fderiv 6 α u w₁) (sphereChart_dot_fderiv 6 α u w₂)
  pou := spherePou 6
  pou_smooth := fun α => (spherePou_contDiff 6 α).contDiffOn
  pou_nonneg := fun α x _ => spherePou_nonneg 6 α x
  pou_sum := fun x _ => spherePou_sum 6 x
  pou_support := fun α => ⟨by simpa using spherePou_support_compact 6 α, Set.subset_univ _⟩

/-! ### 3. Explicit derivatives and pullback metric on `S²` -/

lemma sqNorm_fin2 (u : Fin 2 → ℝ) : sqNorm u = u 0 ^ 2 + u 1 ^ 2 := by
  simp [sqNorm, Fin.sum_univ_two]

lemma sphereChart2_coord0 (α : Fin 2) (u : Fin 2 → ℝ) :
    sphereChart 2 α u 0 = 2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
  change sphereChart 2 α u (0 : Fin 2).castSucc = _
  rw [sphereChart, Fin.snoc_castSucc, sqNorm_fin2, add_assoc]

lemma sphereChart2_coord1 (α : Fin 2) (u : Fin 2 → ℝ) :
    sphereChart 2 α u 1 = 2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
  change sphereChart 2 α u (1 : Fin 2).castSucc = _
  rw [sphereChart, Fin.snoc_castSucc, sqNorm_fin2, add_assoc]

lemma sphereChart2_coord2 (α : Fin 2) (u : Fin 2 → ℝ) :
    sphereChart 2 α u 2 =
      if α = 0 then (u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + u 0 ^ 2 + u 1 ^ 2)
      else (1 - (u 0 ^ 2 + u 1 ^ 2)) / (1 + u 0 ^ 2 + u 1 ^ 2) := by
  change sphereChart 2 α u (Fin.last 2) = _
  rw [sphereChart, Fin.snoc_last, sqNorm_fin2, add_assoc]

lemma chartBasis_S2_comp_deriv (α : Fin 2) (u : Fin 2 → ℝ) (k : Fin 2) (i : Fin 3) :
    chartBasis S2 α u k i =
      deriv (fun t : ℝ => sphereChart 2 α (u + t • Pi.single k (1 : ℝ)) i) 0 := by
  have hdiff : DifferentiableAt ℝ (sphereChart 2 α) u :=
    (sphereChart_contDiff 2 α).differentiable (by simp) u
  have hline : HasDerivAt (fun t : ℝ => u + t • Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add u
  have hdiff' : HasFDerivAt (sphereChart 2 α) (fderiv ℝ (sphereChart 2 α) u)
      (u + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have h1 := hdiff'.comp_hasDerivAt 0 hline
  have hproj : HasFDerivAt (fun x : Fin 3 → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
      ((sphereChart 2 α ∘ fun t : ℝ => u + t • Pi.single k (1 : ℝ)) 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have h2 := hproj.comp_hasDerivAt 0 h1
  exact h2.deriv.symm

lemma chartBasis_S2_0 (α : Fin 2) (u : Fin 2 → ℝ) :
    chartBasis S2 α u 0 =
      (let s := 1 + u 0 ^ 2 + u 1 ^ 2
       ![2 * (1 - u 0 ^ 2 + u 1 ^ 2) / s ^ 2,
         -4 * u 0 * u 1 / s ^ 2,
         if α = 0 then 4 * u 0 / s ^ 2 else -4 * u 0 / s ^ 2]) := by
  have hs : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hd_s0 : HasDerivAt (fun t : ℝ => 1 + (u 0 + t) ^ 2 + u 1 ^ 2) (2 * u 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2) (2 * u 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).fun_pow 2
    simpa using (h1.const_add 1).add_const (u 1 ^ 2)
  have hc0 : chartBasis S2 α u 0 0 =
      2 * (1 - u 0 ^ 2 + u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 0 (1 : ℝ)) 0) =
        fun t => (2 * (u 0 + t)) / (1 + (u 0 + t) ^ 2 + u 1 ^ 2) := by
      funext t; rw [sphereChart2_coord0]; simp
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => 2 * (u 0 + t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).const_mul 2
    rw [(hd1.fun_div hd_s0 (by simpa using hs)).deriv]
    simp only [add_zero]; field_simp [hs]; ring
  have hc1 : chartBasis S2 α u 0 1 =
      -4 * u 0 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 0 (1 : ℝ)) 1) =
        fun t => (2 * u 1) / (1 + (u 0 + t) ^ 2 + u 1 ^ 2) := by
      funext t; rw [sphereChart2_coord1]; simp
    rw [hfn]
    have hd1 : HasDerivAt (fun _ : ℝ => 2 * u 1) 0 0 := hasDerivAt_const 0 _
    rw [(hd1.fun_div hd_s0 (by simpa using hs)).deriv]
    simp only [add_zero]; field_simp [hs]; ring
  have hc2 : chartBasis S2 α u 0 2 =
      if α = 0 then 4 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2
      else -4 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    split_ifs with hα
    · have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 0 (1 : ℝ)) 2) =
          fun t => ((u 0 + t) ^ 2 + u 1 ^ 2 - 1) / (1 + (u 0 + t) ^ 2 + u 1 ^ 2) := by
        funext t; rw [sphereChart2_coord2, if_pos hα]; simp
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2 + u 1 ^ 2 - 1) (2 * u 0) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2) (2 * u 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).fun_pow 2
        simpa using (h1.add_const (u 1 ^ 2)).sub_const 1
      rw [(hd1.fun_div hd_s0 (by simpa using hs)).deriv]
      simp only [add_zero]; field_simp [hs]; ring
    · have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 0 (1 : ℝ)) 2) =
          fun t => (1 - ((u 0 + t) ^ 2 + u 1 ^ 2)) / (1 + (u 0 + t) ^ 2 + u 1 ^ 2) := by
        funext t; rw [sphereChart2_coord2, if_neg hα]; simp
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => 1 - ((u 0 + t) ^ 2 + u 1 ^ 2)) (-(2 * u 0)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2) (2 * u 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).fun_pow 2
        simpa using (h1.add_const (u 1 ^ 2)).const_sub 1
      rw [(hd1.fun_div hd_s0 (by simpa using hs)).deriv]
      simp only [add_zero]; field_simp [hs]; ring
  funext i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

lemma chartBasis_S2_1 (α : Fin 2) (u : Fin 2 → ℝ) :
    chartBasis S2 α u 1 =
      (let s := 1 + u 0 ^ 2 + u 1 ^ 2
       ![-4 * u 0 * u 1 / s ^ 2,
         2 * (1 + u 0 ^ 2 - u 1 ^ 2) / s ^ 2,
         if α = 0 then 4 * u 1 / s ^ 2 else -4 * u 1 / s ^ 2]) := by
  have hs : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hd_s1 : HasDerivAt (fun t : ℝ => 1 + u 0 ^ 2 + (u 1 + t) ^ 2) (2 * u 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (u 1 + t) ^ 2) (2 * u 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).fun_pow 2
    simpa using h1.const_add (1 + u 0 ^ 2)
  have hc0 : chartBasis S2 α u 1 0 =
      -4 * u 0 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 1 (1 : ℝ)) 0) =
        fun t => (2 * u 0) / (1 + u 0 ^ 2 + (u 1 + t) ^ 2) := by
      funext t; rw [sphereChart2_coord0]; simp
    rw [hfn]
    have hd1 : HasDerivAt (fun _ : ℝ => 2 * u 0) 0 0 := hasDerivAt_const 0 _
    rw [(hd1.fun_div hd_s1 (by simpa using hs)).deriv]
    simp only [add_zero]; field_simp [hs]; ring
  have hc1 : chartBasis S2 α u 1 1 =
      2 * (1 + u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 1 (1 : ℝ)) 1) =
        fun t => (2 * (u 1 + t)) / (1 + u 0 ^ 2 + (u 1 + t) ^ 2) := by
      funext t; rw [sphereChart2_coord1]; simp
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => 2 * (u 1 + t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).const_mul 2
    rw [(hd1.fun_div hd_s1 (by simpa using hs)).deriv]
    simp only [add_zero]; field_simp [hs]; ring
  have hc2 : chartBasis S2 α u 1 2 =
      if α = 0 then 4 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2
      else -4 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [chartBasis_S2_comp_deriv]
    split_ifs with hα
    · have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 1 (1 : ℝ)) 2) =
          fun t => (u 0 ^ 2 + (u 1 + t) ^ 2 - 1) / (1 + u 0 ^ 2 + (u 1 + t) ^ 2) := by
        funext t; rw [sphereChart2_coord2, if_pos hα]; simp
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => u 0 ^ 2 + (u 1 + t) ^ 2 - 1) (2 * u 1) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (u 1 + t) ^ 2) (2 * u 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).fun_pow 2
        simpa using (h1.const_add (u 0 ^ 2)).sub_const 1
      rw [(hd1.fun_div hd_s1 (by simpa using hs)).deriv]
      simp only [add_zero]; field_simp [hs]; ring
    · have hfn : (fun t : ℝ => sphereChart 2 α (u + t • Pi.single 1 (1 : ℝ)) 2) =
          fun t => (1 - (u 0 ^ 2 + (u 1 + t) ^ 2)) / (1 + u 0 ^ 2 + (u 1 + t) ^ 2) := by
        funext t; rw [sphereChart2_coord2, if_neg hα]; simp
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => 1 - (u 0 ^ 2 + (u 1 + t) ^ 2)) (-(2 * u 1)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (u 1 + t) ^ 2) (2 * u 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).fun_pow 2
        simpa using (h1.const_add (u 0 ^ 2)).const_sub 1
      rw [(hd1.fun_div hd_s1 (by simpa using hs)).deriv]
      simp only [add_zero]; field_simp [hs]; ring
  funext i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

lemma chartBasis_S2_eq (α : Fin 2) (u : Fin 2 → ℝ) :
    chartBasis S2 α u 0 =
      (let s := 1 + u 0 ^ 2 + u 1 ^ 2
       ![2 * (1 - u 0 ^ 2 + u 1 ^ 2) / s ^ 2,
         -4 * u 0 * u 1 / s ^ 2,
         if α = 0 then 4 * u 0 / s ^ 2 else -4 * u 0 / s ^ 2]) ∧
    chartBasis S2 α u 1 =
      (let s := 1 + u 0 ^ 2 + u 1 ^ 2
       ![-4 * u 0 * u 1 / s ^ 2,
         2 * (1 + u 0 ^ 2 - u 1 ^ 2) / s ^ 2,
         if α = 0 then 4 * u 1 / s ^ 2 else -4 * u 1 / s ^ 2]) :=
  ⟨chartBasis_S2_0 α u, chartBasis_S2_1 α u⟩

lemma pullbackMetric_S2 (α : Fin 2) (u : Fin 2 → ℝ) :
    let s := 1 + u 0 ^ 2 + u 1 ^ 2
    pullbackMetric S2 α u 0 0 = 4 / s ^ 2 ∧
    pullbackMetric S2 α u 1 1 = 4 / s ^ 2 ∧
    pullbackMetric S2 α u 0 1 = 0 ∧
    pullbackMetric S2 α u 1 0 = 0 := by
  have hs : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  obtain ⟨hb0, hb1⟩ := chartBasis_S2_eq α u
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pullbackMetric, Matrix.of_apply, metricInner_one, euclDot, Fin.sum_univ_three]
    rw [hb0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> field_simp [hs] <;> ring
  · simp only [pullbackMetric, Matrix.of_apply, metricInner_one, euclDot, Fin.sum_univ_three]
    rw [hb1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> field_simp [hs] <;> ring
  · simp only [pullbackMetric, Matrix.of_apply, metricInner_one, euclDot, Fin.sum_univ_three]
    rw [hb0, hb1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> field_simp [hs] <;> ring
  · simp only [pullbackMetric, Matrix.of_apply, metricInner_one, euclDot, Fin.sum_univ_three]
    rw [hb0, hb1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> field_simp [hs] <;> ring

lemma hsNormSq_mul_sqrt_det_S2 (f : (Fin 3 → ℝ) → (Fin 7 → ℝ))
    (α : Fin 2) (u : Fin 2 → ℝ) (A : Fin 2 → Fin 7 → ℝ) :
    hsNormSq S2 S6 f α u A * Real.sqrt (pullbackDet S2 α u) =
      sqNorm (A 0) + sqNorm (A 1) := by
  have hs_pos : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hs : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := hs_pos.ne'
  obtain ⟨h00, h11, h01, h10⟩ := pullbackMetric_S2 α u
  have hdet : pullbackDet S2 α u = (4 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2) ^ 2 := by
    unfold pullbackDet; dsimp only; rw [h00, h11, h01, h10]; ring
  have hsqrt : Real.sqrt (pullbackDet S2 α u) = 4 / (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    rw [hdet, Real.sqrt_sq (by positivity)]
  have hinv00 : pullbackInv S2 α u 0 0 = (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 / 4 := by
    simp only [pullbackInv, Matrix.of_apply]; rw [h11, hdet]; field_simp [hs]
  have hinv11 : pullbackInv S2 α u 1 1 = (1 + u 0 ^ 2 + u 1 ^ 2) ^ 2 / 4 := by
    simp only [pullbackInv, Matrix.of_apply]; rw [h00, hdet]; field_simp [hs]
  have hinv01 : pullbackInv S2 α u 0 1 = 0 := by
    simp only [pullbackInv, Matrix.of_apply]; rw [h01]; simp
  have hinv10 : pullbackInv S2 α u 1 0 = 0 := by
    simp only [pullbackInv, Matrix.of_apply]; rw [h10]; simp
  unfold hsNormSq
  dsimp only
  simp only [Fin.sum_univ_two, hinv00, hinv11, hinv01, hinv10, zero_mul, add_zero, zero_add,
    metricInner_one, ← sqNorm_eq_euclDot, hsqrt]
  field_simp [hs]

lemma J3_chartBasis0 (u : Fin 2 → ℝ) :
    (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 0) = chartBasis S2 0 u 1 ∧
    (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 1) = -chartBasis S2 0 u 0 := by
  have hs : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  obtain ⟨hb0, hb1⟩ := chartBasis_S2_eq 0 u
  have hc0 : sphereChart 2 0 u 0 = 2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) := sphereChart2_coord0 0 u
  have hc1 : sphereChart 2 0 u 1 = 2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) := sphereChart2_coord1 0 u
  have hc2 : sphereChart 2 0 u 2 = (u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + u 0 ^ 2 + u 1 ^ 2) := by
    rw [sphereChart2_coord2, if_pos rfl]
  constructor
  · funext i
    fin_cases i
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 0) 0 = chartBasis S2 0 u 1 0
      rw [J3_mulVec_0, hb0, hb1, hc1, hc2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 0) 1 = chartBasis S2 0 u 1 1
      rw [J3_mulVec_1, hb0, hb1, hc0, hc2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 0) 2 = chartBasis S2 0 u 1 2
      rw [J3_mulVec_2, hb0, hb1, hc0, hc1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring
  · funext i
    fin_cases i
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 1) 0 = -chartBasis S2 0 u 0 0
      rw [J3_mulVec_0, hb0, hb1, hc1, hc2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 1) 1 = -chartBasis S2 0 u 0 1
      rw [J3_mulVec_1, hb0, hb1, hc0, hc2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring
    · change (J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u 1) 2 = -chartBasis S2 0 u 0 2
      rw [J3_mulVec_2, hb0, hb1, hc0, hc1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
      field_simp [hs]; ring

def rot90 (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

lemma fderiv_chart0_rot90 (u w : Fin 2 → ℝ) :
    fderiv ℝ (sphereChart 2 0) u (rot90 w) =
      (J3 (sphereChart 2 0 u)).mulVec (fderiv ℝ (sphereChart 2 0) u w) := by
  have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
    funext i; fin_cases i <;> simp
  have hrw : rot90 w = (-w 1) • Pi.single 0 (1 : ℝ) + w 0 • Pi.single 1 (1 : ℝ) := by
    funext i; fin_cases i <;> simp [rot90]
  obtain ⟨hJ0, hJ1⟩ := J3_chartBasis0 u
  have hJ0' : (J3 (sphereChart 2 0 u)).mulVec (fderiv ℝ (sphereChart 2 0) u (Pi.single 0 1)) =
      fderiv ℝ (sphereChart 2 0) u (Pi.single 1 1) := hJ0
  have hJ1' : (J3 (sphereChart 2 0 u)).mulVec (fderiv ℝ (sphereChart 2 0) u (Pi.single 1 1)) =
      -fderiv ℝ (sphereChart 2 0) u (Pi.single 0 1) := hJ1
  conv_lhs => rw [hrw]
  conv_rhs => rw [hw]
  simp only [map_add, map_smul, map_neg, Matrix.mulVec_add, Matrix.mulVec_smul, hJ0', hJ1',
    smul_neg, neg_smul]
  abel

lemma sqNorm_fderiv_chart0 (u w : Fin 2 → ℝ) :
    sqNorm (fderiv ℝ (sphereChart 2 0) u w) =
      (4 / (1 + sqNorm u) ^ 2) * sqNorm w := by
  have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
    funext i; fin_cases i <;> simp
  obtain ⟨h00, h11, h01, _⟩ := pullbackMetric_S2 0 u
  have h00' : euclDot (chartBasis S2 0 u 0) (chartBasis S2 0 u 0) = 4 / (1 + sqNorm u) ^ 2 := by
    simpa [pullbackMetric, S2, metricInner_one, sqNorm_fin2, add_assoc] using h00
  have h11' : euclDot (chartBasis S2 0 u 1) (chartBasis S2 0 u 1) = 4 / (1 + sqNorm u) ^ 2 := by
    simpa [pullbackMetric, S2, metricInner_one, sqNorm_fin2, add_assoc] using h11
  have h01' : euclDot (chartBasis S2 0 u 0) (chartBasis S2 0 u 1) = 0 := by
    simpa [pullbackMetric, S2, metricInner_one] using h01
  conv_lhs => rw [hw, map_add, map_smul, map_smul, sqNorm_eq_euclDot]
  have hexp : ∀ a b : ℝ, ∀ x y : Fin 3 → ℝ,
      euclDot (a • x + b • y) (a • x + b • y) =
        a ^ 2 * euclDot x x + 2 * a * b * euclDot x y + b ^ 2 * euclDot y y := by
    intro a b x y
    simp only [euclDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hexp]
  change w 0 ^ 2 * euclDot (chartBasis S2 0 u 0) (chartBasis S2 0 u 0) +
      2 * w 0 * w 1 * euclDot (chartBasis S2 0 u 0) (chartBasis S2 0 u 1) +
      w 1 ^ 2 * euclDot (chartBasis S2 0 u 1) (chartBasis S2 0 u 1) =
    4 / (1 + sqNorm u) ^ 2 * sqNorm w
  rw [h00', h11', h01', sqNorm_fin2 w]
  ring

/-! ### 4. Global smooth holomorphic maps `f_n : S² → S⁶` -/

/-- The complex-power map `z ↦ z^k` in `ℝ²` coordinates. -/
def pow2 (k : ℕ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let z : ℂ := ⟨u 0, u 1⟩
  ![(z ^ k).re, (z ^ k).im]

def toC (u : Fin 2 → ℝ) : ℂ := ⟨u 0, u 1⟩
def fromC (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

def toCL : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun u v => by apply Complex.ext <;> simp [toC]
      map_smul' := fun c u => by apply Complex.ext <;> simp [toC] }

def fromCL : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fromC
      map_add' := fun z w => by funext i; fin_cases i <;> simp [fromC]
      map_smul' := fun c z => by funext i; fin_cases i <;> simp [fromC] }

lemma pow2_eq_comp (k : ℕ) : pow2 k = fun u => fromCL ((toCL u) ^ k) := by
  funext u i; fin_cases i <;> simp [pow2, fromCL, toCL, fromC, toC]

lemma sqNorm_pow2 (k : ℕ) (u : Fin 2 → ℝ) : sqNorm (pow2 k u) = (sqNorm u) ^ k := by
  have h1 : sqNorm (pow2 k u) = Complex.normSq ((toC u) ^ k) := by
    simp [sqNorm_fin2, pow2, toC, Complex.normSq_apply, sq]
  rw [h1, map_pow]
  congr 1
  simp [sqNorm_fin2, toC, Complex.normSq_apply, sq]

lemma hasFDerivAt_pow2 (k : ℕ) (u : Fin 2 → ℝ) :
    HasFDerivAt (pow2 k)
      (fromCL.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((k : ℂ) * (toC u) ^ (k - 1))).restrictScalars ℝ).comp toCL)) u := by
  rw [pow2_eq_comp]
  have hpow : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * (toC u) ^ (k - 1)) (toC u) :=
    hasDerivAt_pow k (toC u)
  exact fromCL.hasFDerivAt.comp u ((hpow.hasFDerivAt.restrictScalars ℝ).comp u toCL.hasFDerivAt)

lemma fderiv_pow2_apply (k : ℕ) (u w : Fin 2 → ℝ) :
    fderiv ℝ (pow2 k) u w = fromC ((k : ℂ) * (toC u) ^ (k - 1) * toC w) := by
  rw [(hasFDerivAt_pow2 k u).fderiv]
  change fromC (toC w * ((k : ℂ) * toC u ^ (k - 1))) = _
  rw [mul_comm]

lemma fderiv_pow2_rot90 (k : ℕ) (u w : Fin 2 → ℝ) :
    fderiv ℝ (pow2 k) u (rot90 w) = rot90 (fderiv ℝ (pow2 k) u w) := by
  rw [fderiv_pow2_apply, fderiv_pow2_apply]
  have hrot : toC (rot90 w) = Complex.I * toC w := by
    apply Complex.ext <;> simp [toC, rot90]
  have hfrom : ∀ z : ℂ, fromC (Complex.I * z) = rot90 (fromC z) := fun z => by
    funext i; fin_cases i <;> simp [fromC, rot90]
  rw [hrot]
  have hmul : (k : ℂ) * toC u ^ (k - 1) * (Complex.I * toC w) =
      Complex.I * ((k : ℂ) * toC u ^ (k - 1) * toC w) := by ring
  rw [hmul, hfrom]

lemma sqNorm_fderiv_pow2_basis (k : ℕ) (u : Fin 2 → ℝ) (i : Fin 2) :
    sqNorm (fderiv ℝ (pow2 k) u (Pi.single i 1)) = (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) := by
  rw [fderiv_pow2_apply]
  have h1 : sqNorm (fromC ((k : ℂ) * toC u ^ (k - 1) * toC (Pi.single i 1))) =
      Complex.normSq ((k : ℂ) * toC u ^ (k - 1) * toC (Pi.single i 1)) := by
    simp [sqNorm_fin2, fromC, Complex.normSq_apply, sq]
  rw [h1, map_mul, map_mul, map_pow]
  have hnorm_e : Complex.normSq (toC (Pi.single i 1)) = 1 := by
    fin_cases i <;> simp [toC, Complex.normSq_apply]
  have hnorm_k : Complex.normSq (k : ℂ) = (k : ℝ) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hnorm_u : Complex.normSq (toC u) = sqNorm u := by
    simp [sqNorm_fin2, toC, Complex.normSq_apply, sq]
  rw [hnorm_e, hnorm_k, hnorm_u, mul_one]

/-- Global smooth rational map `Φ_k : ℝ³ → ℝ³` (for even `k = 2n + 2`, denominator `≥ 1` everywhere). -/
def PhiDenom (k : ℕ) (p : Fin 3 → ℝ) : ℝ :=
  (1 - p 2) ^ k + (1 + p 2) ^ k

lemma PhiDenom_even_pos (n : ℕ) (p : Fin 3 → ℝ) : 1 ≤ PhiDenom (2 * n + 2) p := by
  unfold PhiDenom
  have h1 : 0 ≤ (1 - p 2) ^ (2 * n + 2) := Even.pow_nonneg ⟨n + 1, by omega⟩ _
  have h2 : 0 ≤ (1 + p 2) ^ (2 * n + 2) := Even.pow_nonneg ⟨n + 1, by omega⟩ _
  by_cases hp : 0 ≤ p 2
  · have hge : 1 ≤ (1 + p 2) ^ (2 * n + 2) := one_le_pow₀ (by linarith)
    linarith
  · have hge : 1 ≤ (1 - p 2) ^ (2 * n + 2) := one_le_pow₀ (by linarith)
    linarith

def Phi (k : ℕ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let w : ℂ := (⟨p 0, p 1⟩ : ℂ) ^ k
  let D : ℝ := PhiDenom k p
  ![2 * w.re / D, 2 * w.im / D, ((1 + p 2) ^ k - (1 - p 2) ^ k) / D]

lemma Phi_even_contDiff (n : ℕ) : ContDiff ℝ ∞ (Phi (2 * n + 2)) := by
  have hD_cd : ContDiff ℝ ∞ (PhiDenom (2 * n + 2)) := by
    unfold PhiDenom
    exact ((contDiff_const.sub (contDiff_apply ℝ ℝ 2)).pow _).add
      ((contDiff_const.add (contDiff_apply ℝ ℝ 2)).pow _)
  have hD_ne : ∀ p, PhiDenom (2 * n + 2) p ≠ 0 := fun p => by linarith [PhiDenom_even_pos n p]
  have hw_cd : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => (⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)) := by
    let lin : (Fin 3 → ℝ) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => ⟨p 0, p 1⟩
          map_add' := fun a b => by apply Complex.ext <;> simp
          map_smul' := fun c a => by apply Complex.ext <;> simp }
    exact (lin.contDiff).pow (2 * n + 2)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_const.mul (Complex.reCLM.contDiff.comp hw_cd)).div hD_cd hD_ne
  · exact (contDiff_const.mul (Complex.imCLM.contDiff.comp hw_cd)).div hD_cd hD_ne
  · exact (((contDiff_const.add (contDiff_apply ℝ ℝ 2)).pow _).sub
      ((contDiff_const.sub (contDiff_apply ℝ ℝ 2)).pow _)).div hD_cd hD_ne

lemma Phi_even_mapsTo (n : ℕ) {p : Fin 3 → ℝ} (hp : p ∈ sphereSet 2) :
    Phi (2 * n + 2) p ∈ sphereSet 2 := by
  change sqNorm p = 1 at hp
  change sqNorm (Phi (2 * n + 2) p) = 1
  have hp' : p 0 ^ 2 + p 1 ^ 2 = (1 - p 2) * (1 + p 2) := by
    have : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by simpa [sqNorm, Fin.sum_univ_three] using hp
    linarith
  have hD : PhiDenom (2 * n + 2) p ≠ 0 := by linarith [PhiDenom_even_pos n p]
  have hns : ((⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)).re ^ 2 + ((⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)).im ^ 2 =
      (1 - p 2) ^ (2 * n + 2) * (1 + p 2) ^ (2 * n + 2) := by
    have h1 : ((⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)).re ^ 2 + ((⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)).im ^ 2 =
        Complex.normSq ((⟨p 0, p 1⟩ : ℂ) ^ (2 * n + 2)) := by
      simp [Complex.normSq_apply, sq]
    rw [h1, map_pow]
    have h2 : Complex.normSq (⟨p 0, p 1⟩ : ℂ) = (1 - p 2) * (1 + p 2) := by
      simpa [Complex.normSq_apply, sq] using hp'
    rw [h2, mul_pow]
  simp only [sqNorm, Fin.sum_univ_three, Phi, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  unfold PhiDenom at hD ⊢
  field_simp [hD]
  linear_combination 4 * hns

lemma Phi_comp_chart0 (n : ℕ) (u : Fin 2 → ℝ) :
    Phi (2 * n + 2) (sphereChart 2 0 u) = sphereChart 2 0 (pow2 (2 * n + 2) u) := by
  set k := 2 * n + 2
  set s := 1 + sqNorm u
  have hs_pos : 0 < s := one_add_sqNorm_pos u
  have hs : s ≠ 0 := hs_pos.ne'
  have h1m : 1 - sphereChart 2 0 u 2 = 2 / s := by
    change 1 - sphereChart 2 0 u (Fin.last 2) = 2 / s
    simp only [sphereChart, Fin.snoc_last, ↓reduceIte]
    dsimp only [s] at hs ⊢
    field_simp [hs]; ring
  have h1p : 1 + sphereChart 2 0 u 2 = 2 * sqNorm u / s := by
    change 1 + sphereChart 2 0 u (Fin.last 2) = 2 * sqNorm u / s
    simp only [sphereChart, Fin.snoc_last, ↓reduceIte]
    dsimp only [s] at hs ⊢
    field_simp [hs]; ring
  have hc : (⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) = ((2 / s : ℝ) : ℂ) * toC u := by
    apply Complex.ext
    · simp [sphereChart, Fin.snoc, toC]; ring
    · simp [sphereChart, Fin.snoc, toC]; ring
  have hpow : (⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) ^ k =
      (((2 / s) ^ k : ℝ) : ℂ) * (toC u) ^ k := by
    rw [hc, mul_pow]; push_cast; rfl
  have hre : ((⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) ^ k).re =
      (2 / s) ^ k * ((toC u) ^ k).re := by
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : ((⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) ^ k).im =
      (2 / s) ^ k * ((toC u) ^ k).im := by
    rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hD : PhiDenom k (sphereChart 2 0 u) = (2 / s) ^ k * (1 + (sqNorm u) ^ k) := by
    unfold PhiDenom
    rw [h1m, h1p]
    have hmul : (2 * sqNorm u / s) ^ k = (2 / s) ^ k * (sqNorm u) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hmul]; ring
  have hfac : (2 / s) ^ k ≠ 0 := pow_ne_zero k (div_ne_zero (by norm_num) hs)
  have hden : 1 + (sqNorm u) ^ k ≠ 0 := by linarith [pow_nonneg (sqNorm_nonneg u) k]
  funext i
  fin_cases i <;> dsimp only
  · change 2 * ((⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) ^ k).re /
        PhiDenom k (sphereChart 2 0 u) = sphereChart 2 0 (pow2 k u) (0 : Fin 2).castSucc
    rw [hre, hD, sphereChart, Fin.snoc_castSucc, sqNorm_pow2]
    change 2 * ((2 / s) ^ k * ((toC u) ^ k).re) / ((2 / s) ^ k * (1 + sqNorm u ^ k)) =
      2 * ((toC u) ^ k).re / (1 + sqNorm u ^ k)
    field_simp [hfac, hden]
  · change 2 * ((⟨sphereChart 2 0 u 0, sphereChart 2 0 u 1⟩ : ℂ) ^ k).im /
        PhiDenom k (sphereChart 2 0 u) = sphereChart 2 0 (pow2 k u) (1 : Fin 2).castSucc
    rw [him, hD, sphereChart, Fin.snoc_castSucc, sqNorm_pow2]
    change 2 * ((2 / s) ^ k * ((toC u) ^ k).im) / ((2 / s) ^ k * (1 + sqNorm u ^ k)) =
      2 * ((toC u) ^ k).im / (1 + sqNorm u ^ k)
    field_simp [hfac, hden]
  · change ((1 + sphereChart 2 0 u 2) ^ k - (1 - sphereChart 2 0 u 2) ^ k) /
        PhiDenom k (sphereChart 2 0 u) = sphereChart 2 0 (pow2 k u) (Fin.last 2)
    rw [h1p, h1m, hD]
    simp only [sphereChart, Fin.snoc_last, sqNorm_pow2, ↓reduceIte]
    have hmul : (2 * sqNorm u / s) ^ k = (2 / s) ^ k * (sqNorm u) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hmul]; field_simp [hfac, hden]

/-- Isometric `J`-holomorphic linear embedding `ℝ³ ↪ ℝ⁷` onto the first 3 coordinates. -/
def embed (p : Fin 3 → ℝ) : Fin 7 → ℝ :=
  fun i => if h : i.val < 3 then p ⟨i.val, h⟩ else 0

def embedL : (Fin 3 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := embed
      map_add' := fun a b => by funext i; by_cases h : i.val < 3 <;> simp [embed, h]
      map_smul' := fun c a => by funext i; by_cases h : i.val < 3 <;> simp [embed, h] }

lemma sqNorm_embed (p : Fin 3 → ℝ) : sqNorm (embed p) = sqNorm p := by
  simp [sqNorm, embed, sum_univ_seven, Fin.sum_univ_three]

lemma embed_mem_sphereSet {p : Fin 3 → ℝ} (hp : p ∈ sphereSet 2) :
    embed p ∈ sphereSet 6 := by
  change sqNorm (embed p) = 1
  rw [sqNorm_embed]; exact hp

lemma J7_embed (p v : Fin 3 → ℝ) :
    (J7 (embed p)).mulVec (embed v) = embed ((J3 p).mulVec v) := by
  have he0 : ∀ q : Fin 3 → ℝ, embed q 0 = q 0 := fun _ => rfl
  have he1 : ∀ q : Fin 3 → ℝ, embed q 1 = q 1 := fun _ => rfl
  have he2 : ∀ q : Fin 3 → ℝ, embed q 2 = q 2 := fun _ => rfl
  have he3 : ∀ q : Fin 3 → ℝ, embed q 3 = 0 := fun _ => rfl
  have he4 : ∀ q : Fin 3 → ℝ, embed q 4 = 0 := fun _ => rfl
  have he5 : ∀ q : Fin 3 → ℝ, embed q 5 = 0 := fun _ => rfl
  have he6 : ∀ q : Fin 3 → ℝ, embed q 6 = 0 := fun _ => rfl
  funext i
  fin_cases i
  · change (J7 (embed p)).mulVec (embed v) 0 = embed ((J3 p).mulVec v) 0
    simp only [J7_mulVec_0, J3_mulVec_0, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 1 = embed ((J3 p).mulVec v) 1
    simp only [J7_mulVec_1, J3_mulVec_1, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 2 = embed ((J3 p).mulVec v) 2
    simp only [J7_mulVec_2, J3_mulVec_2, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 3 = embed ((J3 p).mulVec v) 3
    simp only [J7_mulVec_3, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 4 = embed ((J3 p).mulVec v) 4
    simp only [J7_mulVec_4, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 5 = embed ((J3 p).mulVec v) 5
    simp only [J7_mulVec_5, he0, he1, he2, he3, he4, he5, he6]; ring
  · change (J7 (embed p)).mulVec (embed v) 6 = embed ((J3 p).mulVec v) 6
    simp only [J7_mulVec_6, he0, he1, he2, he3, he4, he5, he6]; ring

/-- Our sequence of smooth mutually homotopic holomorphic maps `f_n : S² → S⁶`. -/
def fn (n : ℕ) (p : Fin 3 → ℝ) : Fin 7 → ℝ :=
  embed (Phi (2 * n + 2) p)

lemma fn_contDiff (n : ℕ) : ContDiff ℝ ∞ (fn n) :=
  embedL.contDiff.comp (Phi_even_contDiff n)

lemma fn_mapsTo (n : ℕ) : Set.MapsTo (fn n) S2.carrier S6.carrier :=
  fun _ hp => embed_mem_sphereSet (Phi_even_mapsTo n hp)

/-- Great-circle homotopy connecting `f_n` to `f_0` in `S⁶` through `e₃ = (0,0,0,1,0,0,0)`. -/
lemma fn_homotopic (n : ℕ) : AreHomotopicOn S2.carrier S6.carrier (fn n) (fn 0) := by
  let p0 : Fin 7 → ℝ := Pi.single 3 1
  let H : ℝ × (Fin 3 → ℝ) → (Fin 7 → ℝ) := fun ⟨t, x⟩ =>
    if t ≤ 1 / 2 then Real.cos (Real.pi * t) • fn n x + Real.sin (Real.pi * t) • p0
    else (-Real.cos (Real.pi * t)) • fn 0 x + Real.sin (Real.pi * t) • p0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · -- Continuity on `[0, 1] × S²` by pasting on `t ≤ 1/2` and `1/2 ≤ t`
    have hc1 : Continuous (fun z : ℝ × (Fin 3 → ℝ) =>
        Real.cos (Real.pi * z.1) • fn n z.2 + Real.sin (Real.pi * z.1) • p0) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).smul
        ((fn_contDiff n).continuous.comp continuous_snd)).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul continuous_const)
    have hc2 : Continuous (fun z : ℝ × (Fin 3 → ℝ) =>
        (-Real.cos (Real.pi * z.1)) • fn 0 z.2 + Real.sin (Real.pi * z.1) • p0) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).neg).smul
        ((fn_contDiff 0).continuous.comp continuous_snd)).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul continuous_const)
    have hcont : Continuous H := by
      refine Continuous.if_le hc1 hc2 continuous_fst continuous_const ?_
      intro z hz
      have hcos : Real.cos (Real.pi * z.1) = 0 := by
        rw [hz, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp [hcos]
    exact hcont.continuousOn
  · intro t _ x hx
    change sqNorm (H (t, x)) = 1
    have hfn : sqNorm (fn n x) = 1 := fn_mapsTo n hx
    have hf0 : sqNorm (fn 0 x) = 1 := fn_mapsTo 0 hx
    have hperp : ∀ m, ∀ i : Fin 7, (fn m x i) * (p0 i) = 0 := fun m i => by
      fin_cases i <;> simp [fn, embed, p0]
    have hnorm : ∀ (a b : ℝ) (m : ℕ), a ^ 2 + b ^ 2 = 1 → sqNorm (fn m x) = 1 →
        sqNorm (a • fn m x + b • p0) = 1 := by
      intro a b m hab hfm
      unfold sqNorm
      have h1 : ∀ i : Fin 7, (a * fn m x i + b * p0 i) ^ 2 =
          a ^ 2 * (fn m x i) ^ 2 + b ^ 2 * (p0 i) ^ 2 := fun i => by
        linear_combination 2 * a * b * hperp m i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hp0 : ∑ i : Fin 7, (p0 i) ^ 2 = 1 := by simp [p0, sum_univ_seven]
      change a ^ 2 * sqNorm (fn m x) + b ^ 2 * (∑ i : Fin 7, (p0 i) ^ 2) = 1
      rw [hfm, hp0]; linarith
    dsimp only [H]
    split_ifs
    · exact hnorm _ _ n (Real.cos_sq_add_sin_sq _) hfn
    · exact hnorm _ _ 0 (by simp [Real.cos_sq_add_sin_sq]) hf0
  · intro x _
    simp [H]
  · intro x _
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    dsimp only [H]
    rw [if_neg hnot]
    simp

/-! ### 5. Holomorphicity (`E_+(f_n) = 0`) -/

lemma fn_holomorphic_on_chart0 (n : ℕ) (u : Fin 2 → ℝ) (v : Fin 3 → ℝ)
    (hv : ∃ w : Fin 2 → ℝ, fderiv ℝ (sphereChart 2 0) u w = v) :
    fderiv ℝ (fn n) (sphereChart 2 0 u) v +
      (J7 (fn n (sphereChart 2 0 u))).mulVec
        (fderiv ℝ (fn n) (sphereChart 2 0 u) ((J3 (sphereChart 2 0 u)).mulVec v)) = 0 := by
  rcases hv with ⟨w, rfl⟩
  set k := 2 * n + 2
  have hPhi_diff : DifferentiableAt ℝ (Phi k) (sphereChart 2 0 u) :=
    (Phi_even_contDiff n).differentiable (by simp) _
  have hch_diff : DifferentiableAt ℝ (sphereChart 2 0) u :=
    (sphereChart_contDiff 2 0).differentiable (by simp) u
  have hch_pow_diff : DifferentiableAt ℝ (sphereChart 2 0) (pow2 k u) :=
    (sphereChart_contDiff 2 0).differentiable (by simp) _
  have hpow_diff : DifferentiableAt ℝ (pow2 k) u := (hasFDerivAt_pow2 k u).differentiableAt
  have hchain : ∀ z : Fin 2 → ℝ,
      fderiv ℝ (Phi k) (sphereChart 2 0 u) (fderiv ℝ (sphereChart 2 0) u z) =
        fderiv ℝ (sphereChart 2 0) (pow2 k u) (fderiv ℝ (pow2 k) u z) := by
    intro z
    have h1 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L z)
      (fderiv_comp u hPhi_diff hch_diff)
    have h2 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L z)
      (fderiv_comp u hch_pow_diff hpow_diff)
    have heq : Phi k ∘ sphereChart 2 0 = sphereChart 2 0 ∘ pow2 k :=
      funext (Phi_comp_chart0 n)
    rw [heq] at h1
    simpa only [ContinuousLinearMap.comp_apply] using h1.symm.trans h2
  have hPhi_J : fderiv ℝ (Phi k) (sphereChart 2 0 u)
      ((J3 (sphereChart 2 0 u)).mulVec (fderiv ℝ (sphereChart 2 0) u w)) =
      (J3 (Phi k (sphereChart 2 0 u))).mulVec
        (fderiv ℝ (Phi k) (sphereChart 2 0 u) (fderiv ℝ (sphereChart 2 0) u w)) := by
    rw [← fderiv_chart0_rot90 u w, hchain (rot90 w), fderiv_pow2_rot90,
      fderiv_chart0_rot90, ← Phi_comp_chart0 n u, ← hchain w]
  have hPhi_tan : euclDot (Phi k (sphereChart 2 0 u))
      (fderiv ℝ (Phi k) (sphereChart 2 0 u) (fderiv ℝ (sphereChart 2 0) u w)) = 0 := by
    rw [Phi_comp_chart0 n u, hchain w]
    exact sphereChart_dot_fderiv 2 0 (pow2 k u) (fderiv ℝ (pow2 k) u w)
  have hfn_deriv : ∀ x ξ, fderiv ℝ (fn n) x ξ = embed (fderiv ℝ (Phi k) x ξ) := by
    intro x ξ
    have hd : DifferentiableAt ℝ (Phi k) x := (Phi_even_contDiff n).differentiable (by simp) x
    have hc := embedL.hasFDerivAt.comp x hd.hasFDerivAt
    have h1 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 7 → ℝ) => L ξ) hc.fderiv
    have hfn_c : fn n = embedL ∘ Phi k := rfl
    rw [hfn_c]
    simpa [embedL] using h1
  have hfn_eq : fn n (sphereChart 2 0 u) = embed (Phi k (sphereChart 2 0 u)) := rfl
  rw [hfn_deriv, hfn_deriv, hPhi_J, hfn_eq, J7_embed,
    J3_sq (Phi_even_mapsTo n (sphereChart_mem_sphereSet 2 0 u)) hPhi_tan]
  funext i
  by_cases hi : i.val < 3 <;> simp [embed, hi]

lemma pseudoHolomorphicEnergy_fn (n : ℕ) : pseudoHolomorphicEnergy S2 S6 (fn n) = 0 := by
  unfold pseudoHolomorphicEnergy
  dsimp only
  rw [Fin.sum_univ_two]
  have h0 : (∫ u in S2.dom 0,
      S2.pou 0 (S2.chart 0 u) *
      hsNormSq S2 S6 (fn n) 0 u (fun i =>
        fderiv ℝ (fn n) (S2.chart 0 u) (chartBasis S2 0 u i) +
          (S6.J (fn n (S2.chart 0 u))).mulVec
            (fderiv ℝ (fn n) (S2.chart 0 u) ((S2.J (S2.chart 0 u)).mulVec (chartBasis S2 0 u i)))) *
      Real.sqrt (pullbackDet S2 0 u)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    have hzero : ∀ i : Fin 2,
        fderiv ℝ (fn n) (sphereChart 2 0 u) (chartBasis S2 0 u i) +
          (J7 (fn n (sphereChart 2 0 u))).mulVec
            (fderiv ℝ (fn n) (sphereChart 2 0 u)
              ((J3 (sphereChart 2 0 u)).mulVec (chartBasis S2 0 u i))) = 0 :=
      fun i => fn_holomorphic_on_chart0 n u _ ⟨Pi.single i 1, rfl⟩
    rw [mul_assoc, hsNormSq_mul_sqrt_det_S2]
    change S2.pou 0 (S2.chart 0 u) * (sqNorm _ + sqNorm _) = 0
    rw [hzero 0, hzero 1]
    simp [sqNorm]
  have h1 : (∫ u in S2.dom 1,
      S2.pou 1 (S2.chart 1 u) *
      hsNormSq S2 S6 (fn n) 1 u (fun i =>
        fderiv ℝ (fn n) (S2.chart 1 u) (chartBasis S2 1 u i) +
          (S6.J (fn n (S2.chart 1 u))).mulVec
            (fderiv ℝ (fn n) (S2.chart 1 u) ((S2.J (S2.chart 1 u)).mulVec (chartBasis S2 1 u i)))) *
      Real.sqrt (pullbackDet S2 1 u)) = 0 := by
    have hae : ∀ᵐ u ∂(volume : Measure (Fin 2 → ℝ)), u ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (0 : Fin 2 → ℝ)
    change (∫ u in Set.univ, _) = 0
    rw [Measure.restrict_univ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with u hu
    have hu_pos : 0 < sqNorm u := sqNorm_pos_of_ne_zero hu
    have hmem0 : sphereChart 2 1 u ∈ sphereAmb 2 0 ∩ sphereSet 2 := by
      refine ⟨?_, sphereChart_mem_sphereSet 2 1 u⟩
      change sphereChart 2 1 u (Fin.last 2) < 1
      simp only [sphereChart, Fin.snoc_last, one_ne_zero, ↓reduceIte]
      rw [div_lt_one (one_add_sqNorm_pos u)]
      linarith
    let u' := sphereInv 2 0 (sphereChart 2 1 u)
    have hu' : sphereChart 2 0 u' = sphereChart 2 1 u := sphere_right_inv 2 0 hmem0
    have hzero : ∀ i : Fin 2,
        fderiv ℝ (fn n) (sphereChart 2 1 u) (chartBasis S2 1 u i) +
          (J7 (fn n (sphereChart 2 1 u))).mulVec
            (fderiv ℝ (fn n) (sphereChart 2 1 u)
              ((J3 (sphereChart 2 1 u)).mulVec (chartBasis S2 1 u i))) = 0 := by
      intro i
      rw [← hu']
      refine fn_holomorphic_on_chart0 n u' (chartBasis S2 1 u i) ?_
      refine sphereChart_range_of_dot_zero 2 0 u' ?_
      rw [hu']
      exact sphereChart_dot_fderiv 2 1 u (Pi.single i 1)
    rw [mul_assoc, hsNormSq_mul_sqrt_det_S2]
    change S2.pou 1 (S2.chart 1 u) * (sqNorm _ + sqNorm _) = 0
    rw [hzero 0, hzero 1]
    simp [sqNorm]
  rw [h0, h1, add_zero, mul_zero]

/-! ### 6. Dirichlet energy divergence (`E(f_n) → +∞`) -/

lemma dirichlet_integrand_chart0 (n : ℕ) (u : Fin 2 → ℝ) :
    let k := 2 * n + 2
    hsNormSq S2 S6 (fn n) 0 u (fun i => fderiv ℝ (fn n) (S2.chart 0 u) (chartBasis S2 0 u i)) *
      Real.sqrt (pullbackDet S2 0 u) =
      8 * (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) / (1 + (sqNorm u) ^ k) ^ 2 := by
  set k := 2 * n + 2
  rw [hsNormSq_mul_sqrt_det_S2]
  have hPhi_diff : DifferentiableAt ℝ (Phi k) (sphereChart 2 0 u) :=
    (Phi_even_contDiff n).differentiable (by simp) _
  have hch_diff : DifferentiableAt ℝ (sphereChart 2 0) u :=
    (sphereChart_contDiff 2 0).differentiable (by simp) u
  have hch_pow_diff : DifferentiableAt ℝ (sphereChart 2 0) (pow2 k u) :=
    (sphereChart_contDiff 2 0).differentiable (by simp) _
  have hpow_diff : DifferentiableAt ℝ (pow2 k) u := (hasFDerivAt_pow2 k u).differentiableAt
  have hterm : ∀ i : Fin 2,
      sqNorm (fderiv ℝ (fn n) (sphereChart 2 0 u) (chartBasis S2 0 u i)) =
        4 * (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) / (1 + (sqNorm u) ^ k) ^ 2 := by
    intro i
    have hfn_d : fderiv ℝ (fn n) (sphereChart 2 0 u) (chartBasis S2 0 u i) =
        embed (fderiv ℝ (Phi k) (sphereChart 2 0 u) (fderiv ℝ (sphereChart 2 0) u (Pi.single i 1))) := by
      have hc := embedL.hasFDerivAt.comp (sphereChart 2 0 u) hPhi_diff.hasFDerivAt
      have h1 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 7 → ℝ) => L (chartBasis S2 0 u i)) hc.fderiv
      have hfn_c : fn n = embedL ∘ Phi k := rfl
      rw [hfn_c]
      simpa [embedL, chartBasis] using h1
    have h1 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L (Pi.single i 1))
      (fderiv_comp u hPhi_diff hch_diff)
    have h2 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L (Pi.single i 1))
      (fderiv_comp u hch_pow_diff hpow_diff)
    have heq : Phi k ∘ sphereChart 2 0 = sphereChart 2 0 ∘ pow2 k := funext (Phi_comp_chart0 n)
    rw [heq] at h1
    have hchain : fderiv ℝ (Phi k) (sphereChart 2 0 u) (fderiv ℝ (sphereChart 2 0) u (Pi.single i 1)) =
        fderiv ℝ (sphereChart 2 0) (pow2 k u) (fderiv ℝ (pow2 k) u (Pi.single i 1)) := by
      simpa only [ContinuousLinearMap.comp_apply] using h1.symm.trans h2
    rw [hfn_d, sqNorm_embed, hchain, sqNorm_fderiv_chart0, sqNorm_pow2, sqNorm_fderiv_pow2_basis]
    ring
  rw [hterm 0, hterm 1]
  ring

lemma dirichletEnergy_lower_bound (n : ℕ) :
    Real.sqrt (2 * n + 2 : ℝ) / 64 ≤ dirichletEnergy S2 S6 (fn n) := by
  set k : ℕ := 2 * n + 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : 2 ≤ k := by omega
    exact_mod_cast this
  unfold dirichletEnergy
  change (1 / 2 : ℝ) * ∑ α : Fin 2, _ ≥ _
  rw [Fin.sum_univ_two]
  -- Chart 1 integrand is nonnegative everywhere
  have h1_nonneg : 0 ≤ ∫ u in S2.dom 1,
      S2.pou 1 (S2.chart 1 u) *
      hsNormSq S2 S6 (fn n) 1 u (fun i => fderiv ℝ (fn n) (S2.chart 1 u) (chartBasis S2 1 u i)) *
      Real.sqrt (pullbackDet S2 1 u) := by
    refine setIntegral_nonneg MeasurableSet.univ fun u _ => ?_
    rw [mul_assoc, hsNormSq_mul_sqrt_det_S2]
    exact mul_nonneg (spherePou_nonneg 2 1 _) (add_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _))
  -- Chart 0 integrand g0 is continuous with compact support, hence integrable
  let g0 : (Fin 2 → ℝ) → ℝ := fun u =>
    S2.pou 0 (S2.chart 0 u) *
    hsNormSq S2 S6 (fn n) 0 u (fun i => fderiv ℝ (fn n) (S2.chart 0 u) (chartBasis S2 0 u i)) *
    Real.sqrt (pullbackDet S2 0 u)
  have hg0_eq : ∀ u, g0 u =
      spherePou 2 0 (sphereChart 2 0 u) *
      (8 * (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) / (1 + (sqNorm u) ^ k) ^ 2) := by
    intro u
    dsimp only [g0]
    rw [mul_assoc, dirichlet_integrand_chart0 n u]
  have hg0_cont : Continuous g0 := by
    have hg0_fn : g0 = fun u => spherePou 2 0 (sphereChart 2 0 u) *
        (8 * (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) / (1 + (sqNorm u) ^ k) ^ 2) := funext hg0_eq
    rw [hg0_fn]
    refine ((spherePou_contDiff 2 0).continuous.comp (sphereChart_contDiff 2 0).continuous).mul ?_
    refine Continuous.div ?_ ?_ fun u => by have := sqNorm_nonneg u; positivity
    · exact continuous_const.mul (contDiff_sqNorm.continuous.pow (k - 1))
    · exact (continuous_const.add (contDiff_sqNorm.continuous.pow k)).pow 2
  have hg0_supp : HasCompactSupport g0 := by
    have hsub : Function.support g0 ⊆
        tsupport (fun u : Fin 2 → ℝ => spherePou 2 0 (sphereChart 2 0 u)) := by
      intro u hu
      rw [Function.mem_support, hg0_eq] at hu
      have hpou : spherePou 2 0 (sphereChart 2 0 u) ≠ 0 := left_ne_zero_of_mul hu
      exact subset_tsupport _ (by simp [Function.mem_support, hpou])
    exact (spherePou_support_compact 2 0).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsub (isClosed_tsupport _))
  have hg0_int : Integrable g0 volume := hg0_cont.integrable_of_hasCompactSupport hg0_supp
  -- Equatorial rectangle R = [1, 1 + 1/(8k)] × [0, 1/(2√k)]
  let a : ℝ := 1 / (8 * (k : ℝ))
  let b : ℝ := 1 / (2 * Real.sqrt (k : ℝ))
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc (1 : ℝ) (1 + a), Set.Icc (0 : ℝ) b]
  have hR_meas : MeasurableSet R := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i <;> exact measurableSet_Icc
  have hR_vol : volume R = ENNReal.ofReal (a * b) := by
    change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) R = ENNReal.ofReal (a * b)
    unfold R
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc, add_sub_cancel_left,
      sub_zero]
    rw [← ENNReal.ofReal_mul ha_pos.le]
  -- Pointwise lower bound g0 u ≥ k^2 / 2 on R
  have hg0_bound : ∀ u ∈ R, (k : ℝ) ^ 2 / 2 ≤ g0 u := by
    intro u hu
    have hu0 : u 0 ∈ Set.Icc (1 : ℝ) (1 + a) := by simpa [R] using hu 0 (Set.mem_univ 0)
    have hu1 : u 1 ∈ Set.Icc (0 : ℝ) b := by simpa [R] using hu 1 (Set.mem_univ 1)
    have hsq_ge : 1 ≤ sqNorm u := by
      rw [sqNorm_fin2]; nlinarith [hu0.1, hu1.1]
    have hsq_le_step : sqNorm u ≤ 1 + 1 / (k : ℝ) := by
      rw [sqNorm_fin2]
      have ha_sq : a ^ 2 ≤ a := by
        have ha_le1 : a ≤ 1 := by
          dsimp only [a]; rw [div_le_one (by positivity)]; linarith
        nlinarith
      have hb_sq : b ^ 2 = 1 / (4 * (k : ℝ)) := by
        dsimp only [b]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      have hu0_sq : u 0 ^ 2 ≤ 1 + 2 * a + a ^ 2 := by nlinarith [hu0.1, hu0.2]
      have hu1_sq : u 1 ^ 2 ≤ b ^ 2 := by nlinarith [hu1.1, hu1.2]
      have h3a : 3 * a + 1 / (4 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
        dsimp only [a]; field_simp [hk_pos.ne']; linarith
      linarith
    have hsq_le_53 : sqNorm u ≤ 5 / 3 := by
      have : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      linarith
    have hpou1 : spherePou 2 0 (sphereChart 2 0 u) = 1 := spherePou0_eq_one_of_sqNorm_le hsq_le_53
    have hpow_ge : 1 ≤ (sqNorm u) ^ (k - 1) := one_le_pow₀ hsq_ge
    have hpow_le : (sqNorm u) ^ k ≤ 3 := by
      have h1 : (sqNorm u) ^ k ≤ (1 + 1 / (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (sqNorm_nonneg u) hsq_le_step k
      have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have hstep : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
        calc (1 + 1 / (k : ℝ)) ^ k
            ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
          _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by congr 1; field_simp [hk_pos.ne']
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact h1.trans (h2.trans h3)
    have hden_le : (1 + (sqNorm u) ^ k) ^ 2 ≤ 16 := by
      have h0 : 0 ≤ 1 + (sqNorm u) ^ k := by positivity
      nlinarith
    rw [hg0_eq, hpou1, one_mul]
    rw [le_div_iff₀ (by positivity)]
    have hnum_ge : 8 * (k : ℝ) ^ 2 ≤ 8 * (k : ℝ) ^ 2 * (sqNorm u) ^ (k - 1) := by
      nlinarith [sq_nonneg (k : ℝ)]
    nlinarith [sq_nonneg (k : ℝ)]
  -- Compare integrals: ∫_{univ} g0 ≥ ∫_R g0 ≥ ∫_R (k^2/2) = (k^2/2) * a * b
  have hg0_nonneg : ∀ u, 0 ≤ g0 u := fun u => by
    rw [hg0_eq]
    have := sqNorm_nonneg u
    exact mul_nonneg (spherePou_nonneg 2 0 _) (by positivity)
  have hint_ge : (k : ℝ) ^ 2 / 2 * (a * b) ≤ ∫ u in S2.dom 0, g0 u := by
    have hstep1 : ∫ u in R, ((k : ℝ) ^ 2 / 2) ≤ ∫ u in R, g0 u :=
      setIntegral_mono_on (integrableOn_const (by rw [hR_vol]; exact ENNReal.ofReal_ne_top))
        hg0_int.integrableOn hR_meas hg0_bound
    have hstep2 : ∫ u in R, g0 u ≤ ∫ u in S2.dom 0, g0 u :=
      setIntegral_mono_set hg0_int.integrableOn (Eventually.of_forall hg0_nonneg)
        (Set.subset_univ R).eventuallyLE
    have hconst_int : ∫ _ in R, ((k : ℝ) ^ 2 / 2) = (k : ℝ) ^ 2 / 2 * (a * b) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hR_vol,
        ENNReal.toReal_ofReal (mul_nonneg ha_pos.le hb_pos.le), mul_comm]
    linarith
  have halg : Real.sqrt (2 * n + 2 : ℝ) / 64 = (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / 2 * (a * b)) := by
    have hk_eq : (k : ℝ) = 2 * (n : ℝ) + 2 := by push_cast [k]; ring
    rw [← hk_eq]
    dsimp only [a, b]
    have hsq : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    field_simp [hk_pos.ne', hsq]
    nlinarith [hsq2]
  have hgoal : (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / 2 * (a * b)) ≤
      (1 / 2 : ℝ) * ((∫ u in S2.dom 0, g0 u) + ∫ u in S2.dom 1,
        S2.pou 1 (S2.chart 1 u) *
        hsNormSq S2 S6 (fn n) 1 u (fun i => fderiv ℝ (fn n) (S2.chart 1 u) (chartBasis S2 1 u i)) *
        Real.sqrt (pullbackDet S2 1 u)) := by
    linarith
  simpa [halg] using hgoal

lemma dirichletEnergy_tendsto :
    Tendsto (fun n => dirichletEnergy S2 S6 (fn n)) atTop atTop := by
  refine tendsto_atTop_mono dirichletEnergy_lower_bound ?_
  rw [tendsto_atTop]
  intro M
  rw [Filter.eventually_atTop]
  let N : ℕ := Nat.ceil ((max M 0 * 64) ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hM : max M 0 * 64 ≤ Real.sqrt (2 * (n : ℝ) + 2) := by
    have hle : (max M 0 * 64) ^ 2 ≤ 2 * (n : ℝ) + 2 := by
      have h1 : (max M 0 * 64) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc max M 0 * 64 = Real.sqrt ((max M 0 * 64) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * (n : ℝ) + 2) := Real.sqrt_le_sqrt hle
  have hM' : M ≤ max M 0 := le_max_left M 0
  linarith

end

end OMA.S_mo_444316.Proof

open OMA.S_mo_444316 OMA.S_mo_444316.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_444316.main :=
  ⟨3, 7, 3, by norm_num, S2, S6, fn,
    fun n => (fn_contDiff n).contDiffOn,
    fn_mapsTo,
    fn_homotopic,
    ⟨0, fun n => by rw [pseudoHolomorphicEnergy_fn n]⟩,
    dirichletEnergy_tendsto⟩
