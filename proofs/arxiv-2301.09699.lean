import OMAStatements.S_arxiv_2301_09699
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open Set Filter Finset
open scoped Topology BigOperators

namespace Proof_S_arxiv_2301_09699

noncomputable section

private def logGamma (t : ℝ) := Real.log (Real.Gamma t)
private def logGammaApprox (N : ℕ) (t : ℝ) := Real.BohrMollerup.logGammaSeq t N
private def approxSlope (N : ℕ) (t : ℝ) :=
  Real.log (N : ℝ) - ∑ i ∈ range (N + 1), (t + i)⁻¹

private lemma lg_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logGamma (deriv Real.Gamma t / Real.Gamma t) t := by
  have hd : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma (fun i => by
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith)
  exact hd.hasDerivAt.log (Real.Gamma_pos_of_pos ht).ne'

private lemma ap_deriv (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logGammaApprox N) (approxSlope N t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => Real.log (u + i)) (t + i)⁻¹ t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [one_div] using ((hasDerivAt_id t).add_const (i : ℝ)).log hp.ne'
  change HasDerivAt (fun u : ℝ => u * Real.log (N : ℝ) + Real.log (N.factorial : ℝ) -
    ∑ i ∈ range (N + 1), Real.log (u + i)) _ t
  simpa [approxSlope] using
    (((hasDerivAt_id t).mul_const (Real.log (N : ℝ))).add_const
      (Real.log (N.factorial : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)

private lemma slope_deriv (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (approxSlope N) (∑ i ∈ range (N + 1), ((t + i)⁻¹)^2) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => (u + i)⁻¹) (-((t + i)⁻¹)^2) t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [div_eq_mul_inv, inv_pow] using ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  change HasDerivAt (fun u : ℝ => Real.log (N : ℝ) - ∑ i ∈ range (N + 1), (u + i)⁻¹) _ t
  simpa [sum_neg_distrib] using
    (hasDerivAt_const t (Real.log (N : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)

/-- Removing the first logarithmic term leaves a convex function. Its limit gives
strict convexity of log-Gamma when the first term is restored. -/
private lemma convex_ap_add_log (N : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun t => logGammaApprox N t + Real.log t) := by
  have hlog (i : ℕ) : ConcaveOn ℝ (Ioi 0) (fun t : ℝ => Real.log (t + i)) := by
    refine (strictConcaveOn_log_Ioi.concaveOn.translate_left (i : ℝ)).subset ?_ (convex_Ioi _)
    intro t ht
    change 0 < (i : ℝ) + t
    have h : 0 < t := ht
    positivity
  have hsum (m : ℕ) :
      ConcaveOn ℝ (Ioi 0) (fun t => ∑ i ∈ range m, Real.log (t + (i : ℝ) + 1)) := by
    induction m with
    | zero => simpa using (concaveOn_const (c := (0 : ℝ)) (convex_Ioi (0 : ℝ)))
    | succ m hm =>
        refine (hm.add (hlog (m + 1))).congr ?_
        intro t _
        simp [Finset.sum_range_succ, Nat.cast_add, add_assoc]
  have hlin : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t * Real.log (N : ℝ) + Real.log (N.factorial : ℝ)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linear_combination -(Real.log (N.factorial : ℝ)) * hab
  refine (hlin.sub (hsum N)).congr ?_
  intro t _
  simp [logGammaApprox, Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ', Nat.cast_add_one, add_assoc]
  ring

private lemma strict_ap (N : ℕ) : StrictConvexOn ℝ (Ioi 0) (logGammaApprox N) :=
  ((convex_ap_add_log N).sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

private lemma strict_lg : StrictConvexOn ℝ (Ioi 0) logGamma := by
  have h : ConvexOn ℝ (Ioi 0) (fun t => logGamma t + Real.log t) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    exact le_of_tendsto_of_tendsto
      ((Real.BohrMollerup.tendsto_log_gamma hz).add_const _)
      (((Real.BohrMollerup.tendsto_log_gamma hx).add_const _).const_smul a |>.add
        ((Real.BohrMollerup.tendsto_log_gamma hy).add_const _ |>.const_smul b))
      (Eventually.of_forall fun N => (convex_ap_add_log N).2 hx hy ha hb hab)
  exact (h.sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

private lemma convex_inverse {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : StrictConvexOn ℝ (Ioi 0) F)
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t)
    (hc' : 0 ≤ deriv F c) :
    StrictMonoOn F (Ici c) ∧ SurjOn F (Ioi c) (Ioi (F c)) := by
  have hs {u v : ℝ} (hu : c ≤ u) (huv : u < v) : F u < F v := by
    have hc0 : c ∈ Ioi (0 : ℝ) := hc
    have hu0 : u ∈ Ioi (0 : ℝ) := hc.trans_le hu
    have hv0 : v ∈ Ioi (0 : ℝ) := hu0.trans huv
    have hd0 : 0 ≤ deriv F u :=
      hc'.trans ((hF.strictMonoOn_deriv hd).monotoneOn hc0 hu0 hu)
    have hh := hd0.trans_lt (hF.deriv_lt_slope hu0 hv0 huv (hd u hu0))
    rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr huv), sub_pos] at hh
  refine ⟨fun _ hu _ _ huv => hs hu huv, ?_⟩
  intro z hz
  have hd1 : 0 < deriv F (c + 1) :=
    hc'.trans_lt (hF.strictMonoOn_deriv hd hc (by change 0 < c + 1; linarith) (by linarith))
  let v := c + 1 + (|z - F (c + 1)| + 1) / deriv F (c + 1)
  have hv : c + 1 < v := by
    dsimp [v]
    have : 0 < (|z - F (c + 1)| + 1) / deriv F (c + 1) := by positivity
    linarith
  have hp : 0 < v - (c + 1) := sub_pos.mpr hv
  have hslope := hF.convexOn.deriv_le_slope (show 0 < c + 1 by linarith)
    (show 0 < v by linarith) hv (hd _ (by linarith))
  rw [slope_def_field, le_div_iff₀ hp] at hslope
  have hv' : deriv F (c + 1) * (v - (c + 1)) = |z - F (c + 1)| + 1 := by
    dsimp [v]
    field_simp
    ring
  rw [hv'] at hslope
  have hzv : z ≤ F v := by linarith [le_abs_self (z - F (c + 1))]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith : c ≤ v)
    (fun t ht => (hd t (hc.trans_le ht.1)).continuousAt.continuousWithinAt)
    (show z ∈ Icc (F c) (F v) from ⟨hz.le, hzv⟩)
  have hct : c < t := lt_of_le_of_ne ht.1 (by
    intro h
    subst t
    exact hz.ne he)
  exact ⟨t, hct, he⟩

private def branch (F : ℝ → ℝ) (c : ℝ) := Function.invFunOn F (Ioi c)

private lemma branch_spec {F : ℝ → ℝ} {c z : ℝ}
    (hF : SurjOn F (Ioi c) (Ioi (F c))) (hz : F c < z) :
    c < branch F c z ∧ F (branch F c z) = z := by
  obtain ⟨t, ht, rfl⟩ := hF hz
  exact ⟨Function.invFunOn_mem ⟨t, ht, rfl⟩, Function.invFunOn_eq ⟨t, ht, rfl⟩⟩

private lemma branch_cont {F : ℝ → ℝ} {c z : ℝ}
    (hm : StrictMonoOn F (Ici c)) (hs : SurjOn F (Ioi c) (Ioi (F c)))
    (hz : F c < z) : ContinuousAt (branch F c) z := by
  have hy := branch_spec hs hz
  rw [Metric.continuousAt_iff]
  intro ε he
  let d := min (ε / 2) ((branch F c z - c) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith [hy.1])
  have hde : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let u := branch F c z - d
  let v := branch F c z + d
  have hu : c < u := by
    dsimp [u]
    have := min_le_right (ε / 2) ((branch F c z - c) / 2)
    linarith [hy.1]
  have huv : u < branch F c z ∧ branch F c z < v := by
    dsimp [u, v]
    constructor <;> linarith
  have hFu : F u < z := hy.2 ▸ hm hu.le hy.1.le huv.1
  have hFv : z < F v := hy.2 ▸ hm hy.1.le (hy.1.trans huv.2).le huv.2
  refine ⟨min (z - F u) (F v - z), lt_min (sub_pos.mpr hFu) (sub_pos.mpr hFv), ?_⟩
  intro w hw
  rw [Real.dist_eq, abs_lt] at hw
  have huw : F u < w := by linarith [hw.1, min_le_left (z - F u) (F v - z)]
  have hvw : w < F v := by linarith [hw.2, min_le_right (z - F u) (F v - z)]
  have hws := branch_spec hs ((hm self_mem_Ici hu.le hu).trans huw)
  have hl : u < branch F c w := by
    by_contra! hh
    exact huw.not_ge (hws.2 ▸ hm.monotoneOn hws.1.le hu.le hh)
  have hr : branch F c w < v := by
    by_contra! hh
    exact hvw.not_ge (hws.2 ▸ hm.monotoneOn (hu.le.trans (huv.1.trans huv.2).le) hws.1.le hh)
  rw [Real.dist_eq, abs_lt]
  dsimp [u] at hl
  dsimp [v] at hr
  constructor <;> linarith


private lemma branch_limit {F : ℝ → ℝ} {A : ℕ → ℝ → ℝ} {c z : ℝ}
    (hc : 0 < c) (hF : SurjOn F (Ioi c) (Ioi (F c)))
    (hm : StrictMonoOn F (Ici c)) (hz : F c < z)
    (hA : ∀ᶠ n in atTop, StrictMonoOn (A n) (Ici c) ∧ SurjOn (A n) (Ioi c) (Ioi (A n c)))
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun n => A n t) atTop (𝓝 (F t))) :
    Tendsto (fun n => branch (A n) c z) atTop (𝓝 (branch F c z)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hy := branch_spec hF hz
  let d := min (ε / 2) ((branch F c z - c) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith [hy.1])
  have hde : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let u := branch F c z - d
  let v := branch F c z + d
  have hu : c < u := by
    dsimp [u]
    have := min_le_right (ε / 2) ((branch F c z - c) / 2)
    linarith [hy.1]
  have huv : u < branch F c z ∧ branch F c z < v := by
    dsimp [u, v]
    constructor <;> linarith
  have hFu : F u < z := hy.2 ▸ hm hu.le hy.1.le huv.1
  have hFv : z < F v := hy.2 ▸ hm hy.1.le (hy.1.trans huv.2).le huv.2
  filter_upwards [hA, (ht u (hc.trans hu)).eventually_lt_const hFu,
    (ht v (hc.trans (hy.1.trans huv.2))).eventually_const_lt hFv] with n hn hnu hnv
  have hws := branch_spec hn.2 ((hn.1 self_mem_Ici hu.le hu).trans hnu)
  have hl : u < branch (A n) c z := by
    by_contra! hh
    exact hnu.not_ge (hws.2 ▸ hn.1.monotoneOn hws.1.le hu.le hh)
  have hr : branch (A n) c z < v := by
    by_contra! hh
    exact hnv.not_ge (hws.2 ▸ hn.1.monotoneOn (hu.le.trans (huv.1.trans huv.2).le) hws.1.le hh)
  rw [Real.dist_eq, abs_lt]
  dsimp [u] at hl
  dsimp [v] at hr
  constructor <;> linarith

/-- The inverse slope and the reciprocals of translated arguments generate a
class of nonnegative functions closed under the negative derivative. -/
private inductive Weight
  | zero
  | recip (i : ℕ)
  | slopeInv
  | add (u v : Weight)
  | mul (u v : Weight)

private def Weight.val (N : ℕ) (t : ℝ) : Weight → ℝ
  | .zero => 0
  | .recip i => (t + i)⁻¹
  | .slopeInv => (approxSlope N t)⁻¹
  | .add u v => u.val N t + v.val N t
  | .mul u v => u.val N t * v.val N t

private def weightSum : ℕ → Weight
  | 0 => .zero
  | n + 1 => .add (weightSum n) (.mul (.recip n) (.recip n))

private lemma weightSum_val (N n : ℕ) (t : ℝ) :
    (weightSum n).val N t = ∑ i ∈ range n, ((t + i)⁻¹)^2 := by
  induction n with
  | zero => simp [weightSum, Weight.val]
  | succ n ih => simp [weightSum, Weight.val, ih, Finset.sum_range_succ, pow_two]

private def Weight.next (N : ℕ) : Weight → Weight
  | .zero => .zero
  | .recip i => .mul (.recip i) (.recip i)
  | .slopeInv => .mul (.mul .slopeInv .slopeInv) (weightSum (N + 1))
  | .add u v => .add (u.next N) (v.next N)
  | .mul u v => .add (.mul (u.next N) v) (.mul u (v.next N))

private lemma weight_nonneg (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < approxSlope N t)
    (w : Weight) : 0 ≤ w.val N t := by
  induction w with
  | zero => simp [Weight.val]
  | recip i => simp only [Weight.val]; positivity
  | slopeInv => exact inv_nonneg.mpr hs.le
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

private lemma weight_deriv (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < approxSlope N t)
    (w : Weight) :
    HasDerivAt (fun u => w.val N u) (-((w.next N).val N t)) t := by
  induction w with
  | zero => simpa [Weight.val, Weight.next] using hasDerivAt_const t (0 : ℝ)
  | recip i =>
      have hp : 0 < t + (i : ℝ) := by positivity
      simpa [Weight.val, Weight.next, div_eq_mul_inv, inv_pow, pow_two] using
        ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  | slopeInv =>
      convert! (slope_deriv N ht).fun_inv hs.ne' using 1
      simp only [Weight.val, Weight.next, weightSum_val, div_eq_mul_inv, pow_two]
      ring
  | add u v hu hv =>
      convert! hu.fun_add hv using 1
      simp only [Weight.val, Weight.next]
      ring
  | mul u v hu hv =>
      convert! hu.fun_mul hv using 1
      simp only [Weight.val, Weight.next]
      ring

private def towerWeight (N : ℕ) : ℕ → Weight
  | 0 => .slopeInv
  | n + 1 => .mul ((towerWeight N n).next N) .slopeInv

private def approxInverseDerivatives (N : ℕ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun z => branch (logGammaApprox N) c z - 2
  | n + 1 => fun z => (-1 : ℝ)^n * (towerWeight N n).val N (branch (logGammaApprox N) c z)

private lemma ap_branch_deriv {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < approxSlope N c) (hz : logGammaApprox N c < z) :
    HasDerivAt (branch (logGammaApprox N) c) (approxSlope N (branch (logGammaApprox N) c z))⁻¹ z := by
  have hB := convex_inverse hc (strict_ap N) (fun t ht => (ap_deriv N ht).differentiableAt)
    (by rw [(ap_deriv N hc).deriv]; exact h.le)
  have hy := branch_spec hB.2 hz
  have hhy := hc.trans hy.1
  have hp := (strict_ap N).strictMonoOn_deriv (fun _ ht => (ap_deriv N ht).differentiableAt)
    hc hhy hy.1
  rw [(ap_deriv N hc).deriv, (ap_deriv N hhy).deriv] at hp
  exact (ap_deriv N hhy).of_local_left_inverse (branch_cont hB.1 hB.2 hz)
    (h.trans hp).ne' ((eventually_gt_nhds hz).mono fun _ hw => (branch_spec hB.2 hw).2)

private lemma ap_tower_deriv {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < approxSlope N c) (hz : logGammaApprox N c < z) (n : ℕ) :
    HasDerivAt (approxInverseDerivatives N c n) (approxInverseDerivatives N c (n + 1) z) z := by
  have hg := ap_branch_deriv hc h hz
  cases n with
  | zero => simpa [approxInverseDerivatives, towerWeight, Weight.val] using hg.sub_const 2
  | succ n =>
      have hs := convex_inverse hc (strict_ap N) (fun t ht => (ap_deriv N ht).differentiableAt)
        (by rw [(ap_deriv N hc).deriv]; exact h.le)
      have hy := (branch_spec hs.2 hz).1
      have hhy := hc.trans hy
      have hp := (strict_ap N).strictMonoOn_deriv
        (fun _ ht => (ap_deriv N ht).differentiableAt) hc hhy hy
      rw [(ap_deriv N hc).deriv, (ap_deriv N hhy).deriv] at hp
      convert! (((weight_deriv N hhy (h.trans hp) (towerWeight N n)).comp z hg).const_mul
        ((-1 : ℝ)^n)) using 1
      all_goals simp [approxInverseDerivatives, towerWeight, Weight.val, pow_succ]

private lemma ap_tower_sign {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < approxSlope N c) (hz : logGammaApprox N c < z) (n : ℕ) :
    0 ≤ (-1 : ℝ)^n * approxInverseDerivatives N c (n + 1) z := by
  have hs := convex_inverse hc (strict_ap N) (fun t ht => (ap_deriv N ht).differentiableAt)
    (by rw [(ap_deriv N hc).deriv]; exact h.le)
  have hy := (branch_spec hs.2 hz).1
  have hhy := hc.trans hy
  have hp := (strict_ap N).strictMonoOn_deriv
    (fun _ ht => (ap_deriv N ht).differentiableAt) hc hhy hy
  rw [(ap_deriv N hc).deriv, (ap_deriv N hhy).deriv] at hp
  simp only [approxInverseDerivatives, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  exact weight_nonneg N hhy (h.trans hp) _

private lemma iterated_rolle (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (r : Fin (n + 1) → ℝ) (hr : StrictMono r)
    (hb : ∀ i, b < r i) (hz : ∀ i, g 0 (r i) = 0) :
    ∃ t, b < t ∧ g n t = 0 := by
  classical
  induction n generalizing g with
  | zero => exact ⟨r 0, hb 0, hz 0⟩
  | succ n ih =>
      have hex (i : Fin (n + 1)) :
          ∃ t ∈ Ioo (r i.castSucc) (r i.succ), g 1 t = 0 := by
        have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self i.val
        refine exists_hasDerivAt_eq_zero (hr hi) (fun t ht => ?_)
          ((hz i.castSucc).trans (hz i.succ).symm) (fun t ht => hg 0 t ((hb _).trans ht.1))
        exact (hg 0 t ((hb _).trans_le ht.1)).continuousAt.continuousWithinAt
      choose w hw hwz using hex
      have hmono : StrictMono w := by
        intro i j hij
        have hle : i.succ ≤ j.castSucc := by
          exact Nat.succ_le_of_lt hij
        exact ((hw i).2.trans_le (hr.monotone hle)).trans (hw j).1
      obtain ⟨t, ht, hz⟩ := ih (fun k => g (k + 1)) (fun k t ht => hg (k + 1) t ht)
        w hmono (fun i => (hb _).trans (hw i).1) hwz
      exact ⟨t, ht, hz⟩

open Polynomial in
private lemma poly_iterate_eval {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) (t : ℝ) :
    ((Polynomial.derivative^[n]) P).eval t = (n.factorial : ℝ) * P.coeff n := by
  have hdeg : ((Polynomial.derivative^[n]) P).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative P n).trans (by omega)
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.eval_C, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

open Polynomial in
/-- Repeated Rolle gives the sign of the highest coefficient from the derivative
of the same order at a point between interpolation nodes. -/
private lemma coeff_sign_of_tower (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (hpos : ∀ t, b < t → 0 ≤ (-1 : ℝ)^n * g (n + 1) t)
    (s : Finset ℝ) (hcard : s.card = n + 2) (hb : ∀ t ∈ s, b < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ n + 1) (he : ∀ t ∈ s, P.eval t = g 0 t) :
    0 ≤ (-1 : ℝ)^n * P.coeff (n + 1) := by
  let G : ℕ → ℝ → ℝ := fun k t => g k t - ((Polynomial.derivative^[k]) P).eval t
  have hG k t (ht : b < t) : HasDerivAt (G k) (G (k + 1) t) t := by
    simpa [G, Function.iterate_succ_apply'] using
      (hg k t ht).fun_sub (((Polynomial.derivative^[k]) P).hasDerivAt t)
  let r := s.orderEmbOfFin hcard
  have hr i : r i ∈ s := s.orderEmbOfFin_mem hcard i
  obtain ⟨t, ht, hzero⟩ := iterated_rolle b (n + 1) G hG r r.strictMono
    (fun i => hb _ (hr i)) (fun i => sub_eq_zero.mpr (he _ (hr i)).symm)
  have heq : g (n + 1) t = ((n + 1).factorial : ℝ) * P.coeff (n + 1) :=
    (sub_eq_zero.mp hzero).trans (poly_iterate_eval hP t)
  have hpos' := hpos t ht
  rw [heq, mul_left_comm] at hpos'
  exact nonneg_of_mul_nonneg_right hpos' (by positivity)

open Polynomial Lagrange

private def interpolationPolynomial (f : ℝ → ℝ) (s : Finset ℝ) : ℝ[X] := interpolate s id f
private def dividedDifference (f : ℝ → ℝ) (s : Finset ℝ) (n : ℕ) := (interpolationPolynomial f s).coeff n

private lemma ip_degree (f : ℝ → ℝ) (s : Finset ℝ) : (interpolationPolynomial f s).degree < s.card :=
  degree_interpolate_lt f (Set.injOn_id _)

private lemma ip_eval {f : ℝ → ℝ} {s : Finset ℝ} {t : ℝ} (ht : t ∈ s) :
    (interpolationPolynomial f s).eval t = f t :=
  eval_interpolate_at_node f (Set.injOn_id _) ht

private lemma dd_formula (f : ℝ → ℝ) (s : Finset ℝ) :
    dividedDifference f s (s.card - 1) = ∑ t ∈ s, f t / ∏ u ∈ s.erase t, (t - u) := by
  rw [dividedDifference, Lagrange.coeff_eq_sum (v := id) (Set.injOn_id _) (ip_degree f s)]
  exact Finset.sum_congr rfl fun t ht => by simp only [id_eq, ip_eval ht]

private lemma dd_tendsto {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {s : Finset ℝ} {n : ℕ}
    (hn : s.card = n + 1) (h : ∀ t ∈ s, Tendsto (fun N => F N t) atTop (𝓝 (f t))) :
    Tendsto (fun N => dividedDifference (F N) s n) atTop (𝓝 (dividedDifference f s n)) := by
  have he (g : ℝ → ℝ) := dd_formula g s
  have hsub : s.card - 1 = n := by omega
  simp_rw [hsub] at he
  simp_rw [he]
  exact tendsto_finsetSum _ (fun t ht => (h t ht).div_const _)

private lemma ip_insert (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    interpolationPolynomial f (insert t s) = interpolationPolynomial f s + C (dividedDifference f (insert t s) s.card) * nodal s id := by
  classical
  let Q := nodal s (id : ℝ → ℝ)
  have hQ : Q.eval t ≠ 0 :=
    eval_nodal_not_at_node (fun u hu => by exact fun h => ht (h.symm ▸ hu))
  let d := (f t - (interpolationPolynomial f s).eval t) / Q.eval t
  let P := interpolationPolynomial f s + C d * Q
  have hcard : (insert t s).card = s.card + 1 := card_insert_of_notMem ht
  have hP : P.degree < ((insert t s).card : WithBot ℕ) := by
    rw [hcard]
    have h : P.degree ≤ (s.card : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le (ip_degree f s).le ?_)
      simpa [Q] using degree_mul_le_of_le (degree_C_le (a := d))
        (show Q.degree ≤ (s.card : WithBot ℕ) by simp [Q])
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self s.card)
  have heq : P = interpolationPolynomial f (insert t s) := by
    apply Lagrange.eq_interpolate_of_eval_eq (v := id) f (Set.injOn_id _) hP
    intro u hu
    simp only [id_eq, P, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp hu with rfl | hu
    · dsimp only [d]
      field_simp
      ring
    · rw [ip_eval hu, show Q.eval u = 0 from eval_nodal_at_node (v := id) hu,
        mul_zero, add_zero]
  have hcoeff : P.coeff s.card = d := by
    have hQ' : Q.coeff s.card = 1 := by
      rw [← show Q.natDegree = s.card from natDegree_nodal]
      exact (show Q.Monic from nodal_monic).coeff_natDegree
    simp only [P, coeff_add, coeff_C_mul, coeff_eq_zero_of_degree_lt (ip_degree f s),
      hQ', mul_one, zero_add]
  have hd : dividedDifference f (insert t s) s.card = d := by rw [dividedDifference, ← heq, hcoeff]
  rw [hd]
  exact heq.symm

private lemma ip_error (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    f t - (interpolationPolynomial f s).eval t = dividedDifference f (insert t s) s.card * ∏ u ∈ s, (t - u) := by
  have he := congrArg (Polynomial.eval t) (ip_insert f s ht)
  rw [ip_eval (mem_insert_self _ _), eval_add, eval_mul, eval_C, eval_nodal] at he
  simp only [id_eq] at he
  linarith only [he]

/-- Replacing an interpolation node changes the divided difference by the
difference of those nodes times the divided difference with both included. -/
private lemma dd_diff (f : ℝ → ℝ) (s : Finset ℝ) {b z : ℝ}
    (hb : b ∉ s) (hz : z ∉ s) (hbz : b < z) :
    dividedDifference f (insert z s) s.card =
      dividedDifference f (insert b s) s.card + (z - b) * dividedDifference f (insert z (insert b s)) (s.card + 1) := by
  classical
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz]
  have hne : (∏ u ∈ s, (z - u)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun u hu => sub_ne_zero.mpr (fun h => hz (h.symm ▸ hu)))
  have h := ip_error f (insert b s) hz'
  have he := congrArg (Polynomial.eval z) (ip_insert f s hb)
  simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at he
  rw [he, card_insert_of_notMem hb, prod_insert hb] at h
  have h' := ip_error f s hz
  apply mul_right_cancel₀ hne
  linear_combination h - h'

private def SignedInterp (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (s : Finset ℝ) (n : ℕ), s.card = n + 2 → (∀ t ∈ s, b < t) →
    0 ≤ (-1 : ℝ)^n * dividedDifference f s (n + 1)

private lemma lg_branch_signed {a : ℝ} (ha : 0 < a) (hd : deriv logGamma a = 0) :
    SignedInterp (logGamma a) (fun z => branch logGamma a z - 2) := by
  classical
  intro s n hn hs
  have hdiff (t : ℝ) (ht : 0 < t) := (lg_deriv ht).differentiableAt
  have hB := convex_inverse ha strict_lg hdiff (by rw [hd])
  have hne : s.Nonempty := card_pos.mp (by omega)
  let z := s.min' hne
  have hz : logGamma a < z := hs _ (min'_mem _ _)
  obtain ⟨c, hac, hcy⟩ := exists_between (branch_spec hB.2 hz).1
  have hc := ha.trans hac
  have hcz : logGamma c < z :=
    (branch_spec hB.2 hz).2 ▸ hB.1 hac.le (hac.trans hcy).le hcy
  have hdc : 0 < deriv logGamma c := by
    rw [← hd]
    exact strict_lg.strictMonoOn_deriv hdiff ha hc hac
  have hC := convex_inverse hc strict_lg hdiff hdc.le
  obtain ⟨d, had, hdc'⟩ := exists_between hac
  have hc0 : 0 < d := ha.trans had
  have hlt : logGamma d < logGamma c := hB.1 had.le hac.le hdc'
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (fun N => logGammaApprox N t) atTop (𝓝 (logGamma t)) :=
    Real.BohrMollerup.tendsto_log_gamma ht
  have hsl : ∀ᶠ N in atTop, 0 < approxSlope N c := by
    filter_upwards [(hlim d hc0).eventually_lt (hlim c hc) hlt] with N hN
    have hsec := (strict_ap N).convexOn.slope_le_of_hasDerivAt hc0 hc hdc' (ap_deriv N hc)
    apply lt_of_lt_of_le _ hsec
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hN) (sub_pos.mpr hdc')
  have hA : ∀ᶠ N in atTop, StrictMonoOn (logGammaApprox N) (Ici c) ∧
      SurjOn (logGammaApprox N) (Ioi c) (Ioi (logGammaApprox N c)) := hsl.mono fun N hN =>
    convex_inverse hc (strict_ap N) (fun t ht => (ap_deriv N ht).differentiableAt)
      (by rw [(ap_deriv N hc).deriv]; exact hN.le)
  have hbr (t : ℝ) (ht : t ∈ s) :
      Tendsto (fun N => approxInverseDerivatives N c 0 t) atTop (𝓝 (branch logGamma a t - 2)) := by
    have hct := hcz.trans_le (min'_le _ _ ht)
    have hcB := branch_spec hC.2 hct
    have haB := branch_spec hB.2 (hs _ ht)
    have heq : branch logGamma c t = branch logGamma a t :=
      hB.1.injOn (hac.trans hcB.1).le haB.1.le (hcB.2.trans haB.2.symm)
    simpa only [approxInverseDerivatives, heq] using (branch_limit hc hC.2 hC.1 hct hA hlim).sub_const 2
  have hcoef := dd_tendsto (n := n + 1) (by omega : s.card = (n + 1) + 1) hbr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hcoef.const_mul ((-1 : ℝ)^n))
  filter_upwards [hsl, (hlim c hc).eventually_lt_const hcz] with N hN hNz
  have hp := ip_degree (approxInverseDerivatives N c 0) s
  have hp' : (interpolationPolynomial (approxInverseDerivatives N c 0) s).natDegree ≤ n + 1 := by
    by_cases h0 : interpolationPolynomial (approxInverseDerivatives N c 0) s = 0
    · simp [h0]
    · rw [hn] at hp
      exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hp)
  exact coeff_sign_of_tower (logGammaApprox N c) n (approxInverseDerivatives N c)
    (fun k t ht => ap_tower_deriv hc hN ht k) (fun _ ht => ap_tower_sign hc hN ht n)
    s hn (fun t ht => hNz.trans_le (min'_le _ _ ht)) _ hp' (fun _ ht => ip_eval ht)

private def node (i : ℕ) : ℝ := Real.log ((i + 1).factorial : ℝ)

private lemma factorialReal_pos (i : ℕ) : 0 < (i.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos i

private lemma node_mono : StrictMono node := by
  intro i j hij
  apply Real.log_lt_log (factorialReal_pos _)
  exact_mod_cast Nat.factorial_lt_of_lt (by omega : 0 < i + 1) (by omega : i + 1 < j + 1)

private lemma node_zero : node 0 = 0 := by simp [node]

private lemma node_nonneg (i : ℕ) : 0 ≤ node i := by
  rw [← node_zero]
  exact node_mono.monotone (Nat.zero_le _)

private def nodes (n : ℕ) : Finset ℝ := (range n).image node

private lemma nodes_card (n : ℕ) : (nodes n).card = n := by
  simp [nodes, Finset.card_image_of_injective, node_mono.injective]

private lemma node_notMem (n : ℕ) : node n ∉ nodes n := by
  intro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact (Nat.ne_of_lt (Finset.mem_range.mp hi)) (node_mono.injective he)

private lemma nodes_succ (n : ℕ) : nodes (n + 1) = insert (node n) (nodes n) := by
  simp [nodes, Finset.range_add_one]

private lemma nodes_nonneg {n : ℕ} {u : ℝ} (hu : u ∈ nodes n) : 0 ≤ u := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact node_nonneg i

private lemma prod_nodes (n : ℕ) (f : ℝ → ℝ) :
    ∏ u ∈ nodes n, f u = ∏ i ∈ range n, f (node i) :=
  Finset.prod_image (fun _ _ _ _ h => node_mono.injective h)

private lemma left_nodal (s : Finset ℝ) (b : ℝ) :
    (∏ u ∈ s, (b - u)) = (-1 : ℝ)^s.card * ∏ u ∈ s, (u - b) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- At a point left of every node, the interpolants decrease and are bounded
below by the target function. -/
private lemma left_error_bounds {f : ℝ → ℝ} {L b : ℝ} (hf : SignedInterp L f)
    (hb : L < b) (hb0 : b < 0) (n : ℕ) (hn : 1 ≤ n) :
    f b ≤ (interpolationPolynomial f (nodes n)).eval b ∧ (interpolationPolynomial f (nodes n)).eval b ≤ f 0 := by
  classical
  have hbmem (k : ℕ) : b ∉ nodes k := fun h => hb0.not_ge (nodes_nonneg h)
  have hnpos (k : ℕ) : 0 ≤ ∏ u ∈ nodes k, (u - b) :=
    prod_nonneg fun u hu => sub_nonneg.mpr (hb0.le.trans (nodes_nonneg hu))
  have hs (t : ℝ) (ht : L < t) (k : ℕ) (ht' : t ∉ nodes (k+1)) :
      0 ≤ (-1 : ℝ)^k * dividedDifference f (insert t (nodes (k+1))) (k+1) := by
    apply hf _ k
    · simp [Finset.card_insert_of_notMem ht', nodes_card]
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ht
      · exact hb.trans (hb0.trans_le (nodes_nonneg hu))
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := ip_error f (nodes (k+1)) (hbmem (k+1))
    rw [nodes_card, left_nodal, nodes_card, pow_succ] at h
    have hnon := mul_nonneg (hs b hb k (hbmem (k+1))) (hnpos (k+1))
    linarith only [show f b - (interpolationPolynomial f (nodes (k+1))).eval b =
      - (((-1 : ℝ)^k * dividedDifference f (insert b (nodes (k+1))) (k+1)) *
        ∏ u ∈ nodes (k+1), (u - b)) from h.trans (by ring), hnon]
  · induction n, hn using Nat.le_induction with
    | base => simp [nodes, node_zero, interpolationPolynomial]
    | succ k hk ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [nodes_succ]
        have h := congrArg (Polynomial.eval b) (ip_insert f (nodes (m+1)) (node_notMem (m+1)))
        simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at h
        rw [nodes_card, left_nodal, nodes_card, pow_succ] at h
        have hnon := mul_nonneg
          (hs (node (m+1)) (hb.trans (hb0.trans_le (node_nonneg _))) m (node_notMem _))
          (hnpos (m+1))
        linarith only [ih, hnon, show
          (interpolationPolynomial f (insert (node (m+1)) (nodes (m+1)))).eval b =
            (interpolationPolynomial f (nodes (m+1))).eval b -
              (((-1 : ℝ)^m * dividedDifference f (insert (node (m+1)) (nodes (m+1))) (m+1)) *
                ∏ u ∈ nodes (m+1), (u - b)) from h.trans (by ring)]

private def ratio (b z : ℝ) (i : ℕ) := |z - node i| / (node i - b)

private lemma remainder_bound {f : ℝ → ℝ} {L b z : ℝ} (hf : SignedInterp L f)
    (hb : L < b) (hb0 : b < 0) (hbz : b < z) (n : ℕ) (hn : 1 ≤ n) :
    |f z - (interpolationPolynomial f (nodes n)).eval z| ≤
      (∏ i ∈ range n, ratio b z i) * (f 0 - f b) := by
  classical
  have hbase := left_error_bounds hf hb hb0 n hn
  have hnon : 0 ≤ f 0 - f b := sub_nonneg.mpr (hbase.1.trans hbase.2)
  by_cases hz : z ∈ nodes n
  · rw [ip_eval hz, sub_self, abs_zero]
    exact mul_nonneg (prod_nonneg fun i _ => div_nonneg (abs_nonneg _) (by
      linarith [node_nonneg i])) hnon
  have hb' : b ∉ nodes n := fun h => hb0.not_ge (nodes_nonneg h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let s := nodes (k+1)
  have hcard : s.card = k+1 := nodes_card _
  have hs (u : ℝ) (hu : u ∈ s) : b < u := hb0.trans_le (nodes_nonneg hu)
  let A := dividedDifference f (insert z s) (k+1)
  let B := dividedDifference f (insert b s) (k+1)
  let C' := dividedDifference f (insert z (insert b s)) (k+2)
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz, s]
  have hrs (t : ℝ) (ht : L < t) : ∀ u ∈ insert t s, L < u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ht
    · exact hb.trans (hs _ hu)
  have hA : 0 ≤ (-1 : ℝ)^k * A :=
    hf (insert z s) k (by rw [card_insert_of_notMem (show z ∉ s from hz), hcard]) (hrs z (hb.trans hbz))
  have hB : 0 ≤ (-1 : ℝ)^k * B :=
    hf (insert b s) k (by rw [card_insert_of_notMem (show b ∉ s from hb'), hcard]) (hrs b hb)
  have hC : 0 ≤ (-1 : ℝ)^(k+1) * C' := by
    apply hf _ (k+1)
    · rw [card_insert_of_notMem hz', card_insert_of_notMem (show b ∉ s from hb'), hcard]
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hb.trans hbz
      · exact hrs b hb _ hu
  have hD := dd_diff f s hb' hz hbz
  rw [hcard] at hD
  have hle : |A| ≤ |B| := by
    have hσ : |(-1 : ℝ)^k| = 1 := by simp
    have hC' : (-1 : ℝ)^k * C' ≤ 0 := by
      rw [pow_succ, mul_neg_one, neg_mul, neg_nonneg] at hC
      exact hC
    calc
      |A| = |(-1 : ℝ)^k * A| := by rw [abs_mul, hσ, one_mul]
      _ = (-1 : ℝ)^k * A := abs_of_nonneg hA
      _ ≤ (-1 : ℝ)^k * B := by
        change A = B + (z-b)*C' at hD
        rw [hD, mul_add, mul_left_comm ((-1 : ℝ)^k)]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbz.le) hC')
      _ = |B| := by rw [← abs_of_nonneg hB, abs_mul, hσ, one_mul]
  have hez := ip_error f s hz
  have heb := ip_error f s hb'
  rw [hcard] at hez heb
  let P := ∏ u ∈ s, |z-u|
  let Q := ∏ u ∈ s, (u-b)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 < Q := prod_pos fun u hu => sub_pos.mpr (hs _ hu)
  have hQ' : |f b - (interpolationPolynomial f s).eval b| = |B| * Q := by
    rw [heb, abs_mul, Finset.abs_prod]
    congr 1
    exact Finset.prod_congr rfl fun u hu => by rw [abs_of_neg (sub_neg.mpr (hs u hu))]; ring
  have hr : (∏ i ∈ range (k+1), ratio b z i) = P / Q := by
    change (∏ i ∈ range (k+1), |z-node i| / (node i-b)) = P / Q
    rw [Finset.prod_div_distrib, ← prod_nodes (k+1) (fun u => |z-u|),
      ← prod_nodes (k+1) (fun u => u-b)]
  rw [hez, abs_mul, Finset.abs_prod, hr]
  change |A| * P ≤ P / Q * (f 0 - f b)
  calc
    |A| * P ≤ |B| * P := mul_le_mul_of_nonneg_right hle hP
    _ = P / Q * (|B| * Q) := by field_simp
    _ ≤ P / Q * (f 0 - f b) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hP hQ.le)
      rw [← hQ', abs_of_nonpos (sub_nonpos.mpr hbase.1)]
      linarith [hbase.2]

private lemma node_tendsto : Tendsto node atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_atTop_mono (fun i => ?_) (Real.tendsto_log_atTop.comp hnat)
  apply Real.log_le_log (by positivity)
  change ((i+1 : ℕ) : ℝ) ≤ ((i+1).factorial : ℝ)
  exact_mod_cast Nat.self_le_factorial (i+1)

private lemma logNode_bound (i : ℕ) :
    node i ≤ (i + 2 : ℝ) * Real.log (i + 2) := by
  have h : node i ≤ (i + 1 : ℝ) * Real.log (i + 1) := by
    rw [node, ← Nat.cast_add_one, ← Real.log_pow]
    apply Real.log_le_log (factorialReal_pos _)
    exact_mod_cast Nat.factorial_le_pow (i+1)
  refine h.trans ?_
  apply mul_le_mul
  · linarith
  · apply Real.log_le_log (by positivity)
    linarith
  · exact Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  · positivity

private lemma loglog_step (t : ℝ) (ht : 1 < t) :
    Real.log (Real.log (t+1)) - Real.log (Real.log t) ≤ 1 / (t * Real.log t) := by
  have ht' : 0 < t := by linarith
  have ht1 : 0 < t+1 := by positivity
  have hL : 0 < Real.log t := Real.log_pos ht
  have hU : 0 < Real.log (t+1) := Real.log_pos (by linarith)
  have hlog : Real.log (t+1) - Real.log t ≤ 1 / t := by
    rw [← Real.log_div ht1.ne' ht'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ht1 ht')).trans ?_
    field_simp
    linarith
  calc
    Real.log (Real.log (t+1)) - Real.log (Real.log t) ≤
        (Real.log (t+1) - Real.log t) / Real.log t := by
      rw [← Real.log_div hU.ne' hL.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hU hL)).trans ?_
      field_simp
      linarith
    _ ≤ (1 / t) / Real.log t := div_le_div_of_nonneg_right hlog hL.le
    _ = 1 / (t * Real.log t) := by ring

private lemma ratio_step {b z : ℝ} (hb : b < 0) (hbz : b < z) (i : ℕ)
    (hi : z ≤ node i) (hi' : -b ≤ Real.log (i+2 : ℝ)) :
    ratio b z i ≤ Real.exp ((z-b)/2 *
      (Real.log (Real.log (i+2 : ℝ)) - Real.log (Real.log (i+3 : ℝ)))) := by
  let t : ℝ := i + 2
  let p := t * Real.log t
  have ht : 1 < t := by dsimp [t]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hL := Real.log_pos ht
  have hp : 0 < p := mul_pos (by linarith) hL
  have hden : 0 < node i - b := sub_pos.mpr (hb.trans_le (node_nonneg i))
  have hden' : node i - b ≤ 2*p := by
    have hi'' : Real.log t ≤ p := by
      dsimp [p]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) hL.le]
    have hnode : node i ≤ p := logNode_bound i
    change -b ≤ Real.log t at hi'
    linarith
  have hdelta :
      (z-b)/2 * (Real.log (Real.log (t+1)) - Real.log (Real.log t)) ≤
        (z-b)/(node i-b) := by
    calc
      _ ≤ (z-b)/2 * (1 / p) :=
        mul_le_mul_of_nonneg_left (loglog_step t ht) (by linarith)
      _ = (z-b)/(2*p) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hbz.le) hden hden'
  have hratio : ratio b z i = 1 - (z-b)/(node i-b) := by
    rw [ratio, abs_of_nonpos (sub_nonpos.mpr hi)]
    field_simp
    ring
  rw [hratio]
  have he := Real.add_one_le_exp (-((z-b)/(node i-b)))
  rw [neg_add_eq_sub] at he
  refine he.trans (Real.exp_le_exp.mpr ?_)
  have ht' : t + 1 = (i + 3 : ℝ) := by dsimp [t]; ring
  rw [← ht']
  linarith

/-- A telescoping log-log bound controls the interpolation remainder product. -/
private lemma ratio_prod_limit {b z : ℝ} (hb : b < 0) (hbz : b < z) :
    Tendsto (fun n => ∏ i ∈ range n, ratio b z i) atTop (𝓝 0) := by
  let LL (i : ℕ) := Real.log (Real.log (i + 2 : ℝ))
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlog : Tendsto (fun n : ℕ => Real.log (n + 2 : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Nat.cast_add] using Real.tendsto_log_atTop.comp hnat
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hlog
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp node_tendsto z).and (tendsto_atTop.mp hlog (-b)))
  have hn (i : ℕ) : 0 ≤ ratio b z i :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hb.le.trans (node_nonneg i)))
  let c := (z-b)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hprod (n : ℕ) : (∏ i ∈ range n, ratio b z (K+i)) ≤ Real.exp (c*(LL K-LL (K+n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        have h := hK (K+n) (by omega)
        have hstep := ratio_step hb hbz (K+n) h.1 h.2
        have hstep' : ratio b z (K+n) ≤ Real.exp (c*(LL (K+n)-LL (K+(n+1)))) := by
          have he : ((K + (n+1) : ℕ) : ℝ) + 2 = ((K+n : ℕ) : ℝ) + 3 := by
            push_cast
            ring
          simpa only [LL, c, he] using hstep
        refine (mul_le_mul ih hstep' (hn _) (Real.exp_nonneg _)).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
  have hLL' : Tendsto (fun n => LL (K+n)) atTop atTop := by
    simpa [Function.comp_def, Nat.add_comm] using hLL.comp (tendsto_add_atTop_nat K)
  have hExp : Tendsto (fun n => Real.exp (c*(LL K-LL (K+n)))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have he : Tendsto (fun n => c * LL (K+n)) atTop atTop := hLL'.const_mul_atTop hc
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [tendsto_atTop.mp he (c*LL K-y)] with n hn
    change c*(LL K-LL (K+n)) ≤ y
    linarith only [hn, show c * (LL K - LL (K+n)) = c * LL K - c * LL (K+n) by ring]
  have htail := squeeze_zero (fun n => prod_nonneg fun i _ => hn (K+i)) hprod hExp
  apply (tendsto_add_atTop_iff_nat K).mp
  have hlim := htail.const_mul (∏ i ∈ range K, ratio b z i)
  simpa only [mul_zero, Nat.add_comm _ K, Finset.prod_range_add] using hlim

private lemma interp_limit {f : ℝ → ℝ} {L z : ℝ} (hf : SignedInterp L f)
    (hL : L < 0) (hz : L < z) :
    Tendsto (fun n => (interpolationPolynomial f (nodes n)).eval z) atTop (𝓝 (f z)) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hL hz)
  have hb0 := hb'.trans_le (min_le_left _ _)
  have hbz := hb'.trans_le (min_le_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := ((ratio_prod_limit hb0 hbz).mul_const (f 0-f b)).eventually_lt_const
    (show 0*(f 0-f b) < ε by simpa)
  filter_upwards [hlim, eventually_ge_atTop 1] with n hn hn'
  rw [Real.dist_eq, abs_sub_comm]
  exact (remainder_bound hf hb hb0 hbz _ hn').trans_lt hn

private def interpTerm (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :=
  dividedDifference f (nodes (n+1)) n * ∏ i ∈ range n, (z - node i)

private lemma interp_sum_range (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :
    (∑ i ∈ range n, interpTerm f z i) = (interpolationPolynomial f (nodes n)).eval z := by
  induction n with
  | zero => simp [nodes, interpolationPolynomial]
  | succ n ih =>
      have h := congrArg (Polynomial.eval z) (ip_insert f (nodes n) (node_notMem n))
      simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq, nodes_card,
        ← nodes_succ, prod_nodes] at h
      rw [Finset.sum_range_succ, ih, interpTerm]
      exact h.symm

/-- Beyond the last node below the evaluation point, the terms have a fixed
sign, so convergence of the ordered finite sums implies summability. -/
private lemma interp_hassum {f : ℝ → ℝ} {L z : ℝ} (hf : SignedInterp L f)
    (hL : L < 0) (hz : L < z) : HasSum (interpTerm f z) (f z) := by
  classical
  let T := interpTerm f z
  have hlim : Tendsto (fun n => ∑ i ∈ range n, T i) atTop (𝓝 (f z)) := by
    simpa only [T, interp_sum_range] using interp_limit hf hL hz
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp node_tendsto z)
  let P := ∏ i ∈ range (K+1), (z-node i)
  let Q (n : ℕ) := ∏ i ∈ range n, (node (K+1+i)-z)
  have hQ (n : ℕ) : 0 ≤ Q n := by
    exact prod_nonneg fun i _ => sub_nonneg.mpr (hK _ (by omega))
  let D (n : ℕ) := dividedDifference f (nodes (K+1+n+1)) (K+1+n)
  have hD (n : ℕ) : 0 ≤ (-1 : ℝ)^(K+n) * D n := by
    have he : K+1+n=K+n+1 := by omega
    change 0 ≤ (-1 : ℝ)^(K+n) * dividedDifference f (nodes (K+1+n+1)) (K+1+n)
    rw [he]
    apply hf _ (K+n)
    · rw [nodes_card]
    · intro u hu
      exact hL.trans_le (nodes_nonneg hu)
  have ht (n : ℕ) : T (n+(K+1)) = D n * (P * ((-1 : ℝ)^n * Q n)) := by
    have he : n+(K+1)=K+1+n := by omega
    rw [he]
    change D n * (∏ i ∈ range (K+1+n), (z-node i)) = _
    rw [Finset.prod_range_add]
    congr 2
    change (∏ i ∈ range n, (z-node (K+1+i))) =
      (-1 : ℝ)^n * ∏ i ∈ range n, (node (K+1+i)-z)
    have hp : (∏ _i ∈ range n, (-1 : ℝ)) = (-1 : ℝ)^n := by simp
    rw [← hp, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  refine (Summable.hasSum_iff_tendsto_nat ?_).mpr hlim
  apply (summable_nat_add_iff (K+1)).mp
  by_cases hP : P = 0
  · change Summable (fun n => T (n+(K+1)))
    have hzero : (fun n => T (n+(K+1))) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      rw [ht, hP, zero_mul, mul_zero]
    rw [hzero]
    exact summable_zero
  have hscale : (-1 : ℝ)^K * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hP
  apply (summable_mul_left_iff hscale).mp
  have hnn (n : ℕ) : 0 ≤ ((-1 : ℝ)^K * P) * T (n+(K+1)) := by
    rw [ht]
    calc
      _ = P^2 * (((-1 : ℝ)^(K+n) * D n) * Q n) := by rw [pow_add]; ring
      _ ≥ 0 := mul_nonneg (sq_nonneg P) (mul_nonneg (hD n) (hQ n))
  refine ((hasSum_iff_tendsto_nat_of_nonneg hnn
    (((-1 : ℝ)^K * P) * (f z - ∑ i ∈ range (K+1), T i))).mpr ?_).summable
  have hh := (tendsto_add_atTop_iff_nat (K+1)).mpr hlim
  have hh' : Tendsto (fun n => ∑ i ∈ range n, T (i+(K+1))) atTop
      (𝓝 (f z - ∑ i ∈ range (K+1), T i)) := by
    refine (hh.sub_const _).congr (fun n => ?_)
    rw [show n+(K+1)=K+1+n from by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  simpa only [Finset.mul_sum] using hh'.const_mul ((-1 : ℝ)^K * P)

open OMA.S_arxiv_2301_09699

private lemma erase_range_split (n k : ℕ) (hk : k ≤ n) :
    (range (n+1)).erase k = range k ∪ (range (n-k)).image (fun i => k+i+1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hi
    by_cases h : i < k
    · exact Or.inl h
    · exact Or.inr ⟨i-k-1, by omega, by omega⟩
  · rintro (hi | ⟨j, hj, rfl⟩) <;> omega

private lemma node_sub_node (k i : ℕ) :
    node k - node i =
      Real.log (((k + 1).factorial : ℝ) / ((i + 1).factorial : ℝ)) :=
  (Real.log_div (factorialReal_pos _).ne' (factorialReal_pos _).ne').symm

private lemma newtonCoeff_interp (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (node k) = k) (n : ℕ) :
    newtonCoeff n = dividedDifference f (nodes (n+1)) n := by
  classical
  have h := dd_formula f (nodes (n+1))
  rw [nodes_card, Nat.add_sub_cancel] at h
  rw [newtonCoeff, h]
  simp only [nodes]
  rw [Finset.sum_image (fun _ _ _ _ h => node_mono.injective h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hf k, ← Finset.image_erase node_mono.injective, Finset.prod_image
    (fun _ _ _ _ h => node_mono.injective h)]
  congr 1
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hd : Disjoint (range k) ((range (n-k)).image (fun i => k+i+1)) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    have := mem_range.mp hi
    omega
  rw [erase_range_split n k hk', Finset.prod_union hd, Finset.prod_image (by
    intro i _ j _ h
    change k+i+1 = k+j+1 at h
    omega)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (node_sub_node k i).symm
  · exact Finset.prod_congr rfl fun i _ => (node_sub_node k (k+i+1)).symm

private lemma newtonTerm_interp (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (node k) = k)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    newtonTerm x n = interpTerm f (Real.log x) n := by
  rw [newtonTerm, interpTerm, newtonCoeff_interp f hf]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    Real.log_div hx.ne' (factorialReal_pos _).ne'

private lemma lg_node (k : ℕ) : logGamma ((k : ℝ) + 2) = node k := by
  have h := Real.Gamma_nat_eq_factorial (k + 1)
  unfold logGamma node
  rw [← h]
  push_cast
  ring_nf

private lemma stationary_lt_two {a : ℝ} (ha : 0 < a) (hd : deriv logGamma a = 0) :
    a < 2 := by
  have h1 : logGamma 1 = 0 := by simp [logGamma, Real.Gamma_one]
  have h2 : logGamma 2 = 0 := by simp [logGamma]
  have hs := strict_lg.slope_lt_deriv (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num) (lg_deriv (by norm_num)).differentiableAt
  have hp : 0 < deriv logGamma 2 := by
    simpa [slope_def_field, h1, h2] using hs
  by_contra! h
  have hm := strict_lg.strictMonoOn_deriv (fun _ ht => (lg_deriv ht).differentiableAt)
  have hle := hm.monotoneOn (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) ha h
  linarith

theorem inverse_gamma_series (a : ℝ) (ha : 0 < a) (hd : deriv Real.Gamma a = 0)
    (x : ℝ) (hx : Real.Gamma a < x) :
    ∃ y : ℝ, a < y ∧ Real.Gamma y = x ∧ HasSum (newtonTerm x) (y - 2) := by
  have hd' : deriv logGamma a = 0 := by rw [(lg_deriv ha).deriv, hd, zero_div]
  have ha2 := stationary_lt_two ha hd'
  have hm := convex_inverse ha strict_lg (fun _ ht => (lg_deriv ht).differentiableAt) (by rw [hd'])
  have hL : logGamma a < 0 := by
    have h := hm.1 self_mem_Ici ha2.le ha2
    simpa [logGamma, Real.Gamma_two] using h
  have hx0 := (Real.Gamma_pos_of_pos ha).trans hx
  have hlog : logGamma a < Real.log x := Real.log_lt_log (Real.Gamma_pos_of_pos ha) hx
  let y := branch logGamma a (Real.log x)
  have hy : a < y ∧ logGamma y = Real.log x := branch_spec hm.2 hlog
  have hyeq : Real.Gamma y = x :=
    Real.strictMonoOn_log.injOn (Real.Gamma_pos_of_pos (ha.trans hy.1)) hx0 hy.2
  let f : ℝ → ℝ := fun z => branch logGamma a z - 2
  have hf : SignedInterp (logGamma a) f := lg_branch_signed ha hd'
  have hnode (n : ℕ) : f (node n) = n := by
    have hpre : a < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hv := branch_spec hm.2 (hL.trans_le (node_nonneg n))
    have he : branch logGamma a (node n) = (n : ℝ) + 2 :=
      hm.1.injOn hv.1.le hpre.le (hv.2.trans (lg_node n).symm)
    simp [f, he]
  have hs := interp_hassum hf hL hlog
  refine ⟨y, hy.1, hyeq, ?_⟩
  rw [show newtonTerm x = interpTerm f (Real.log x) from funext (newtonTerm_interp f hnode hx0)]
  exact hs

end
end Proof_S_arxiv_2301_09699

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_09699.main := by
  exact Proof_S_arxiv_2301_09699.inverse_gamma_series
