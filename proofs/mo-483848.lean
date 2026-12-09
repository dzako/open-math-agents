import OMAStatements.S_mo_483848
import Mathlib

/-!
# Disproof of Question 1 of MathOverflow 483848

Credit: @Andyi955

We refute `OMA.S_mo_483848.main` in dimension `d = 2` using the open connected slit plane
`Ω = ℝ² \ ([0, ∞) × {0})`. Since the slit ray has Lebesgue measure zero, `|Ω ∩ B_r(a)| = π r²`
for every `a ∈ Ω` and `r > 0`, so `Ω` is a `2`-set.

For each `N ≥ 0`, we define the bounded measurable function
`u_N(x, y) = 1_{y > 0} · min(max(0, -log(2 |x - 1|)), N)` (taking value `N` on `{x = 1, y > 0}`).
We show:
1. `u_N ∈ BMO(Ω)` with `0 ≤ u_N ≤ N`.
2. `|u_N|_{BMO(Ω)} ≥ N / 16`, witnessed by the ball centered at `(1, δ/8)` of radius `δ/2`
   where `δ = (1/2) exp(-N)`, which crosses the slit and contains two disjoint sub-balls of
   measure `1/16` of the ball on which `u_N ≡ N` and `u_N ≡ 0` respectively.
3. `|u_N|^*_{BMO(Ω)} ≤ 8` uniformly in `N`, by analyzing interior balls `B_r(x₀, y₀) ⊆ Ω`
   according to whether they lie in `{y < 0}`, in `{y > 0}`, or cross `{y = 0}` (in which case
   they must have `x₀ < 0`, forcing `r > 1/2` whenever they meet the support `{1/2 < x < 3/2}`).

Taking `N > 128 C` contradicts `|u_N|_{BMO(Ω)} ≤ C |u_N|^*_{BMO(Ω)}` for every `C > 0`.
-/

namespace OMA.S_mo_483848.Disproof

open MeasureTheory
open scoped ENNReal

/-- Helper to construct points in `ℝ²` as `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp]
lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

/-- The nonnegative `x`-axis ray `[0, ∞) × {0}` in `ℝ²`. -/
def slitRay : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 1 = 0}

/-- The slit plane `ℝ² \ ([0, ∞) × {0})`. -/
def slitPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  slitRayᶜ

lemma isOpen_slitPlane : IsOpen slitPlane := by
  have h0 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} :=
    isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  exact (h0.inter h1).isOpen_compl

lemma isConnected_slitPlane : IsConnected slitPlane := by
  let Utop : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1}
  let Ubot : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 < 0}
  let Uleft : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 < 0}
  have hEq : slitPlane = (Utop ∪ Uleft) ∪ Ubot := by
    ext p
    simp only [slitPlane, slitRay, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
      Utop, Ubot, Uleft]
    constructor
    · intro h
      by_cases hp1 : p 1 = 0
      · left; right
        by_contra hp0
        exact h ⟨not_lt.mp hp0, hp1⟩
      · rcases lt_or_gt_of_ne hp1 with hlt | hgt
        · right; exact hlt
        · left; left; exact hgt
    · rintro ((h | h) | h) ⟨hp0, hp1⟩ <;> linarith
  have hconv_top : Convex ℝ Utop := by
    intro x hx y hy a b ha hb hab
    change 0 < x 1 at hx
    change 0 < y 1 at hy
    change 0 < a * x 1 + b * y 1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hconv_bot : Convex ℝ Ubot := by
    intro x hx y hy a b ha hb hab
    change x 1 < 0 at hx
    change y 1 < 0 at hy
    change a * x 1 + b * y 1 < 0
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hconv_left : Convex ℝ Uleft := by
    intro x hx y hy a b ha hb hab
    change x 0 < 0 at hx
    change y 0 < 0 at hy
    change a * x 0 + b * y 0 < 0
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have h1 : IsPreconnected (Utop ∪ Uleft) :=
    hconv_top.isPreconnected.union (mkPt (-1) 1) (by simp [Utop]) (by simp [Uleft])
      hconv_left.isPreconnected
  have h2 : IsPreconnected ((Utop ∪ Uleft) ∪ Ubot) :=
    h1.union (mkPt (-1) (-1)) (Or.inr (by simp [Uleft])) (by simp [Ubot])
      hconv_bot.isPreconnected
  refine ⟨⟨mkPt (-1) 0, ?_⟩, hEq ▸ h2⟩
  simp [slitPlane, slitRay]

lemma volume_y_eq_zero : volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} = 0 := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = {p | p 1 = 0} := by
    ext p; rfl
  have hne : L ≠ ⊤ := by
    intro htop
    have hmem : mkPt 0 1 ∈ L := htop ▸ Submodule.mem_top
    have h1 : (mkPt 0 1) 1 = 0 := hmem
    simp at h1
  rw [← hL]
  exact Measure.addHaar_submodule volume L hne

lemma volume_slitRay : volume slitRay = 0 :=
  measure_mono_null (fun _ hp => hp.2) volume_y_eq_zero

lemma ae_eq_slitPlane_inter (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (slitPlane ∩ s : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] s := by
  have hdiff : slitPlane ∩ s = s \ slitRay := by
    ext p; simp [slitPlane, and_comm]
  rw [hdiff]
  exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_slitRay)

lemma volume_slitPlane_inter (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (slitPlane ∩ s) = volume s :=
  measure_congr (ae_eq_slitPlane_inter s)

lemma volume_ball_two (a : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hgamma : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  rw [hsq, hgamma, div_one, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

lemma volume_real_ball_two (a : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball a r) = Real.pi * r ^ 2 := by
  rw [Measure.real, volume_ball_two a hr, ENNReal.toReal_ofReal (by positivity)]

lemma isDSet_slitPlane : IsDSet slitPlane := by
  refine ⟨Real.pi, Real.pi_pos, fun a _ r hr => ?_⟩
  rw [volume_slitPlane_inter, volume_ball_two a hr.le]

lemma coord_dist_le (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  have h := PiLp.norm_apply_le (p - q) i
  simpa [dist_eq_norm, Real.norm_eq_abs] using h

lemma dist_mkPt_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma meanOsc_congr_set (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {s t : Set (EuclideanSpace ℝ (Fin 2))} (hst : s =ᵐ[volume] t) :
    meanOsc u s = meanOsc u t := by
  have havg : ⨍ z in s, u z = ⨍ z in t, u z := by
    simp only [setAverage_eq, Measure.real, measure_congr hst]
    rw [setIntegral_congr_set hst]
  simp only [meanOsc, havg, setAverage_eq, Measure.real, measure_congr hst]
  rw [setIntegral_congr_set hst]

/-- Mean oscillation is bounded by twice the average distance to any constant `c`. -/
lemma meanOsc_le_two_mul_average (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (hu : IntegrableOn u s volume)
    (hs0 : volume s ≠ 0) (hs : volume s ≠ ⊤) (c : ℝ) :
    meanOsc u s ≤ 2 * ⨍ x in s, |u x - c| := by
  have hpos : 0 < volume.real s := ENNReal.toReal_pos hs0 hs
  have hint_c : IntegrableOn (fun _ => c) s volume := integrableOn_const hs
  have hint_uc : IntegrableOn (fun x => |u x - c|) s volume :=
    (hu.sub hint_c).abs
  let m : ℝ := ⨍ z in s, u z
  have hcm : |c - m| ≤ ⨍ x in s, |u x - c| := by
    have h1 : c - m = ⨍ z in s, (c - u z) := by
      simp only [m, setAverage_eq, smul_eq_mul]
      rw [integral_sub hint_c hu, setIntegral_const, smul_eq_mul, mul_sub]
      field_simp [hpos.ne']
    rw [h1, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    gcongr
    calc |∫ z in s, (c - u z)|
        ≤ ∫ z in s, |c - u z| := abs_integral_le_integral_abs
      _ = ∫ z in s, |u z - c| := by
          refine integral_congr_ae ?_
          filter_upwards with x
          exact abs_sub_comm c (u x)
  have havg_le : meanOsc u s ≤ (⨍ x in s, |u x - c|) + |c - m| := by
    have hint_lhs : IntegrableOn (fun x => |u x - m|) s volume :=
      (hu.sub (integrableOn_const hs)).abs
    have hint_rhs : IntegrableOn (fun x => |u x - c| + |c - m|) s volume :=
      hint_uc.add (integrableOn_const hs)
    have hint_le' : ∫ x in s, |u x - m| ≤ ∫ x in s, (|u x - c| + |c - m|) := by
      refine integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards with x
      simpa [sub_add_sub_cancel] using abs_add_le (u x - c) (c - m)
    rw [integral_add hint_uc (integrableOn_const hs), setIntegral_const, smul_eq_mul] at hint_le'
    have hmul := mul_le_mul_of_nonneg_left hint_le' (inv_nonneg.mpr hpos.le)
    rw [mul_add] at hmul
    have hcancel : (volume.real s)⁻¹ * (volume.real s * |c - m|) = |c - m| := by
      field_simp [hpos.ne']
    have hlhs : meanOsc u s = (volume.real s)⁻¹ * ∫ x in s, |u x - m| := by
      simp only [meanOsc, m, setAverage_eq, smul_eq_mul]
    have hrhs : ⨍ x in s, |u x - c| = (volume.real s)⁻¹ * ∫ x in s, |u x - c| := by
      simp only [setAverage_eq, smul_eq_mul]
    linarith
  linarith

/-- Truncated logarithmic profile `min(max(0, -log(2|x - 1|)), N)` (with value `N` at `x = 1`). -/
noncomputable def truncLog (N : ℝ) (x : ℝ) : ℝ :=
  if x = 1 then N else min (max 0 (-Real.log (2 * |x - 1|))) N

/-- Counterexample function on `ℝ²`: `truncLog N x` on the upper half-plane, `0` below. -/
noncomputable def u (N : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < p 1 then truncLog N (p 0) else 0

lemma truncLog_nonneg {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : 0 ≤ truncLog N x := by
  unfold truncLog
  split_ifs
  · exact hN
  · exact le_min (le_max_left _ _) hN

lemma truncLog_le {N : ℝ} (x : ℝ) : truncLog N x ≤ N := by
  unfold truncLog
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

lemma u_nonneg {N : ℝ} (hN : 0 ≤ N) (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ u N p := by
  unfold u
  split_ifs
  · exact truncLog_nonneg hN (p 0)
  · exact le_rfl

lemma u_le {N : ℝ} (hN : 0 ≤ N) (p : EuclideanSpace ℝ (Fin 2)) : u N p ≤ N := by
  unfold u
  split_ifs
  · exact truncLog_le (p 0)
  · exact hN

lemma measurable_truncLog (N : ℝ) : Measurable (truncLog N) := by
  unfold truncLog
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  have h1 : Measurable (fun x : ℝ => -Real.log (2 * |x - 1|)) :=
    ((measurable_id.sub measurable_const).abs.const_mul 2).log.neg
  exact (measurable_const.max h1).min measurable_const

lemma measurable_u (N : ℝ) : Measurable (u N) := by
  unfold u
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  · exact (measurable_truncLog N).comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable

lemma integrableOn_u_of_lt_top {N : ℝ} (hN : 0 ≤ N)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : volume s < ⊤) :
    IntegrableOn (u N) s volume := by
  refine Integrable.mono' (integrableOn_const hs.ne : IntegrableOn (fun _ => N) s volume)
    (measurable_u N).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (u_nonneg hN p)]
  exact u_le hN p

lemma meanOsc_u_le_N {N : ℝ} (hN : 0 ≤ N) (s : Set (EuclideanSpace ℝ (Fin 2)))
    (hs0 : volume s ≠ 0) (hs : volume s ≠ ⊤) :
    meanOsc (u N) s ≤ N := by
  have hu := integrableOn_u_of_lt_top hN hs.lt_top
  have hpos : 0 < volume.real s := ENNReal.toReal_pos hs0 hs
  have hm0 : 0 ≤ ⨍ z in s, u N z := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (integral_nonneg (u_nonneg hN))
  have hmN : ⨍ z in s, u N z ≤ N := by
    rw [setAverage_eq, smul_eq_mul]
    have hle : ∫ z in s, u N z ≤ ∫ _ in s, N :=
      integral_mono_ae hu (integrableOn_const hs) (Filter.Eventually.of_forall (u_le hN))
    rw [setIntegral_const, smul_eq_mul] at hle
    calc (volume.real s)⁻¹ * ∫ z in s, u N z
        ≤ (volume.real s)⁻¹ * (volume.real s * N) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = N := by field_simp [hpos.ne']
  rw [meanOsc, setAverage_eq, smul_eq_mul]
  have hle : ∫ x in s, |u N x - ⨍ z in s, u N z| ≤ ∫ _ in s, N := by
    refine integral_mono_ae ((hu.sub (integrableOn_const hs)).abs) (integrableOn_const hs) ?_
    filter_upwards with p
    rw [abs_le]
    constructor <;> linarith [u_nonneg hN p, u_le hN p]
  rw [setIntegral_const, smul_eq_mul] at hle
  calc (volume.real s)⁻¹ * ∫ x in s, |u N x - ⨍ z in s, u N z|
      ≤ (volume.real s)⁻¹ * (volume.real s * N) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = N := by field_simp [hpos.ne']

lemma inBMO_u {N : ℝ} (hN : 0 ≤ N) : InBMO slitPlane (u N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    refine ⟨Metric.ball p 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p zero_lt_one), ?_⟩
    exact integrableOn_u_of_lt_top hN (by rw [volume_ball_two p zero_le_one]; exact ENNReal.ofReal_lt_top)
  · intro x₀ _ r hr
    refine integrableOn_u_of_lt_top hN ?_
    rw [volume_slitPlane_inter, volume_ball_two x₀ hr.le]
    exact ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := N))
    refine iSup_le fun x₀ => iSup_le fun _ => iSup_le fun r => iSup_le fun hr => ?_
    apply ENNReal.ofReal_le_ofReal
    have hvol : volume (slitPlane ∩ Metric.ball x₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [volume_slitPlane_inter, volume_ball_two x₀ hr.le]
    refine meanOsc_u_le_N hN _ ?_ ?_
    · rw [hvol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · rw [hvol]; exact ENNReal.ofReal_ne_top

/-- When `|x - 1| ≤ (1/2) exp(-N)`, we have `truncLog N x = N`. -/
lemma truncLog_eq_N {N x : ℝ} (hN : 0 ≤ N) (hx : |x - 1| ≤ (1 / 2) * Real.exp (-N)) :
    truncLog N x = N := by
  unfold truncLog
  split_ifs with h1
  · rfl
  · have hpos : 0 < 2 * |x - 1| := by
      have : x - 1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
    have hle : 2 * |x - 1| ≤ Real.exp (-N) := by linarith
    have hlog : Real.log (2 * |x - 1|) ≤ -N := by
      calc Real.log (2 * |x - 1|) ≤ Real.log (Real.exp (-N)) := Real.log_le_log hpos hle
        _ = -N := Real.log_exp (-N)
    have hge : N ≤ -Real.log (2 * |x - 1|) := by linarith
    rw [max_eq_right (le_trans hN hge), min_eq_right hge]

/-- Lower bound `|u_N|_{BMO(Ω)} ≥ N / 16` via a ball crossing the slit at `x = 1`. -/
lemma lower_bound_bmoSeminorm {N : ℝ} (hN : 0 ≤ N) :
    ENNReal.ofReal (N / 16) ≤ bmoSeminorm slitPlane (u N) := by
  let δ : ℝ := (1 / 2) * Real.exp (-N)
  have hδ : 0 < δ := by positivity
  let a : EuclideanSpace ℝ (Fin 2) := mkPt 1 (δ / 8)
  let r : ℝ := δ / 2
  have ha : a ∈ slitPlane := by
    simp only [slitPlane, slitRay, Set.mem_compl_iff, Set.mem_ofPred_eq, a, mkPt_one]
    intro h; linarith [h.2]
  have hr : 0 < r := by positivity
  refine le_trans ?_ (le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le r (le_iSup_of_le hr le_rfl))))
  apply ENNReal.ofReal_le_ofReal
  rw [meanOsc_congr_set (u N) (ae_eq_slitPlane_inter (Metric.ball a r))]
  let B := Metric.ball a r
  let B₁ := Metric.ball (mkPt 1 (δ / 4)) (δ / 8)
  let B₂ := Metric.ball (mkPt 1 (-δ / 4)) (δ / 8)
  let m := ⨍ z in B, u N z
  have hB₁_sub : B₁ ⊆ B := by
    intro p hp
    simp only [B, B₁, Metric.mem_ball] at hp ⊢
    have hd : dist (mkPt 1 (δ / 4)) a = δ / 8 := by
      have hsq : dist (mkPt 1 (δ / 4)) a ^ 2 = (δ / 8) ^ 2 := by
        rw [dist_mkPt_sq]; simp [a]; ring
      nlinarith [dist_nonneg (x := mkPt 1 (δ / 4)) (y := a)]
    calc dist p a ≤ dist p (mkPt 1 (δ / 4)) + dist (mkPt 1 (δ / 4)) a := dist_triangle _ _ _
      _ < δ / 8 + δ / 8 := by linarith
      _ ≤ r := by simp [r]; linarith
  have hB₂_sub : B₂ ⊆ B := by
    intro p hp
    simp only [B, B₂, Metric.mem_ball] at hp ⊢
    have hd : dist (mkPt 1 (-δ / 4)) a = 3 * δ / 8 := by
      have hsq : dist (mkPt 1 (-δ / 4)) a ^ 2 = (3 * δ / 8) ^ 2 := by
        rw [dist_mkPt_sq]; simp [a]; ring
      nlinarith [dist_nonneg (x := mkPt 1 (-δ / 4)) (y := a)]
    calc dist p a ≤ dist p (mkPt 1 (-δ / 4)) + dist (mkPt 1 (-δ / 4)) a := dist_triangle _ _ _
      _ < δ / 8 + 3 * δ / 8 := by linarith
      _ = r := by simp [r]; ring
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := coord_dist_le p (mkPt 1 (δ / 4)) 1
    have h2 := coord_dist_le p (mkPt 1 (-δ / 4)) 1
    simp only [B₁, B₂, Metric.mem_ball, mkPt_one] at hp1 hp2 h1 h2
    have h1' : p 1 > δ / 8 := by linarith [(abs_lt.mp (lt_of_le_of_lt h1 hp1)).1]
    have h2' : p 1 < -δ / 8 := by linarith [(abs_lt.mp (lt_of_le_of_lt h2 hp2)).2]
    linarith
  have huB₁ : ∀ p ∈ B₁, u N p = N := by
    intro p hp
    have hy := coord_dist_le p (mkPt 1 (δ / 4)) 1
    have hx := coord_dist_le p (mkPt 1 (δ / 4)) 0
    simp only [B₁, Metric.mem_ball, mkPt_zero, mkPt_one] at hp hx hy
    have hp1 : 0 < p 1 := by linarith [(abs_lt.mp (lt_of_le_of_lt hy hp)).1]
    have hp0 : |p 0 - 1| ≤ δ := by linarith
    simp only [u, if_pos hp1]
    exact truncLog_eq_N hN hp0
  have huB₂ : ∀ p ∈ B₂, u N p = 0 := by
    intro p hp
    have hy := coord_dist_le p (mkPt 1 (-δ / 4)) 1
    simp only [B₂, Metric.mem_ball, mkPt_one] at hp hy
    have hp1 : ¬ (0 < p 1) := by linarith [(abs_lt.mp (lt_of_le_of_lt hy hp)).2]
    simp only [u, if_neg hp1]
  have hvolB : volume.real B = Real.pi * r ^ 2 := volume_real_ball_two a hr.le
  have hvolB₁ : volume.real B₁ = Real.pi * (δ / 8) ^ 2 := volume_real_ball_two _ (by positivity)
  have hvolB₂ : volume.real B₂ = Real.pi * (δ / 8) ^ 2 := volume_real_ball_two _ (by positivity)
  have hintB : IntegrableOn (fun x => |u N x - m|) B volume := by
    have hBfin : volume B < ⊤ := by rw [volume_ball_two a hr.le]; exact ENNReal.ofReal_lt_top
    exact ((integrableOn_u_of_lt_top hN hBfin).sub (integrableOn_const hBfin.ne)).abs
  have hI_ge : (∫ x in B₁, |u N x - m|) + (∫ x in B₂, |u N x - m|) ≤ ∫ x in B, |u N x - m| := by
    rw [← setIntegral_union hdisj Metric.isOpen_ball.measurableSet
      (hintB.mono_set hB₁_sub) (hintB.mono_set hB₂_sub)]
    exact setIntegral_mono_set hintB (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (Filter.Eventually.of_forall (Set.union_subset hB₁_sub hB₂_sub))
  have hI₁ : ∫ x in B₁, |u N x - m| = volume.real B₁ * |N - m| := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun p hp => by rw [huB₁ p hp]),
      setIntegral_const, smul_eq_mul]
  have hI₂ : ∫ x in B₂, |u N x - m| = volume.real B₂ * |0 - m| := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun p hp => by rw [huB₂ p hp]),
      setIntegral_const, smul_eq_mul]
  have htri : N ≤ |N - m| + |0 - m| := by
    have h := abs_add_le (N - m) (m - 0)
    rw [show (N - m) + (m - 0) = N by ring, abs_of_nonneg hN, abs_sub_comm m 0] at h
    exact h
  have hvolB_pos : 0 < volume.real B := by rw [hvolB]; positivity
  rw [meanOsc, setAverage_eq, smul_eq_mul]
  rw [hI₁, hI₂, hvolB₁, hvolB₂] at hI_ge
  have hsum : Real.pi * (δ / 8) ^ 2 * N ≤ ∫ x in B, |u N x - m| := by
    have hpi : 0 ≤ Real.pi * (δ / 8) ^ 2 := by positivity
    nlinarith
  have hdiv : (volume.real B)⁻¹ * (Real.pi * (δ / 8) ^ 2 * N) ≤
      (volume.real B)⁻¹ * ∫ x in B, |u N x - m| :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hvolB_pos.le)
  have hcalc : (volume.real B)⁻¹ * (Real.pi * (δ / 8) ^ 2 * N) = N / 16 := by
    rw [hvolB]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    simp only [r]
    field_simp
    ring
  linarith

/-- The 1-Lipschitz truncation map `t ↦ min (max 0 t) N`. -/
lemma lipschitz_trunc (N t s : ℝ) :
    |min (max 0 t) N - min (max 0 s) N| ≤ |t - s| := by
  have h1 : |min (max 0 t) N - min (max 0 s) N| ≤ |max 0 t - max 0 s| :=
    abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  have h2 : |max 0 t - max 0 s| ≤ |t - s| :=
    abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
  exact h1.trans h2

/-- Bounded capped logarithm `max 0 (min(M, log(a / t)))` on `t > 0` (value `M` on `t ≤ a e^{-M}`). -/
noncomputable def capLog (a M t : ℝ) : ℝ :=
  max 0 (if t ≤ a * Real.exp (-M) then M else Real.log (a / t))

lemma capLog_nonneg (a M t : ℝ) : 0 ≤ capLog a M t :=
  le_max_left _ _

lemma capLog_le {a M t : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    capLog a M t ≤ M := by
  unfold capLog
  refine max_le hM ?_
  split_ifs with h
  · exact le_rfl
  · have hlt : a * Real.exp (-M) < t := not_le.mp h
    have hpos : 0 < t := lt_trans (by positivity) hlt
    have hdiv : a / t ≤ Real.exp M := by
      rw [div_le_iff₀ hpos]
      have h1 := mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos M).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
      linarith
    calc Real.log (a / t) ≤ Real.log (Real.exp M) := Real.log_le_log (by positivity) hdiv
      _ = M := Real.log_exp M

lemma measurable_capLog (a M : ℝ) : Measurable (capLog a M) := by
  unfold capLog
  refine measurable_const.max ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact (measurable_const.div measurable_id).log

/-- Exact elementary integral of `capLog a M` over `(0, a)`: equals `a - a exp(-M) ≤ a`. -/
lemma integral_capLog_Ioo {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∫ t in Set.Ioo 0 a, capLog a M t ≤ a := by
  let ε : ℝ := a * Real.exp (-M)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ a := by
    have : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le]
  have hint1 : IntervalIntegrable (capLog a M) volume 0 ε := by
    refine (intervalIntegrable_const (c := M)).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hε_pos.le] at ht
    unfold capLog
    rw [if_pos ht.2, max_eq_right hM]
  have hint2 : IntervalIntegrable (capLog a M) volume ε a := by
    have hcont : ContinuousOn (fun t : ℝ => Real.log a - Real.log t) (Set.uIcc ε a) := by
      refine continuousOn_const.sub (Real.continuousOn_log.mono ?_)
      intro t ht
      rw [Set.uIcc_of_le hε_le] at ht
      exact ne_of_gt (lt_of_lt_of_le hε_pos ht.1)
    refine hcont.intervalIntegrable.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hε_le] at ht
    unfold capLog
    have ht_pos : 0 < t := lt_trans hε_pos ht.1
    rw [if_neg (not_le.mpr ht.1),
      max_eq_right (Real.log_nonneg ((one_le_div ht_pos).mpr ht.2)),
      Real.log_div ha.ne' ht_pos.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..ε, capLog a M t = ε * M := by
    have hcongr : ∫ t in (0 : ℝ)..ε, capLog a M t = ∫ _ in (0 : ℝ)..ε, M := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hε_pos.le] at ht
      unfold capLog
      rw [if_pos ht.2, max_eq_right hM]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hI2 : ∫ t in ε..a, capLog a M t = a - ε - ε * M := by
    have hcongr : ∫ t in ε..a, capLog a M t = ∫ t in ε..a, (Real.log a - Real.log t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hε_le] at ht
      unfold capLog
      have ht_pos : 0 < t := lt_trans hε_pos ht.1
      rw [if_neg (not_le.mpr ht.1),
        max_eq_right (Real.log_nonneg ((one_le_div ht_pos).mpr ht.2)),
        Real.log_div ha.ne' ht_pos.ne']
    rw [hcongr]
    have hlog_int : IntervalIntegrable Real.log volume ε a := by
      refine intervalIntegral.intervalIntegrable_log ?_
      rw [Set.uIcc_of_le hε_le]
      rintro ⟨h0, _⟩
      linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const hlog_int,
      intervalIntegral.integral_const, smul_eq_mul, integral_log]
    have hlogε : Real.log ε = Real.log a - M := by
      simp only [ε]
      rw [Real.log_mul ha.ne' (Real.exp_pos (-M)).ne', Real.log_exp]
      ring
    rw [hlogε]
    ring
  linarith

/-- Integral of the shifted symmetric capped logarithm over `(1 - a, 1 + a)` is at most `2a`. -/
lemma integral_capLog_shifted {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∫ x in Set.Ioo (1 - a) (1 + a), capLog a M |x - 1| ≤ 2 * a := by
  have hint : IntegrableOn (fun x => capLog a M |x - 1|) (Set.Ioo (1 - a) (1 + a)) volume := by
    refine Integrable.mono' (integrableOn_const (by simp : volume (Set.Ioo (1 - a) (1 + a)) ≠ ⊤) :
        IntegrableOn (fun _ => M) _ volume)
      ((measurable_capLog a M).comp (measurable_id.sub measurable_const).abs).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (capLog_nonneg a M _)]
    exact capLog_le ha hM
  have hsplit : (Set.Ioo (1 - a) (1 + a) : Set ℝ) =ᵐ[volume]
      ((Set.Ioo (1 - a) 1 ∪ Set.Ioo 1 (1 + a)) : Set ℝ) := by
    have hdiff : Set.Ioo (1 - a) (1 + a) \ {1} = Set.Ioo (1 - a) 1 ∪ Set.Ioo 1 (1 + a) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact ⟨h1, h⟩
        · right; exact ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
        · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
    rw [← hdiff]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 1))).symm
  rw [setIntegral_congr_set hsplit]
  have hdisj : Disjoint (Set.Ioo (1 - a) 1) (Set.Ioo 1 (1 + a)) := by
    rw [Set.disjoint_left]
    intro x h1 h2; linarith [h1.2, h2.1]
  have hsub1 : Set.Ioo (1 - a) 1 ⊆ Set.Ioo (1 - a) (1 + a) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub2 : Set.Ioo 1 (1 + a) ⊆ Set.Ioo (1 - a) (1 + a) := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  rw [setIntegral_union hdisj measurableSet_Ioo (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hR : ∫ x in Set.Ioo 1 (1 + a), capLog a M |x - 1| = ∫ t in Set.Ioo 0 a, capLog a M t := by
    have hcongr : ∫ x in Set.Ioo 1 (1 + a), capLog a M |x - 1| =
        ∫ x in Set.Ioo 1 (1 + a), capLog a M (x - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [abs_of_pos (sub_pos.mpr hx.1)]
    rw [hcongr]
    have hmp := MeasureTheory.measurePreserving_sub_right volume (1 : ℝ)
    have hpre : (fun x : ℝ => x - 1) ⁻¹' Set.Ioo 0 a = Set.Ioo 1 (1 + a) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (measurableEmbedding_subRight 1) (capLog a M) (Set.Ioo 0 a)
  have hL : ∫ x in Set.Ioo (1 - a) 1, capLog a M |x - 1| = ∫ t in Set.Ioo 0 a, capLog a M t := by
    have hcongr : ∫ x in Set.Ioo (1 - a) 1, capLog a M |x - 1| =
        ∫ x in Set.Ioo (1 - a) 1, capLog a M (1 + -x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2), sub_eq_add_neg]
    rw [hcongr]
    have hmp : MeasurePreserving (fun x : ℝ => 1 + -x) volume volume :=
      (MeasureTheory.measurePreserving_add_left volume (1 : ℝ)).comp
        (Measure.measurePreserving_neg volume)
    have hemb : MeasurableEmbedding (fun x : ℝ => 1 + -x) :=
      (measurableEmbedding_addLeft (1 : ℝ)).comp measurableEmbedding_neg
    have hpre : (fun x : ℝ => 1 + -x) ⁻¹' Set.Ioo 0 a = Set.Ioo (1 - a) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb (capLog a M) (Set.Ioo 0 a)
  rw [hL, hR]
  linarith [integral_capLog_Ioo ha hM]

/-- Square-enlargement bound: integrating a bounded nonnegative 1D function `g(p 0)` over a ball
contained in `I × J` is at most `(volume.real J) * ∫ x in I, g x`. -/
lemma integral_ball_le_rect {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {a b : ℝ} (hM : ∃ M : ℝ, ∀ x ∈ Set.Ioo a b, g x ≤ M)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_int : IntegrableOn f (Metric.ball x₀ r) volume)
    (hf_le : ∀ p ∈ Metric.ball x₀ r, f p ≤ if p 0 ∈ Set.Ioo a b then g (p 0) else 0) :
    ∫ p in Metric.ball x₀ r, f p ≤ (2 * r) * ∫ x in Set.Ioo a b, g x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_apply : ∀ p, e p = (p 0, p 1) := fun _ => rfl
  let I := Set.Ioo a b
  let J := Set.Ioo (x₀ 1 - r) (x₀ 1 + r)
  let R : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' (I ×ˢ J)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => if p 0 ∈ I then g (p 0) else 0
  have hG_meas : Measurable G :=
    Measurable.ite (measurableSet_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)
      (hg_meas.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable) measurable_const
  rcases hM with ⟨M, hM⟩
  have hG_le_M : ∀ p, 0 ≤ G p ∧ G p ≤ max M 0 := by
    intro p
    simp only [G]
    split_ifs with hp
    · exact ⟨hg_nn _, (hM _ hp).trans (le_max_left _ _)⟩
    · exact ⟨le_rfl, le_max_right _ _⟩
  have hR_vol : volume R < ⊤ := by
    rw [he_mp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hB_vol : volume (Metric.ball x₀ r) < ⊤ := by
    rw [volume_ball_two x₀ hr.le]; exact ENNReal.ofReal_lt_top
  have hG_int_B : IntegrableOn G (Metric.ball x₀ r) volume := by
    refine Integrable.mono' (integrableOn_const hB_vol.ne : IntegrableOn (fun _ => max M 0) _ volume)
      hG_meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_le_M p).1]
    exact (hG_le_M p).2
  have hG_int_R : IntegrableOn G R volume := by
    refine Integrable.mono' (integrableOn_const hR_vol.ne : IntegrableOn (fun _ => max M 0) _ volume)
      hG_meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_le_M p).1]
    exact (hG_le_M p).2
  have hR_meas : MeasurableSet R := e.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hstep1 : ∫ p in Metric.ball x₀ r, f p ≤ ∫ p in Metric.ball x₀ r, G p := by
    refine setIntegral_mono_on hf_int hG_int_B Metric.isOpen_ball.measurableSet ?_
    intro p hp; exact hf_le p hp
  have hstep2 : ∫ p in Metric.ball x₀ r, G p = ∫ p in Metric.ball x₀ r ∩ R, G p := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator (Metric.isOpen_ball.measurableSet.inter hR_meas)]
    congr 1
    ext p
    by_cases hpB : p ∈ Metric.ball x₀ r
    · by_cases hpR : p ∈ R
      · have hpBR : p ∈ Metric.ball x₀ r ∩ R := ⟨hpB, hpR⟩
        simp [Set.indicator_of_mem hpB, Set.indicator_of_mem hpBR]
      · have hyJ : p 1 ∈ J := by
          have hy := coord_dist_le p x₀ 1
          rw [Metric.mem_ball] at hpB
          have hlt := abs_lt.mp (lt_of_le_of_lt hy hpB)
          exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
        have hxI : p 0 ∉ I := fun hx => hpR ⟨hx, hyJ⟩
        have hpBR : p ∉ Metric.ball x₀ r ∩ R := fun h => hpR h.2
        simp [Set.indicator_of_mem hpB, Set.indicator_of_notMem hpBR, G, hxI]
    · have hpBR : p ∉ Metric.ball x₀ r ∩ R := fun h => hpB h.1
      simp [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpBR]
  have hstep3 : ∫ p in Metric.ball x₀ r ∩ R, G p ≤ ∫ p in R, G p :=
    setIntegral_mono_set hG_int_R (Filter.Eventually.of_forall (fun p => (hG_le_M p).1))
      (Filter.Eventually.of_forall Set.inter_subset_right)
  have hstep4 : ∫ p in R, G p = (2 * r) * ∫ x in I, g x := by
    have hcongr : ∫ p in R, G p = ∫ p in R, g (e p).1 := by
      refine setIntegral_congr_fun hR_meas ?_
      intro p hp
      have hx : p 0 ∈ I := hp.1
      simp [G, hx, he_apply]
    rw [hcongr]
    have hpush := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun q : ℝ × ℝ => g q.1) (I ×ˢ J)
    change ∫ p in R, g (e p).1 = ∫ q in I ×ˢ J, g q.1 at hpush
    rw [hpush, Measure.volume_eq_prod]
    have hmul1 : (∫ q in I ×ˢ J, g q.1 ∂(volume.prod volume)) =
        ∫ q in I ×ˢ J, g q.1 * (1 : ℝ) ∂(volume.prod volume) := by
      simp only [mul_one]
    rw [hmul1, setIntegral_prod_mul (f := g) (g := fun _ : ℝ => (1 : ℝ))]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    have hJ : volume.real J = 2 * r := by
      simp only [J, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hJ, mul_comm]
  linarith

/-- Uniform interior BMO bound: `|u_N|^*_{BMO(Ω)} ≤ 8` for all `N ≥ 0`. -/
lemma upper_bound_bmoStarSeminorm {N : ℝ} (hN : 0 ≤ N) :
    bmoStarSeminorm slitPlane (u N) ≤ ENNReal.ofReal 8 := by
  refine iSup_le fun x₀ => iSup_le fun r => iSup_le fun hr => iSup_le fun hsub => ?_
  apply ENNReal.ofReal_le_ofReal
  let B := Metric.ball x₀ r
  have hB0 : volume B ≠ 0 := by
    rw [volume_ball_two x₀ hr.le]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hBtop : volume B ≠ ⊤ := by
    rw [volume_ball_two x₀ hr.le]; exact ENNReal.ofReal_ne_top
  have huB : IntegrableOn (u N) B volume := integrableOn_u_of_lt_top hN hBtop.lt_top
  have hvolB : volume.real B = Real.pi * r ^ 2 := volume_real_ball_two x₀ hr.le
  have hvolB_pos : 0 < volume.real B := by rw [hvolB]; positivity
  -- Split into three cases based on how `B` sits relative to `{y = 0}`:
  by_cases hbelow : x₀ 1 + r ≤ 0
  · -- Case 1: `B ⊆ {y < 0}`, so `u N ≡ 0` on `B`.
    have hle := meanOsc_le_two_mul_average (u N) B huB hB0 hBtop 0
    have hzero : ∫ p in B, |u N p - 0| = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
      have hy := coord_dist_le p x₀ 1
      rw [Metric.mem_ball] at hp
      have hp1 : ¬ (0 < p 1) := by linarith [(abs_lt.mp (lt_of_le_of_lt hy hp)).2]
      simp [u, if_neg hp1]
    rw [setAverage_eq, hzero, smul_zero, mul_zero] at hle
    linarith
  · push Not at hbelow
    by_cases habove : 0 ≤ x₀ 1 - r
    · -- Case 2: `B ⊆ {y > 0}`, so `u N p = truncLog N (p 0)` on `B`.
      have hu_eq : ∀ p ∈ B, u N p = truncLog N (p 0) := by
        intro p hp
        have hy := coord_dist_le p x₀ 1
        rw [Metric.mem_ball] at hp
        have hp1 : 0 < p 1 := by linarith [(abs_lt.mp (lt_of_le_of_lt hy hp)).1]
        simp [u, if_pos hp1]
      by_cases hfar : 2 * r ≤ |x₀ 0 - 1|
      · -- Subcase 2a: ball stays away from `x = 1`; pointwise oscillation ≤ 1.
        let c₀ : ℝ := -Real.log (2 * |x₀ 0 - 1|)
        let c : ℝ := min (max 0 c₀) N
        have hle := meanOsc_le_two_mul_average (u N) B huB hB0 hBtop c
        have hpt : ∀ p ∈ B, |u N p - c| ≤ 1 := by
          intro p hp
          rw [hu_eq p hp]
          have hx := coord_dist_le p x₀ 0
          rw [Metric.mem_ball] at hp
          have hpx : |p 0 - x₀ 0| < r := lt_of_le_of_lt hx hp
          have hlo : (1 / 2) * |x₀ 0 - 1| ≤ |p 0 - 1| := by
            have htri := abs_sub_abs_le_abs_sub (x₀ 0 - 1) (p 0 - 1)
            rw [show (x₀ 0 - 1) - (p 0 - 1) = -(p 0 - x₀ 0) by ring, abs_neg] at htri
            linarith
          have hhi : |p 0 - 1| ≤ 2 * |x₀ 0 - 1| := by
            have htri := abs_add_le (p 0 - x₀ 0) (x₀ 0 - 1)
            rw [show (p 0 - x₀ 0) + (x₀ 0 - 1) = p 0 - 1 by ring] at htri
            linarith
          have h0pos : 0 < |x₀ 0 - 1| := by linarith
          have hp0pos : 0 < |p 0 - 1| := by linarith
          have hpne : p 0 ≠ 1 := fun h => by simp [h] at hp0pos
          have htl : truncLog N (p 0) = min (max 0 (-Real.log (2 * |p 0 - 1|))) N := by
            unfold truncLog; rw [if_neg hpne]
          rw [htl]
          calc |min (max 0 (-Real.log (2 * |p 0 - 1|))) N - c|
              ≤ |-Real.log (2 * |p 0 - 1|) - c₀| := lipschitz_trunc N _ _
            _ = |Real.log (|p 0 - 1| / |x₀ 0 - 1|)| := by
                simp only [c₀]
                rw [Real.log_div hp0pos.ne' h0pos.ne', Real.log_mul two_ne_zero hp0pos.ne',
                  Real.log_mul two_ne_zero h0pos.ne']
                have : - (Real.log 2 + Real.log |p 0 - 1|) - -(Real.log 2 + Real.log |x₀ 0 - 1|) =
                    -(Real.log |p 0 - 1| - Real.log |x₀ 0 - 1|) := by ring
                rw [this, abs_neg]
            _ ≤ Real.log 2 := by
                rw [abs_le]
                constructor
                · have hdiv : (2 : ℝ)⁻¹ ≤ |p 0 - 1| / |x₀ 0 - 1| := by
                    rw [le_div_iff₀ h0pos]; linarith
                  calc -Real.log 2 = Real.log (2⁻¹) := by rw [Real.log_inv]
                    _ ≤ Real.log (|p 0 - 1| / |x₀ 0 - 1|) := Real.log_le_log (by positivity) hdiv
                · have hdiv : |p 0 - 1| / |x₀ 0 - 1| ≤ 2 := by
                    rw [div_le_iff₀ h0pos]; linarith
                  exact Real.log_le_log (by positivity) hdiv
            _ ≤ 1 := by
                have := Real.log_two_lt_d9
                linarith
        have hint : ∫ p in B, |u N p - c| ≤ volume.real B := by
          calc ∫ p in B, |u N p - c|
              ≤ ∫ _ in B, (1 : ℝ) :=
                setIntegral_mono_on ((huB.sub (integrableOn_const hBtop)).abs)
                  (integrableOn_const hBtop) Metric.isOpen_ball.measurableSet hpt
            _ = volume.real B := by rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [setAverage_eq, smul_eq_mul] at hle
        have havg : (volume.real B)⁻¹ * ∫ p in B, |u N p - c| ≤ 1 := by
          calc (volume.real B)⁻¹ * ∫ p in B, |u N p - c|
              ≤ (volume.real B)⁻¹ * volume.real B :=
                mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hvolB_pos.le)
            _ = 1 := inv_mul_cancel₀ hvolB_pos.ne'
        linarith
      · -- Subcase 2b: `|x₀ 0 - 1| < 2 * r`; compare with `capLog (3 * r) N |x - 1|`.
        push Not at hfar
        let a : ℝ := 3 * r
        have ha : 0 < a := by positivity
        let c₀ : ℝ := -Real.log (2 * a)
        let c : ℝ := min (max 0 c₀) N
        have hc0 : 0 ≤ c := le_min (le_max_left _ _) hN
        have hcN : c ≤ N := min_le_right _ _
        have hle := meanOsc_le_two_mul_average (u N) B huB hB0 hBtop c
        have hpt : ∀ p ∈ B, |u N p - c| ≤
            if p 0 ∈ Set.Ioo (1 - a) (1 + a) then capLog a N |p 0 - 1| else 0 := by
          intro p hp
          have hx := coord_dist_le p x₀ 0
          rw [Metric.mem_ball] at hp
          have hdist : |p 0 - 1| < a := by
            have htri := abs_add_le (p 0 - x₀ 0) (x₀ 0 - 1)
            rw [show (p 0 - x₀ 0) + (x₀ 0 - 1) = p 0 - 1 by ring] at htri
            linarith [lt_of_le_of_lt hx hp]
          have hmem : p 0 ∈ Set.Ioo (1 - a) (1 + a) := by
            have hlt := abs_lt.mp hdist
            exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
          rw [if_pos hmem, hu_eq p hp]
          unfold capLog
          refine le_trans ?_ (le_max_right 0 _)
          split_ifs with hsmall
          · rw [abs_le]
            constructor <;> linarith [truncLog_nonneg hN (p 0), truncLog_le (N := N) (p 0)]
          · have hpos : 0 < |p 0 - 1| := lt_trans (by positivity) (not_le.mp hsmall)
            have hpne : p 0 ≠ 1 := fun h => by simp [h] at hpos
            have htl : truncLog N (p 0) = min (max 0 (-Real.log (2 * |p 0 - 1|))) N := by
              unfold truncLog; rw [if_neg hpne]
            rw [htl]
            calc |min (max 0 (-Real.log (2 * |p 0 - 1|))) N - c|
                ≤ |-Real.log (2 * |p 0 - 1|) - c₀| := lipschitz_trunc N _ _
              _ = |Real.log (a / |p 0 - 1|)| := by
                  simp only [c₀]
                  rw [Real.log_div ha.ne' hpos.ne', Real.log_mul two_ne_zero hpos.ne',
                    Real.log_mul two_ne_zero ha.ne']
                  have : -(Real.log 2 + Real.log |p 0 - 1|) - -(Real.log 2 + Real.log a) =
                      Real.log a - Real.log |p 0 - 1| := by ring
                  rw [this]
              _ = Real.log (a / |p 0 - 1|) :=
                  abs_of_nonneg (Real.log_nonneg ((one_le_div hpos).mpr hdist.le))
        have hint : ∫ p in B, |u N p - c| ≤ (2 * r) * (2 * a) := by
          have hrect := integral_ball_le_rect hr
            (g := fun x => capLog a N |x - 1|)
            ((measurable_capLog a N).comp (measurable_id.sub measurable_const).abs)
            (fun _ => capLog_nonneg a N _)
            ⟨N, fun _ _ => capLog_le ha hN⟩
            (f := fun p => |u N p - c|)
            ((huB.sub (integrableOn_const hBtop)).abs) hpt
          have h1d := integral_capLog_shifted ha hN
          nlinarith
        rw [setAverage_eq, smul_eq_mul, hvolB] at hle
        have h1 : 2 * ((Real.pi * r ^ 2)⁻¹ * ∫ p in B, |u N p - c|) ≤ 24 / Real.pi := by
          have hpos_pi : 0 < Real.pi * r ^ 2 := by positivity
          have hstep : 2 * ((Real.pi * r ^ 2)⁻¹ * ∫ p in B, |u N p - c|) ≤
              2 * ((Real.pi * r ^ 2)⁻¹ * ((2 * r) * (2 * a))) := by
            gcongr
          have heq : 2 * ((Real.pi * r ^ 2)⁻¹ * ((2 * r) * (2 * a))) = 24 / Real.pi := by
            simp only [a]
            have hr_ne : r ≠ 0 := hr.ne'
            have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
            field_simp
            ring
          linarith
        have hpi3 : 24 / Real.pi ≤ 8 := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith [Real.pi_gt_three]
        linarith
    · -- Case 3: `B` crosses `{y = 0}` (`x₀ 1 - r < 0 < x₀ 1 + r`).
      push Not at habove
      have hx0_neg : x₀ 0 < 0 := by
        by_contra hge
        push Not at hge
        have hmemB : mkPt (x₀ 0) 0 ∈ B := by
          rw [Metric.mem_ball]
          have hsq : dist (mkPt (x₀ 0) 0) x₀ ^ 2 = (x₀ 1) ^ 2 := by
            rw [dist_mkPt_sq]; simp
          have habs : |x₀ 1| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hsq_lt : dist (mkPt (x₀ 0) 0) x₀ ^ 2 < r ^ 2 := by
            rw [hsq, ← sq_abs]
            nlinarith [abs_nonneg (x₀ 1)]
          nlinarith [dist_nonneg (x := mkPt (x₀ 0) 0) (y := x₀)]
        have hmemΩ : mkPt (x₀ 0) 0 ∈ slitPlane := hsub hmemB
        exact hmemΩ ⟨hge, rfl⟩
      by_cases hleft : x₀ 0 + r ≤ 1 / 2
      · -- Subcase 3a: `B` does not meet `{x > 1/2}`, so `u N ≡ 0` on `B`.
        have hle := meanOsc_le_two_mul_average (u N) B huB hB0 hBtop 0
        have hzero : ∫ p in B, |u N p - 0| = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
          have hx := coord_dist_le p x₀ 0
          rw [Metric.mem_ball] at hp
          have hp0 : p 0 < 1 / 2 := by linarith [(abs_lt.mp (lt_of_le_of_lt hx hp)).2]
          have hpne : p 0 ≠ 1 := by linarith
          have h2ge : 1 ≤ 2 * |p 0 - 1| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hlog_nn : 0 ≤ Real.log (2 * |p 0 - 1|) := Real.log_nonneg h2ge
          have htl : truncLog N (p 0) = 0 := by
            unfold truncLog
            rw [if_neg hpne, max_eq_left (by linarith), min_eq_left hN]
          simp [u, htl]
        rw [setAverage_eq, hzero, smul_zero, mul_zero] at hle
        linarith
      · -- Subcase 3b: `1/2 < x₀ 0 + r`; since `x₀ 0 < 0`, we have `r > 1/2`.
        push Not at hleft
        have hr_gt : 1 / 2 < r := by linarith
        have hle := meanOsc_le_two_mul_average (u N) B huB hB0 hBtop 0
        let a : ℝ := 1 / 2
        have ha : 0 < a := by positivity
        have hpt : ∀ p ∈ B, |u N p - 0| ≤
            if p 0 ∈ Set.Ioo (1 - a) (1 + a) then capLog a N |p 0 - 1| else 0 := by
          intro p _
          rw [sub_zero, abs_of_nonneg (u_nonneg hN p)]
          by_cases hmem : p 0 ∈ Set.Ioo (1 - a) (1 + a)
          · rw [if_pos hmem]
            have hle_tl : u N p ≤ truncLog N (p 0) := by
              unfold u; split_ifs; exact le_rfl; exact truncLog_nonneg hN (p 0)
            refine hle_tl.trans (le_trans ?_ (le_max_right 0 _))
            split_ifs with hsmall
            · exact truncLog_le (p 0)
            · have hpos : 0 < |p 0 - 1| := lt_trans (by positivity) (not_le.mp hsmall)
              have hpne : p 0 ≠ 1 := fun h => by simp [h] at hpos
              have htl : truncLog N (p 0) = min (max 0 (-Real.log (2 * |p 0 - 1|))) N := by
                unfold truncLog; rw [if_neg hpne]
              rw [htl]
              have hdiv_eq : a / |p 0 - 1| = (2 * |p 0 - 1|)⁻¹ := by
                simp only [a]; field_simp
              have hlog_eq : -Real.log (2 * |p 0 - 1|) = Real.log (a / |p 0 - 1|) := by
                rw [hdiv_eq, Real.log_inv]
              have hlog_nn : 0 ≤ Real.log (a / |p 0 - 1|) := by
                refine Real.log_nonneg ((one_le_div hpos).mpr ?_)
                rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
              rw [hlog_eq, max_eq_right hlog_nn]
              exact min_le_left _ _
          · rw [if_neg hmem]
            have hge : a ≤ |p 0 - 1| := by
              by_contra hlt
              push Not at hlt
              have h1 := abs_lt.mp hlt
              exact hmem ⟨by linarith [h1.1], by linarith [h1.2]⟩
            have hpne : p 0 ≠ 1 := fun h => by simp [h, a] at hge; norm_num at hge
            have h2ge : 1 ≤ 2 * |p 0 - 1| := by simp only [a] at hge; linarith
            have hlog_nn : 0 ≤ Real.log (2 * |p 0 - 1|) := Real.log_nonneg h2ge
            have htl : truncLog N (p 0) = 0 := by
              unfold truncLog
              rw [if_neg hpne, max_eq_left (by linarith), min_eq_left hN]
            unfold u; split_ifs <;> simp [htl]
        have hint : ∫ p in B, |u N p - 0| ≤ (2 * r) * (2 * a) := by
          have hrect := integral_ball_le_rect hr
            (g := fun x => capLog a N |x - 1|)
            ((measurable_capLog a N).comp (measurable_id.sub measurable_const).abs)
            (fun _ => capLog_nonneg a N _)
            ⟨N, fun _ _ => capLog_le ha hN⟩
            (f := fun p => |u N p - 0|)
            ((huB.sub (integrableOn_const hBtop)).abs) hpt
          have h1d := integral_capLog_shifted ha hN
          nlinarith
        rw [setAverage_eq, smul_eq_mul, hvolB] at hle
        have h1 : 2 * ((Real.pi * r ^ 2)⁻¹ * ∫ p in B, |u N p - 0|) ≤ 4 / (Real.pi * r) := by
          have hstep : 2 * ((Real.pi * r ^ 2)⁻¹ * ∫ p in B, |u N p - 0|) ≤
              2 * ((Real.pi * r ^ 2)⁻¹ * ((2 * r) * (2 * a))) := by
            gcongr
          have heq : 2 * ((Real.pi * r ^ 2)⁻¹ * ((2 * r) * (2 * a))) = 4 / (Real.pi * r) := by
            simp only [a]
            have hr_ne : r ≠ 0 := hr.ne'
            have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
            field_simp
            ring
          linarith
        have h2 : 4 / (Real.pi * r) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three, hr_gt]
        linarith

end OMA.S_mo_483848.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483848.main) := by
  intro hmain
  rcases hmain 2 (by norm_num) OMA.S_mo_483848.Disproof.slitPlane
      OMA.S_mo_483848.Disproof.isOpen_slitPlane
      OMA.S_mo_483848.Disproof.isConnected_slitPlane
      OMA.S_mo_483848.Disproof.isDSet_slitPlane
    with ⟨C, hC, hbound⟩
  let N : ℝ := 128 * C + 1
  have hN : 0 ≤ N := by positivity
  have h1 := OMA.S_mo_483848.Disproof.lower_bound_bmoSeminorm hN
  have h2 := hbound (OMA.S_mo_483848.Disproof.u N) (OMA.S_mo_483848.Disproof.inBMO_u hN)
  have h3 := OMA.S_mo_483848.Disproof.upper_bound_bmoStarSeminorm hN
  have h4 : ENNReal.ofReal (N / 16) ≤ ENNReal.ofReal C * ENNReal.ofReal 8 := by
    calc ENNReal.ofReal (N / 16)
        ≤ OMA.S_mo_483848.bmoSeminorm OMA.S_mo_483848.Disproof.slitPlane
            (OMA.S_mo_483848.Disproof.u N) := h1
      _ ≤ ENNReal.ofReal C * OMA.S_mo_483848.bmoStarSeminorm OMA.S_mo_483848.Disproof.slitPlane
            (OMA.S_mo_483848.Disproof.u N) := h2
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal 8 := by gcongr
  rw [← ENNReal.ofReal_mul hC.le] at h4
  have h5 : N / 16 ≤ C * 8 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
  simp only [N] at h5
  linarith
