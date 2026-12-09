import OMAStatements.S_arxiv_2309_09961
import Mathlib

/-!
# Proof of arXiv:2309.09961 Section 3.2/3.3: Tight bounds on straightforward stepsize patterns

We prove the two upper bounds from Grimmer–Shu–Wang (Section 3.2/3.3):
- For `t = 1`, any straightforward pattern `h` satisfies `h 0 < 2` (using `f(x) = x₀²/2`).
- For `t = 3`, any symmetric straightforward pattern `![a, b, a]` satisfies `2 * a + b < 8`,
  combining the 1D quadratic `f(x) = x²/2`, the symmetric 1D Huber antiderivative of
  `max (-r) (min r t)` (`b < 2a + 2`), and the one-sided 1D Huber antiderivative of
  `max (-r) t` (`a ≥ 2 → b > a - 2`).
-/

namespace OMA.Arxiv230909961

open OMA.S_arxiv_2309_09961

private noncomputable def e0 : E 1 :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 1)

private lemma e0_apply : e0 0 = 1 := rfl

private lemma e0_norm : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e0_apply]
  have h0 : 0 ≤ ‖e0‖ := norm_nonneg _
  nlinarith

private lemma e0_inner (y : E 1) : inner ℝ e0 y = y 0 := by
  rw [PiLp.inner_apply]
  simp [e0_apply]

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a b - min a c| ≤ |b - c| := by
  simp only [min_def, abs_le]
  split_ifs <;> constructor <;> linarith [abs_nonneg (b - c), le_abs_self (b - c), neg_le_abs (b - c)]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a b - max a c| ≤ |b - c| := by
  simp only [max_def, abs_le]
  split_ifs <;> constructor <;> linarith [abs_nonneg (b - c), le_abs_self (b - c), neg_le_abs (b - c)]

private noncomputable def antideriv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, g s

private lemma antideriv_convexOn (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : Monotone g) :
    ConvexOn ℝ Set.univ (antideriv g) := by
  have hd : ∀ t : ℝ, HasDerivAt (antideriv g) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · by_cases hu0 : u = 0
    · subst hu0; simp at huv; subst huv; simp
    by_cases hv0 : v = 0
    · subst hv0; simp at huv; subst huv; simp
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    let z : ℝ := u * x + v * y
    have hzu : z - x = v * (y - x) := by
      dsimp [z]
      have hu_eq : u = 1 - v := by linarith
      rw [hu_eq]; ring
    have hzv : y - z = u * (y - x) := by
      dsimp [z]
      have hv_eq : v = 1 - u := by linarith
      rw [hv_eq]; ring
    have hxz : x < z := by
      have : 0 < v * (y - x) := mul_pos hv_pos (sub_pos.mpr hxy)
      linarith
    have hzy : z < y := by
      have : 0 < u * (y - x) := mul_pos hu_pos (sub_pos.mpr hxy)
      linarith
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (antideriv g) g hxz
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (antideriv g) g hzy
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
    have hg_le : g c₁ ≤ g c₂ := hg_mono (hc₁.2.trans hc₂.1).le
    rw [hslope₁, hslope₂] at hg_le
    rw [hzu, hzv] at hg_le
    have hmul : (antideriv g z - antideriv g x) * u ≤ (antideriv g y - antideriv g z) * v := by
      have h1 : (antideriv g z - antideriv g x) / (v * (y - x)) * (u * v * (y - x)) ≤
          (antideriv g y - antideriv g z) / (u * (y - x)) * (u * v * (y - x)) :=
        mul_le_mul_of_nonneg_right hg_le (by positivity)
      have hvy : v * (y - x) ≠ 0 := by nlinarith
      have huy : u * (y - x) ≠ 0 := by nlinarith
      field_simp [hvy, huy] at h1
      linarith
    change antideriv g z ≤ u * antideriv g x + v * antideriv g y
    have hcomb : antideriv g z * (u + v) ≤ u * antideriv g x + v * antideriv g y := by linarith [hmul]
    rwa [huv, mul_one] at hcomb
  · simp [← add_mul, huv]
  · by_cases hu0 : u = 0
    · subst hu0; simp at huv; subst huv; simp
    by_cases hv0 : v = 0
    · subst hv0; simp at huv; subst huv; simp
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    let z : ℝ := u * x + v * y
    have hzv : z - y = u * (x - y) := by
      dsimp [z]
      have hv_eq : v = 1 - u := by linarith
      rw [hv_eq]; ring
    have hzu : x - z = v * (x - y) := by
      dsimp [z]
      have hu_eq : u = 1 - v := by linarith
      rw [hu_eq]; ring
    have hyz : y < z := by
      have : 0 < u * (x - y) := mul_pos hu_pos (sub_pos.mpr hyx)
      linarith
    have hzx : z < x := by
      have : 0 < v * (x - y) := mul_pos hv_pos (sub_pos.mpr hyx)
      linarith
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (antideriv g) g hyz
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (antideriv g) g hzx
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
    have hg_le : g c₁ ≤ g c₂ := hg_mono (hc₁.2.trans hc₂.1).le
    rw [hslope₁, hslope₂] at hg_le
    rw [hzv, hzu] at hg_le
    have hmul : (antideriv g z - antideriv g y) * v ≤ (antideriv g x - antideriv g z) * u := by
      have h1 : (antideriv g z - antideriv g y) / (u * (x - y)) * (u * v * (x - y)) ≤
          (antideriv g x - antideriv g z) / (v * (x - y)) * (u * v * (x - y)) :=
        mul_le_mul_of_nonneg_right hg_le (by positivity)
      have hux : u * (x - y) ≠ 0 := by nlinarith
      have hvx : v * (x - y) ≠ 0 := by nlinarith
      field_simp [hux, hvx] at h1
      linarith
    change antideriv g z ≤ u * antideriv g x + v * antideriv g y
    have hcomb : antideriv g z * (u + v) ≤ u * antideriv g x + v * antideriv g y := by linarith [hmul]
    rwa [huv, mul_one] at hcomb

private lemma antideriv_hasGradientAt (g : ℝ → ℝ) (hg_cont : Continuous g) (x : E 1) :
    HasGradientAt (fun z : E 1 => antideriv g (z 0)) (g (x 0) • e0) x := by
  have hH : HasDerivAt (antideriv g) (g (x 0)) (x 0) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (x 0))
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hL0 : HasFDerivAt (fun z : E 1 => z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := hH.comp_hasFDerivAt x hL0
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, e0_inner]

private lemma antideriv_smoothConvex (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_lip : ∀ s t, |g s - g t| ≤ |s - t|) :
    IsSmoothConvex 1 (fun x : E 1 => antideriv g (x 0)) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : E 1 => antideriv g (x 0)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v hu hv huv
    simpa using (antideriv_convexOn g hg_cont hg_mono).2 trivial trivial hu hv huv
  refine ⟨hconv, fun x => (antideriv_hasGradientAt g hg_cont x).differentiableAt, ?_⟩
  intro x y
  rw [(antideriv_hasGradientAt g hg_cont x).gradient,
    (antideriv_hasGradientAt g hg_cont y).gradient,
    ← sub_smul, norm_smul, e0_norm, mul_one, one_mul]
  calc
    ‖g (x 0) - g (y 0)‖ = |g (x 0) - g (y 0)| := Real.norm_eq_abs _
    _ ≤ |x 0 - y 0| := hg_lip (x 0) (y 0)
    _ = ‖(x - y) 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0

private lemma antideriv_gradient (g : ℝ → ℝ) (hg_cont : Continuous g) (x : E 1) :
    gradient (fun z : E 1 => antideriv g (z 0)) x = g (x 0) • e0 :=
  (antideriv_hasGradientAt g hg_cont x).gradient

private lemma prop34_quad {t : ℕ} {h : Fin t → ℝ} (hS : Straightforward h)
    (hpos : 0 < ∑ i, h i) :
    |∏ i : Fin t, (1 - h i)| < 1 := by
  rcases hS with ⟨Δ, hΔ, hW⟩
  let r : ℝ := min 1 (Real.sqrt Δ)
  have hr_pos : 0 < r := lt_min one_pos (Real.sqrt_pos.mpr hΔ)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_sq_le : r ^ 2 ≤ Δ := by
    calc
      r ^ 2 ≤ (Real.sqrt Δ) ^ 2 := by gcongr; exact min_le_right _ _
      _ = Δ := Real.sq_sqrt hΔ.le
  let f : E 1 → ℝ := fun x => antideriv id (x 0)
  have hf_val : ∀ c : ℝ, f (c • e0) = (1 / 2 : ℝ) * c ^ 2 := by
    intro c
    have hc : (c • e0) 0 = c := by simp [e0_apply]
    simp [f, antideriv, hc, integral_id]
    ring
  let δ : ℝ := (1 / 2 : ℝ) * r ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) (1 * 1 ^ 2 * Δ) := ⟨hδ_pos.le, by dsimp [δ]; nlinarith [hr_sq_le]⟩
  have hbound := hW 1 1 one_pos one_pos δ hδ_mem 1 f (r • e0) 0
    (antideriv_smoothConvex id continuous_id monotone_id (fun _ _ => le_rfl))
    (by simp [norm_smul, e0_norm, Real.norm_of_nonneg hr_pos.le, hr_le_one])
    (by rw [hf_val]; simp [f, antideriv, δ])
    (by rw [antideriv_gradient id continuous_id]; simp)
  have hiter : ∀ k ≤ t, gdIter f 1 h (r • e0) k =
      ((∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), (1 - h i)) * r) • e0 := by
    intro k hk
    induction k with
    | zero => simp [gdIter]
    | succ k ih =>
      have hk_lt : k < t := hk
      have ih' := ih hk_lt.le
      rw [gdIter, dif_pos hk_lt, ih', antideriv_gradient id continuous_id]
      have hcoord : (((∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), (1 - h i)) * r) • e0) 0 =
          (∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), (1 - h i)) * r := by
        simp [e0_apply]
      rw [id_eq, hcoord, div_one, ← smul_assoc, ← sub_smul]
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < k + 1) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin t => i.val < k)) := by
        ext i
        simp [Fin.ext_iff]
        omega
      have hnot : (⟨k, hk_lt⟩ : Fin t) ∉ Finset.univ.filter (fun i : Fin t => i.val < k) := by
        simp
      rw [hfilt, Finset.prod_insert hnot]
      ring
  have ht := hiter t le_rfl
  have hprod_filt : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
    ext i
    simp
  rw [hprod_filt] at ht
  rw [ht] at hbound
  have hfx0 : f 0 = 0 := by simp [f, antideriv]
  have hfx_t : f (((∏ i, (1 - h i)) * r) • e0) = (∏ i, (1 - h i)) ^ 2 * δ := by
    rw [hf_val]
    dsimp [δ]
    ring
  rw [hfx_t, hfx0, sub_zero, one_mul, one_pow, div_one] at hbound
  have hsq_lt : (∏ i : Fin t, (1 - h i)) ^ 2 < 1 := by
    have h1 : (∏ i, (1 - h i)) ^ 2 * δ < 1 * δ := by nlinarith [sq_pos_of_pos hδ_pos]
    exact lt_of_mul_lt_mul_right h1 hδ_pos.le
  rwa [← sq_abs, sq_lt_one_iff_abs_lt_one, abs_abs] at hsq_lt

private lemma symm_huber_bound {a b : ℝ} (hS : Straightforward ![a, b, a])
    (ha : 0 < a) (hsum : 0 < 2 * a + b) :
    b < 2 * a + 2 := by
  by_contra hle
  push Not at hle
  rcases hS with ⟨Δ, hΔ, hW⟩
  let r : ℝ := min (1 / (a + 2)) (Δ / (a + 2))
  have ha2 : 0 < a + 2 := by linarith
  have hr_pos : 0 < r := lt_min (div_pos one_pos ha2) (div_pos hΔ ha2)
  let g : ℝ → ℝ := fun t => max (-r) (min r t)
  have hg_cont : Continuous g := continuous_const.max (continuous_const.min continuous_id)
  have hg_mono : Monotone g := fun s t hst =>
    max_le_max le_rfl (min_le_min le_rfl hst)
  have hg_lip : ∀ s t, |g s - g t| ≤ |s - t| := fun s t =>
    (abs_max_sub_max_le (-r) (min r s) (min r t)).trans (abs_min_sub_min_le r s t)
  have hg_zero : g 0 = 0 := by simp [g, hr_pos.le]
  let f : E 1 → ℝ := fun x => antideriv g (x 0)
  let x₀ : E 1 := (-(a + 1) * r) • e0
  have hx0_coord : x₀ 0 = -(a + 1) * r := by simp [x₀, e0_apply]
  have hx0_norm : ‖x₀‖ ≤ 1 := by
    rw [norm_smul, e0_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos,
      abs_of_neg (by linarith)]
    have hr1 : r ≤ 1 / (a + 2) := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ a + 1),
      div_mul_cancel₀ (1 : ℝ) ha2.ne']
  have hδ_pos : 0 < f x₀ := by
    dsimp [f, antideriv]
    rw [hx0_coord, intervalIntegral.integral_symm]
    have hle_zero : ∀ s ∈ Set.Icc (-(a + 1) * r) 0, 0 ≤ -g s := by
      intro s hs
      have hs0 : s ≤ 0 := hs.2
      have : g s ≤ 0 := by simp [g, hr_pos.le, hs0]
      linarith
    have hint1 : 0 < ∫ s in (-r)..0, (-g s) := by
      have hcon : ∫ s in (-r)..0, (-g s) = ∫ s in (-r)..0, (-s) := by
        refine intervalIntegral.integral_congr ?_
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hgs : g s = s := by
          dsimp [g]
          rw [min_eq_right (by linarith [hs.1, hs.2]), max_eq_right hs.1]
        dsimp only
        rw [hgs]
      rw [hcon, intervalIntegral.integral_neg, integral_id]
      ring_nf
      positivity
    have hint2 : ∫ s in (-r)..0, (-g s) ≤ ∫ s in (-(a + 1) * r)..0, (-g s) := by
      change ∫ s in (-r)..0, (-g) s ≤ ∫ s in (-(a + 1) * r)..0, (-g) s
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.neg).intervalIntegrable (-(a + 1) * r) (-r))
        ((hg_cont.neg).intervalIntegrable (-r) 0)]
      have hn : 0 ≤ ∫ s in (-(a + 1) * r)..(-r), (-g) s :=
        intervalIntegral.integral_nonneg (by nlinarith) fun s hs => hle_zero s ⟨hs.1, by linarith [hs.2]⟩
      linarith
    simp_rw [intervalIntegral.integral_neg] at hint1 hint2
    linarith
  have hδ_le : f x₀ ≤ Δ := by
    have hle_r : ∀ s, ‖g s‖ ≤ r := by
      intro s
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hn : ‖∫ s in (0 : ℝ)..(-(a + 1) * r), g s‖ ≤ r * |-(a + 1) * r - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hle_r s)
    have h1 : f x₀ ≤ |f x₀| := le_abs_self _
    dsimp [f, antideriv] at h1
    rw [hx0_coord, ← Real.norm_eq_abs] at h1
    have h2 : |-(a + 1) * r - 0| = (a + 1) * r := by
      rw [sub_zero, abs_mul, abs_of_pos hr_pos, abs_of_neg (by linarith)]
      ring
    rw [h2] at hn
    have hr2 : r ≤ Δ / (a + 2) := min_le_right _ _
    have hr1 : r ≤ 1 := by
      have : r ≤ 1 / (a + 2) := min_le_left _ _
      exact this.trans ((div_le_one ha2).mpr (by linarith))
    have h3 : r * ((a + 1) * r) ≤ Δ := by
      calc
        r * ((a + 1) * r) ≤ 1 * ((a + 1) * r) := by gcongr
        _ ≤ (a + 2) * r := by nlinarith
        _ ≤ (a + 2) * (Δ / (a + 2)) := by gcongr
        _ = Δ := mul_div_cancel₀ Δ ha2.ne'
    dsimp [f, antideriv]
    rw [hx0_coord]
    exact h1.trans (hn.trans h3)
  have hbound := hW 1 1 one_pos one_pos (f x₀) ⟨hδ_pos.le, by simpa using hδ_le⟩ 1 f x₀ 0
    (antideriv_smoothConvex g hg_cont hg_mono hg_lip) (by simpa using hx0_norm)
    (by simp [f, antideriv]) (by simp [f, antideriv_gradient g hg_cont, hg_zero])
  have hx1 : gdIter f 1 ![a, b, a] x₀ 1 = (-r) • e0 := by
    rw [gdIter, dif_pos (by decide), gdIter, antideriv_gradient g hg_cont]
    have hg0 : g (x₀ 0) = -r := by
      rw [hx0_coord]
      dsimp [g]
      rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    rw [hg0, div_one, ← smul_assoc]
    dsimp [x₀]
    rw [← sub_smul]
    congr 1
    ring
  have hx2 : gdIter f 1 ![a, b, a] x₀ 2 = ((b - 1) * r) • e0 := by
    rw [gdIter, dif_pos (by decide), hx1, antideriv_gradient g hg_cont]
    have hcoord1 : ((-r) • e0) 0 = -r := by simp [e0_apply]
    have hg1 : g (((-r) • e0) 0) = -r := by
      rw [hcoord1]
      simp [g, hr_pos.le]
    rw [hg1, div_one, ← smul_assoc, ← sub_smul]
    congr 1
    simp [Matrix.cons_val_one]
    ring
  have hx3 : gdIter f 1 ![a, b, a] x₀ 3 = ((b - a - 1) * r) • e0 := by
    rw [gdIter, dif_pos (by decide), hx2, antideriv_gradient g hg_cont]
    have hcoord2 : (((b - 1) * r) • e0) 0 = (b - 1) * r := by simp [e0_apply]
    have hg2 : g ((((b - 1) * r) • e0) 0) = r := by
      rw [hcoord2]
      dsimp [g]
      rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
    rw [hg2, div_one, ← smul_assoc, ← sub_smul]
    congr 1
    simp [Matrix.cons_val_two]
    ring
  rw [hx3] at hbound
  have hf_ge : f x₀ ≤ f (((b - a - 1) * r) • e0) := by
    simp only [f, antideriv, hx0_coord, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one]
    have heven : ∫ s in (0 : ℝ)..(-(a + 1) * r), g s = ∫ s in (0 : ℝ)..((a + 1) * r), g s := by
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := (a + 1) * r)
      simp only [neg_zero] at hcomp
      have hneg_eq : -((a + 1) * r) = -(a + 1) * r := by ring
      rw [hneg_eq] at hcomp
      have hodd : ∀ s : ℝ, g (-s) = -g s := by
        intro s
        simp [g, max_def, min_def]
        split_ifs <;> linarith
      simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
      rw [intervalIntegral.integral_symm]
      linarith [hcomp]
    rw [heven]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 ((a + 1) * r))
      (hg_cont.intervalIntegrable ((a + 1) * r) ((b - a - 1) * r))]
    have htail : 0 ≤ ∫ s in ((a + 1) * r)..((b - a - 1) * r), g s := by
      refine intervalIntegral.integral_nonneg (by nlinarith) ?_
      intro s hs
      have hs0 : 0 ≤ s := by nlinarith [hs.1]
      simp [g, hr_pos.le, hs0]
    linarith
  have hzero : f 0 = 0 := by simp [f, antideriv]
  rw [hzero, sub_zero, one_mul, one_pow, div_one] at hbound
  have hsum_simp : ∑ i : Fin 3, ![a, b, a] i = 2 * a + b := by
    rw [Fin.sum_univ_three]
    simp; ring
  rw [hsum_simp] at hbound
  nlinarith [sq_pos_of_pos hδ_pos]

private lemma onesided_huber_bound {a b : ℝ} (hS : Straightforward ![a, b, a])
    (ha : 2 ≤ a) (hb : 0 < b) :
    a - 2 < b := by
  by_contra hle
  push Not at hle
  rcases hS with ⟨Δ, hΔ, hW⟩
  let r : ℝ := min 1 (Real.sqrt Δ)
  have hr_pos : 0 < r := lt_min one_pos (Real.sqrt_pos.mpr hΔ)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_sq_le : r ^ 2 ≤ Δ := by
    calc
      r ^ 2 ≤ (Real.sqrt Δ) ^ 2 := by gcongr; exact min_le_right _ _
      _ = Δ := Real.sq_sqrt hΔ.le
  let g : ℝ → ℝ := fun t => max (-r) t
  have hg_cont : Continuous g := continuous_const.max continuous_id
  have hg_mono : Monotone g := fun s t hst => max_le_max le_rfl hst
  have hg_lip : ∀ s t, |g s - g t| ≤ |s - t| := fun s t => abs_max_sub_max_le (-r) s t
  have hg_zero : g 0 = 0 := by simp [g, hr_pos.le]
  let f : E 1 → ℝ := fun x => antideriv g (x 0)
  let x₀ : E 1 := r • e0
  have hx0_coord : x₀ 0 = r := by simp [x₀, e0_apply]
  have hx0_norm : ‖x₀‖ ≤ 1 := by
    simp [x₀, norm_smul, e0_norm, Real.norm_of_nonneg hr_pos.le, hr_le_one]
  have hf_x0 : f x₀ = (1 / 2 : ℝ) * r ^ 2 := by
    dsimp [f, antideriv]
    rw [hx0_coord]
    have hcon : ∫ s in (0 : ℝ)..r, g s = ∫ s in (0 : ℝ)..r, s := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      rw [Set.uIcc_of_le hr_pos.le] at hs
      simp [g]; linarith [hs.1]
    rw [hcon, integral_id]
    ring
  have hδ_pos : 0 < f x₀ := by rw [hf_x0]; positivity
  have hδ_le : f x₀ ≤ Δ := by rw [hf_x0]; nlinarith [hr_sq_le]
  have hbound := hW 1 1 one_pos one_pos (f x₀) ⟨hδ_pos.le, by simpa using hδ_le⟩ 1 f x₀ 0
    (antideriv_smoothConvex g hg_cont hg_mono hg_lip) (by simpa using hx0_norm)
    (by simp [f, antideriv]) (by simp [f, antideriv_gradient g hg_cont, hg_zero])
  have hx1 : gdIter f 1 ![a, b, a] x₀ 1 = ((1 - a) * r) • e0 := by
    rw [gdIter, dif_pos (by decide), gdIter, antideriv_gradient g hg_cont]
    have hg0 : g (x₀ 0) = r := by rw [hx0_coord]; simp [g]; linarith
    rw [hg0, div_one, ← smul_assoc]
    dsimp [x₀]
    rw [← sub_smul]
    congr 1; ring
  have hx2 : gdIter f 1 ![a, b, a] x₀ 2 = ((1 - a + b) * r) • e0 := by
    rw [gdIter, dif_pos (by decide), hx1, antideriv_gradient g hg_cont]
    have hcoord1 : (((1 - a) * r) • e0) 0 = (1 - a) * r := by simp [e0_apply]
    have hg1 : g ((((1 - a) * r) • e0) 0) = -r := by
      rw [hcoord1]; simp [g]; nlinarith
    rw [hg1, div_one, ← smul_assoc, ← sub_smul]
    congr 1; simp [Matrix.cons_val_one]; ring
  have hx3 : gdIter f 1 ![a, b, a] x₀ 3 = ((1 + b) * r) • e0 := by
    rw [gdIter, dif_pos (by decide), hx2, antideriv_gradient g hg_cont]
    have hcoord2 : (((1 - a + b) * r) • e0) 0 = (1 - a + b) * r := by simp [e0_apply]
    have hg2 : g ((((1 - a + b) * r) • e0) 0) = -r := by
      rw [hcoord2]; simp [g]; nlinarith
    rw [hg2, div_one, ← smul_assoc, ← sub_smul]
    congr 1; simp [Matrix.cons_val_two]; ring
  rw [hx3] at hbound
  have hf_ge : f x₀ ≤ f (((1 + b) * r) • e0) := by
    rw [hf_x0]
    simp only [f, antideriv, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one]
    have hcon : ∫ s in (0 : ℝ)..((1 + b) * r), g s = ∫ s in (0 : ℝ)..((1 + b) * r), s := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      rw [Set.uIcc_of_le (by positivity)] at hs
      simp [g]; linarith [hs.1]
    rw [hcon, integral_id]
    have h1b : 1 ≤ (1 + b) ^ 2 := by nlinarith
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  have hzero : f 0 = 0 := by simp [f, antideriv]
  rw [hzero, sub_zero, one_mul, one_pow, div_one] at hbound
  have hsum_simp : ∑ i : Fin 3, ![a, b, a] i = 2 * a + b := by
    rw [Fin.sum_univ_three]; simp; ring
  rw [hsum_simp] at hbound
  nlinarith [sq_pos_of_pos hδ_pos]

end OMA.Arxiv230909961

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := by
  constructor
  · intro h hS
    rw [Fin.sum_univ_one]
    by_contra hge
    push Not at hge
    have hpos : 0 < ∑ i : Fin 1, h i := by rw [Fin.sum_univ_one]; linarith
    have h34 := OMA.Arxiv230909961.prop34_quad hS hpos
    rw [Fin.prod_univ_one] at h34
    have : 1 ≤ |1 - h 0| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    linarith
  · intro a b hS
    by_contra hge
    push Not at hge
    have hsum_pos : 0 < ∑ i : Fin 3, ![a, b, a] i := by
      rw [Fin.sum_univ_three]; simp; linarith
    have h34 := OMA.Arxiv230909961.prop34_quad hS hsum_pos
    rw [Fin.prod_univ_three] at h34
    change |(1 - a) * (1 - b) * (1 - a)| < 1 at h34
    have h34' : (1 - a) ^ 2 * |1 - b| < 1 := by
      have heq : |(1 - a) * (1 - b) * (1 - a)| = (1 - a) ^ 2 * |1 - b| := by
        rw [show (1 - a) * (1 - b) * (1 - a) = (1 - a) ^ 2 * (1 - b) by ring, abs_mul,
          abs_of_nonneg (sq_nonneg _)]
      rwa [heq] at h34
    have ha_pos : 0 < a := by
      by_contra ha0
      push Not at ha0
      have hb8 : 8 ≤ b := by linarith
      have h1 : 1 ≤ (1 - a) ^ 2 := by nlinarith
      have h2 : 7 ≤ |1 - b| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have hmul : 1 * 7 ≤ (1 - a) ^ 2 * |1 - b| := mul_le_mul h1 h2 (by norm_num) (by positivity)
      linarith
    have hb_pos : 0 < b := by
      by_contra hb0
      push Not at hb0
      have ha4 : 4 ≤ a := by linarith
      have h1 : 9 ≤ (1 - a) ^ 2 := by nlinarith
      have h2 : 1 ≤ |1 - b| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hmul : 9 * 1 ≤ (1 - a) ^ 2 * |1 - b| := mul_le_mul h1 h2 (by norm_num) (by positivity)
      linarith
    have h35 := OMA.Arxiv230909961.symm_huber_bound hS ha_pos (by linarith)
    let x : ℝ := a - 1
    let y : ℝ := b - 1
    have hx_gt : 1 / 2 < x := by dsimp [x]; linarith
    have hxy_sum : 5 ≤ 2 * x + y := by dsimp [x, y]; linarith
    have hprod : x ^ 2 * |y| < 1 := by
      have hxa : x ^ 2 = (1 - a) ^ 2 := by dsimp [x]; ring
      have hyb : |y| = |1 - b| := by dsimp [y]; rw [abs_sub_comm]
      rw [hxa, hyb]
      exact h34'
    by_cases hx_le : x ≤ 7 / 3
    · have hy_pos : 0 < y := by linarith
      have hxy : x ^ 2 * (5 - 2 * x) ≤ x ^ 2 * |y| := by
        rw [abs_of_pos hy_pos]
        nlinarith [sq_nonneg x]
      have hcubic : 1 < x ^ 2 * (5 - 2 * x) := by
        have hfact : x ^ 2 * (5 - 2 * x) - 1 = -(2 * x - 1) * ((x - 1) ^ 2 - 2) := by ring
        have h1 : 0 < 2 * x - 1 := by linarith
        have h2 : (x - 1) ^ 2 - 2 < 0 := by nlinarith
        nlinarith
      linarith
    · have hx_gt73 : 7 / 3 < x := lt_of_not_ge hx_le
      have ha2 : 2 ≤ a := by dsimp [x] at hx_gt73; linarith
      have h36 := OMA.Arxiv230909961.onesided_huber_bound hS ha2 hb_pos
      have hy_gt : x - 2 < y := by dsimp [x, y]; linarith
      have hy_pos : 1 / 3 < y := by linarith
      have hy_abs : |y| = y := abs_of_pos (by linarith)
      rw [hy_abs] at hprod
      have hxsq : (7 / 3 : ℝ) ^ 2 < x ^ 2 := by nlinarith
      nlinarith
