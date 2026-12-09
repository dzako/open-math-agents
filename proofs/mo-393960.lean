import OMAStatements.S_mo_393960
import Mathlib

/-!
# Proof (Disproof) for mo-393960: No Sidon set yields a bump basis on the unit circle

We refute the existence of a Sidon set `E : Set ℤ` whose closed span contains arbitrarily
narrow bumps at rational points of the unit circle:
1. For any `m : ℤ`, `∫ θ in 0..2π, (Circle.exp θ : ℂ) ^ m` equals `2π` if `m = 0` and `0`
   otherwise, recovering each coefficient `a m` of a finite trigonometric polynomial `h` on `E`
   as `(2π)⁻¹ ∫ θ in 0..2π, h (Circle.exp θ) * (Circle.exp θ : ℂ) ^ (-m)`.
2. Using `Circle.coe_exp` and Jordan's inequality (`Real.mul_le_sin`), any `δ`-bump `h` at
   `p = Circle.exp θ₀` (`δ ≤ 1/4`) satisfies `‖h (Circle.exp θ)‖ ≤ δ` whenever
   `π * δ ≤ |θ - θ₀| ≤ π`, giving `‖a m‖ ≤ 3 * δ` for all `m`.
3. Given a Sidon constant `C₀ > 0`, pick `N ≥ max 2 (⌈6 * C₀⌉₊ + 1)` distinct roots of unity
   `p r = Circle.exp (2π r / N)` separated by `d_min > 0`. Recursively constructing `N` bumps
   around `p r` and discarding all frequencies used in earlier steps yields disjointly
   supported trigonometric polynomials summing to `G` with `‖G‖ ≤ 3` yet `ℓ¹`-sum at least
   `N / 2 > 3 * C₀`, contradicting the Sidon inequality.
-/

namespace OMA.P_mo_393960

open OMA.S_mo_393960

private lemma circleExp_pow (k : ℕ) (x : ℝ) :
    (Circle.exp x) ^ k = Circle.exp ((k : ℝ) * x) := by
  induction k with
  | zero => simp [Circle.exp_zero]
  | succ k ih =>
      rw [pow_succ, ih, ← Circle.exp_add]
      congr 1
      push_cast
      ring

private lemma circleExp_zpow (k : ℤ) (x : ℝ) :
    (Circle.exp x) ^ k = Circle.exp ((k : ℝ) * x) := by
  induction k using Int.induction_on with
  | zero => simp [Circle.exp_zero]
  | succ n ih =>
      rw [zpow_add, zpow_one, ih, ← Circle.exp_add]
      congr 1
      push_cast
      ring
  | pred n ih =>
      have hinv : (Circle.exp x)⁻¹ = Circle.exp (-x) :=
        (eq_inv_of_mul_eq_one_left (by rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero])).symm
      rw [zpow_sub, zpow_one, ih, hinv, ← Circle.exp_add]
      congr 1
      push_cast
      ring

private lemma coe_circleExp_zpow (k : ℤ) (θ : ℝ) :
    ((Circle.exp θ : Circle) : ℂ) ^ k = Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  ring

private lemma integral_circleExp_zpow (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Circle.exp θ : Circle) : ℂ) ^ m =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hce :
      (fun θ : ℝ => ((Circle.exp θ : Circle) : ℂ) ^ m) =
        fun θ : ℝ => Complex.exp (((m : ℂ) * Complex.I) * (θ : ℂ)) := by
    funext θ
    exact coe_circleExp_zpow m θ
  rw [hce]
  split_ifs with hm
  · subst hm
    simp
  · let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp (c * (θ : ℂ)) / c
    have hderiv :
        ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt F (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have hexp := hlin.cexp.div_const c
      simpa [F, mul_div_cancel_right₀ _ hc] using hexp
    have hint :
        IntervalIntegrable (fun θ : ℝ => Complex.exp (c * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
        0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show c * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp [c]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    dsimp [F]
    push_cast
    rw [h2pi, h0, sub_self]

private lemma norm_circleExp_sub (θ θ₀ : ℝ) :
    ‖((Circle.exp θ : Circle) : ℂ) - ((Circle.exp θ₀ : Circle) : ℂ)‖ =
      2 * |Real.sin ((θ - θ₀) / 2)| := by
  let α : ℝ := (θ - θ₀) / 2
  let β : ℝ := (θ + θ₀) / 2
  have h1 : θ = β + α := by dsimp [α, β]; ring
  have h2 : θ₀ = β - α := by dsimp [α, β]; ring
  rw [Circle.coe_exp, Circle.coe_exp]
  have hfac :
      Complex.exp (↑θ * Complex.I) - Complex.exp (↑θ₀ * Complex.I) =
        Complex.exp (↑β * Complex.I) *
          (Complex.exp (↑α * Complex.I) - Complex.exp (-(↑α * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · rw [h1]; push_cast; ring
    · rw [h2]; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hneg : Complex.exp (-(↑α * Complex.I)) = Complex.cos α - Complex.sin α * Complex.I := by
    rw [show -(↑α * Complex.I) = (↑(-α) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hdiff :
      Complex.exp (↑α * Complex.I) - Complex.exp (-(↑α * Complex.I)) =
        ((2 * Real.sin α : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, hneg]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma chord_lower_bound {θ θ₀ : ℝ} (hbd : |θ - θ₀| ≤ Real.pi) :
    2 / Real.pi * |θ - θ₀| ≤
      ‖((Circle.exp θ : Circle) : ℂ) - ((Circle.exp θ₀ : Circle) : ℂ)‖ := by
  rw [norm_circleExp_sub]
  have hα : |((θ - θ₀) / 2)| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbd2 := abs_le.mp hα
  have hsin := Real.mul_le_sin (abs_nonneg ((θ - θ₀) / 2)) hα
  have hsin_abs : Real.sin |((θ - θ₀) / 2)| = |Real.sin ((θ - θ₀) / 2)| := by
    rcases le_total 0 ((θ - θ₀) / 2) with h | h
    · have hs : 0 ≤ Real.sin ((θ - θ₀) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, hbd2.2])
      rw [abs_of_nonneg h, abs_of_nonneg hs]
    · have hs : 0 ≤ Real.sin (-((θ - θ₀) / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by linarith [Real.pi_pos, hbd2.1])
      rw [abs_of_nonpos h, ← abs_neg (Real.sin ((θ - θ₀) / 2)), ← Real.sin_neg, abs_of_nonneg hs]
  rw [hsin_abs] at hsin
  calc
    2 / Real.pi * |θ - θ₀|
        = 2 * (2 / Real.pi * (|θ - θ₀| / 2)) := by ring
    _ = 2 * (2 / Real.pi * |((θ - θ₀) / 2)|) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |Real.sin ((θ - θ₀) / 2)| := mul_le_mul_of_nonneg_left hsin (by norm_num)

private lemma coeff_formula (s : Finset ℤ) (a : ℤ → ℂ) (m : ℤ) (hm : m ∈ s) :
    (2 * Real.pi : ℂ) * a m =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ s, a k • character k) (Circle.exp θ) * ((Circle.exp θ : Circle) : ℂ) ^ (-m) := by
  have hint :
      ∀ k ∈ s,
        IntervalIntegrable
          (fun θ : ℝ => a k * ((Circle.exp θ : Circle) : ℂ) ^ (k - m))
          MeasureTheory.volume 0 (2 * Real.pi) := by
    intro k _
    have hce :
        (fun θ : ℝ => a k * ((Circle.exp θ : Circle) : ℂ) ^ (k - m)) =
          fun θ : ℝ => a k * Complex.exp (((k - m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      funext θ
      rw [coe_circleExp_zpow]
    rw [hce]
    exact (continuous_const.mul
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable
        0 (2 * Real.pi)
  have hrewrite :
      (fun θ : ℝ =>
        (∑ k ∈ s, a k • character k) (Circle.exp θ) * ((Circle.exp θ : Circle) : ℂ) ^ (-m)) =
        fun θ : ℝ => ∑ k ∈ s, a k * ((Circle.exp θ : Circle) : ℂ) ^ (k - m) := by
    funext θ
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, character, ContinuousMap.coe_mk]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, circleExp_zpow k θ, Circle.coe_exp, coe_circleExp_zpow,
      coe_circleExp_zpow, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrewrite, intervalIntegral.integral_finsetSum hint]
  have hterm :
      ∀ k ∈ s,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), a k * ((Circle.exp θ : Circle) : ℂ) ^ (k - m)) =
          if k = m then (2 * Real.pi : ℂ) * a m else 0 := by
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_circleExp_zpow]
    by_cases hkm : k = m
    · subst hkm
      simp [mul_comm]
    · have hsub : k - m ≠ 0 := sub_ne_zero.mpr hkm
      simp [hkm, hsub]
  rw [Finset.sum_congr rfl hterm]
  simp [hm]

private lemma coeff_bound_of_approx_bump {p : Circle} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {s : Finset ℤ} {a : ℤ → ℂ} {h : C(Circle, ℂ)}
    (hh_eq : h = ∑ k ∈ s, a k • character k)
    (hh_norm : ‖h‖ ≤ 2)
    (hh_tail : ∀ z : Circle, δ < ‖(z : ℂ) - (p : ℂ)‖ → ‖h z‖ ≤ δ) :
    ∀ m ∈ s, ‖a m‖ ≤ 3 * δ := by
  intro m hm
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective p
  have hpi : 0 < Real.pi := Real.pi_pos
  let η : ℝ := Real.pi * δ
  have hη_pos : 0 < η := mul_pos hpi hδ_pos
  have hη_le : η ≤ Real.pi / 4 := by dsimp [η]; nlinarith
  have hη_lt_pi : η < Real.pi := by linarith
  let g : ℝ → ℝ := fun θ => ‖h (Circle.exp θ)‖
  have hg_cont : Continuous g := continuous_norm.comp (h.continuous.comp Circle.exp.continuous)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g]
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hper_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), g θ := by
    have hper := hg_per.intervalIntegral_add_eq 0 (θ₀ - Real.pi)
    rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hper
    exact hper
  have hg_le2 : ∀ θ : ℝ, g θ ≤ 2 := fun θ => (h.norm_coe_le_norm (Circle.exp θ)).trans hh_norm
  have hg_tail : ∀ θ : ℝ, η ≤ |θ - θ₀| → |θ - θ₀| ≤ Real.pi → g θ ≤ δ := by
    intro θ hge hle
    refine hh_tail (Circle.exp θ) ?_
    rw [← hθ₀]
    have hch := chord_lower_bound hle
    have hη_eq : 2 / Real.pi * η = 2 * δ := by dsimp [η]; field_simp [hpi.ne']
    have h1 : 2 * δ ≤ 2 / Real.pi * |θ - θ₀| := by
      rw [← hη_eq]
      exact mul_le_mul_of_nonneg_left hge (by positivity)
    linarith
  have hint_g : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b => hg_cont.intervalIntegrable a b
  have hsplit1 :
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), g θ =
        (∫ θ in (θ₀ - Real.pi)..(θ₀ - η), g θ) +
          ∫ θ in (θ₀ - η)..(θ₀ + Real.pi), g θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_g _ _) (hint_g _ _)).symm
  have hsplit2 :
      ∫ θ in (θ₀ - η)..(θ₀ + Real.pi), g θ =
        (∫ θ in (θ₀ - η)..(θ₀ + η), g θ) +
          ∫ θ in (θ₀ + η)..(θ₀ + Real.pi), g θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_g _ _) (hint_g _ _)).symm
  have hI1 : ∫ θ in (θ₀ - Real.pi)..(θ₀ - η), g θ ≤ Real.pi * δ := by
    have hle : θ₀ - Real.pi ≤ θ₀ - η := by linarith
    have hmono :
        ∫ θ in (θ₀ - Real.pi)..(θ₀ - η), g θ ≤
          ∫ _ in (θ₀ - Real.pi)..(θ₀ - η), δ := by
      refine intervalIntegral.integral_mono_on hle (hint_g _ _) intervalIntegrable_const ?_
      intro θ hθ
      refine hg_tail θ ?_ ?_
      · rw [show θ - θ₀ = -(θ₀ - θ) by ring, abs_neg, abs_of_nonneg (by linarith [hθ.2])]
        linarith [hθ.2]
      · rw [show θ - θ₀ = -(θ₀ - θ) by ring, abs_neg, abs_of_nonneg (by linarith [hθ.2])]
        linarith [hθ.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have hI2 : ∫ θ in (θ₀ - η)..(θ₀ + η), g θ ≤ 4 * Real.pi * δ := by
    have hle : θ₀ - η ≤ θ₀ + η := by linarith
    have hmono :
        ∫ θ in (θ₀ - η)..(θ₀ + η), g θ ≤
          ∫ _ in (θ₀ - η)..(θ₀ + η), (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hle (hint_g _ _) intervalIntegrable_const ?_
      intro θ _
      exact hg_le2 θ
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : ((θ₀ + η) - (θ₀ - η)) * 2 = 4 * Real.pi * δ := by dsimp [η]; ring
    linarith
  have hI3 : ∫ θ in (θ₀ + η)..(θ₀ + Real.pi), g θ ≤ Real.pi * δ := by
    have hle : θ₀ + η ≤ θ₀ + Real.pi := by linarith
    have hmono :
        ∫ θ in (θ₀ + η)..(θ₀ + Real.pi), g θ ≤
          ∫ _ in (θ₀ + η)..(θ₀ + Real.pi), δ := by
      refine intervalIntegral.integral_mono_on hle (hint_g _ _) intervalIntegrable_const ?_
      intro θ hθ
      refine hg_tail θ ?_ ?_
      · rw [abs_of_nonneg (by linarith [hθ.1])]
        linarith [hθ.1]
      · rw [abs_of_nonneg (by linarith [hθ.1])]
        linarith [hθ.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have htot : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ 6 * Real.pi * δ := by
    rw [hper_int, hsplit1, hsplit2]
    linarith
  have hnorm_mul : ‖(2 * Real.pi : ℂ) * a m‖ ≤ 6 * Real.pi * δ := by
    rw [coeff_formula s a m hm, ← hh_eq]
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), h (Circle.exp θ) * ((Circle.exp θ : Circle) : ℂ) ^ (-m)‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖h (Circle.exp θ) * ((Circle.exp θ : Circle) : ℂ) ^ (-m)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith : (0 : ℝ) ≤ 2 * Real.pi)
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
            refine intervalIntegral.integral_congr (fun θ _ => ?_)
            rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
      _ ≤ 6 * Real.pi * δ := htot
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h2pi_norm] at hnorm_mul
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  nlinarith

private lemma tail_sum_bound (t used : Finset ℤ) (a : ℤ → ℂ) (δ : ℝ) (N : ℕ)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / (24 * (N : ℝ) * ((used.card : ℝ) + 1)))
    (ha_bd : ∀ k ∈ t, ‖a k‖ ≤ 6 * δ) :
    ‖∑ k ∈ t ∩ used, a k • character k‖ ≤ 1 / (4 * (N : ℝ)) := by
  have hpos_card : (used.card : ℝ) + 1 ≠ 0 := by positivity
  have hcancel :
      ((used.card : ℝ) + 1) * (6 * (1 / (24 * (N : ℝ) * ((used.card : ℝ) + 1)))) =
        1 / (4 * (N : ℝ)) := by
    field_simp [hN_pos.ne', hpos_card]
    ring
  have hchar : ∀ k : ℤ, ‖character k‖ ≤ 1 := fun k =>
    (ContinuousMap.norm_le _ zero_le_one).mpr (fun z => by
      change ‖((z ^ k : Circle) : ℂ)‖ ≤ 1
      rw [Circle.norm_coe])
  calc
    ‖∑ k ∈ t ∩ used, a k • character k‖
        ≤ ∑ k ∈ t ∩ used, ‖a k • character k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ t ∩ used, ‖a k‖ := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact (norm_smul_le (a k) (character k)).trans
            (mul_le_of_le_one_right (norm_nonneg _) (hchar k))
    _ ≤ ∑ _k ∈ t ∩ used, 6 * δ :=
          Finset.sum_le_sum (fun k hk => ha_bd k (Finset.mem_of_mem_inter_left hk))
    _ = ((t ∩ used).card : ℝ) * (6 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((used.card : ℝ) + 1) * (6 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc_le : (t ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
          have hc_real : ((t ∩ used).card : ℝ) ≤ (used.card : ℝ) := Nat.cast_le.mpr hc_le
          linarith
    _ ≤ ((used.card : ℝ) + 1) * (6 * (1 / (24 * (N : ℝ) * ((used.card : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity))
            (by positivity)
    _ = 1 / (4 * (N : ℝ)) := hcancel

private lemma single_step_bump {E : Set ℤ}
    (hbump : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    (p : Circle) (hp : IsOfFinOrder p) (used : Finset ℤ) {rBall : ℝ} (hrBall : 0 < rBall)
    (N : ℕ) (hN : 0 < N) :
    ∃ (s_new : Finset ℤ) (a_new : ℤ → ℂ) (g_new : C(Circle, ℂ)),
      (s_new : Set ℤ) ⊆ E ∧
      Disjoint s_new used ∧
      g_new = ∑ k ∈ s_new, a_new k • character k ∧
      (1 : ℝ) / 2 ≤ ∑ k ∈ s_new, ‖a_new k‖ ∧
      (∀ z : Circle, ‖g_new z‖ ≤ 2) ∧
      (∀ z : Circle, rBall ≤ ‖(z : ℂ) - (p : ℂ)‖ → ‖g_new z‖ ≤ 1 / (2 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨δ, hδ_pos, hδ_le_18, hδ_le_r, hδ_le_card⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ rBall / 3 ∧
        δ ≤ 1 / (24 * (N : ℝ) * ((used.card : ℝ) + 1)) :=
    ⟨min (1 / 8) (min (rBall / 3) (1 / (24 * (N : ℝ) * ((used.card : ℝ) + 1)))),
      by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ', hδ'_lt, f, hf_mem, _, hf_p, hf_norm, hf_tail⟩ := hbump p hp δ hδ_pos
  have hf_clos : f ∈ closure (Submodule.span ℂ (character '' E) : Set C(Circle, ℂ)) := hf_mem
  obtain ⟨h, hh_span, hdist⟩ := Metric.mem_closure_iff.mp hf_clos δ hδ_pos
  rw [dist_comm, dist_eq_norm] at hdist
  have hh_norm : ‖h‖ ≤ 2 := by
    have : ‖h‖ ≤ ‖f‖ + ‖h - f‖ := by
      simpa [sub_add_cancel] using norm_add_le f (h - f)
    linarith
  have hh_p : 1 - δ ≤ ‖h p‖ := by
    have h1 : ‖f p‖ - ‖(h - f) p‖ ≤ ‖h p‖ := by
      have := norm_add_le (h p) ((f - h) p)
      have hsub : h p + (f - h) p = f p := by simp
      rw [hsub] at this
      have hnorm_symm : ‖(f - h) p‖ = ‖(h - f) p‖ := by
        rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, norm_sub_rev]
      linarith
    have h2 : ‖(h - f) p‖ ≤ ‖h - f‖ := (h - f).norm_coe_le_norm p
    rw [hf_p, norm_one] at h1
    linarith
  have hh_tail : ∀ z : Circle, 2 * δ < ‖(z : ℂ) - (p : ℂ)‖ → ‖h z‖ ≤ 2 * δ := by
    intro z hz
    have hz' : δ' < ‖(z : ℂ) - (p : ℂ)‖ := by linarith
    have hfz : ‖f z‖ < δ' := hf_tail z hz'
    have hhz : ‖(h - f) z‖ ≤ ‖h - f‖ := (h - f).norm_coe_le_norm z
    have htri : ‖h z‖ ≤ ‖f z‖ + ‖(h - f) z‖ := by
      simpa [sub_add_cancel] using norm_add_le (f z) ((h - f) z)
    linarith
  obtain ⟨t, ht_sub, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hh_span
  let a : ℤ → ℂ := fun k => if hk : k ∈ t then c ⟨k, hk⟩ else 0
  have hh_eq : h = ∑ k ∈ t, a k • character k := by
    rw [← hc, ← Finset.sum_attach t (fun k => a k • character k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [a]
  have ha_bd : ∀ k ∈ t, ‖a k‖ ≤ 6 * δ := by
    intro k hk
    linarith [coeff_bound_of_approx_bump (by positivity) (by linarith) hh_eq hh_norm hh_tail k hk]
  let s_new : Finset ℤ := t \ used
  let g_new : C(Circle, ℂ) := ∑ k ∈ s_new, a k • character k
  have hsum_all :
      ∑ k ∈ t, a k • character k =
        g_new + ∑ k ∈ t ∩ used, a k • character k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t used), Finset.sdiff_union_inter]
  have hdiff_gh : h - g_new = ∑ k ∈ t ∩ used, a k • character k := by
    rw [hh_eq, hsum_all, add_sub_cancel_left]
  have hnorm_diff : ‖h - g_new‖ ≤ 1 / (4 * (N : ℝ)) := by
    rw [hdiff_gh]
    exact tail_sum_bound t used a δ N hN_pos hδ_pos hδ_le_card ha_bd
  have hN1 : 1 / (4 * (N : ℝ)) ≤ 1 / 4 := by
    have : (4 : ℝ) ≤ 4 * (N : ℝ) := by
      nlinarith [show (1 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN]
    exact one_div_le_one_div_of_le (by norm_num) this
  refine ⟨s_new, a, g_new, ?_, Finset.sdiff_disjoint, rfl, ?_, ?_, ?_⟩
  · exact fun k hk => ht_sub (Finset.sdiff_subset hk)
  · have hg_p : 1 / 2 ≤ ‖g_new p‖ := by
      have htri : ‖h p‖ ≤ ‖g_new p‖ + ‖(h - g_new) p‖ := by
        simpa [add_sub_cancel] using norm_add_le (g_new p) ((h - g_new) p)
      have hp_bd : ‖(h - g_new) p‖ ≤ ‖h - g_new‖ := (h - g_new).norm_coe_le_norm p
      linarith
    calc
      (1 : ℝ) / 2 ≤ ‖g_new p‖ := hg_p
      _ = ‖∑ k ∈ s_new, a k * ((p ^ k : Circle) : ℂ)‖ := by
            simp [g_new, character]
      _ ≤ ∑ k ∈ s_new, ‖a k * ((p ^ k : Circle) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ k ∈ s_new, ‖a k‖ := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [norm_mul, Circle.norm_coe, mul_one]
  · intro z
    have htri : ‖g_new z‖ ≤ ‖h z‖ + ‖(g_new - h) z‖ := by
      simpa [add_sub_cancel] using norm_add_le (h z) ((g_new - h) z)
    have h1 : ‖h z‖ ≤ 1 + δ + δ := by
      have : ‖h z‖ ≤ ‖f z‖ + ‖(h - f) z‖ := by
        simpa [sub_add_cancel] using norm_add_le (f z) ((h - f) z)
      have hfz : ‖f z‖ ≤ ‖f‖ := f.norm_coe_le_norm z
      have hhfz : ‖(h - f) z‖ ≤ ‖h - f‖ := (h - f).norm_coe_le_norm z
      linarith
    have h2 : ‖(g_new - h) z‖ ≤ ‖h - g_new‖ := by
      have := (g_new - h).norm_coe_le_norm z
      rwa [norm_sub_rev] at this
    linarith
  · intro z hz
    have hδ_le_N : 2 * δ ≤ 1 / (4 * (N : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (used.card : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ used.card from Nat.cast_nonneg _]
      have h2 : 24 * (N : ℝ) ≤ 24 * (N : ℝ) * ((used.card : ℝ) + 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : δ ≤ 1 / (24 * (N : ℝ)) :=
        hδ_le_card.trans (one_div_le_one_div_of_le (by positivity) h2)
      have h12 : 1 / (12 * (N : ℝ)) ≤ 1 / (4 * (N : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h24 : 2 * (1 / (24 * (N : ℝ))) = 1 / (12 * (N : ℝ)) := by ring
      linarith
    have h2δ_lt : 2 * δ < ‖(z : ℂ) - (p : ℂ)‖ := by linarith
    have hhz : ‖h z‖ ≤ 2 * δ := hh_tail z h2δ_lt
    have htri : ‖g_new z‖ ≤ ‖h z‖ + ‖(g_new - h) z‖ := by
      simpa [add_sub_cancel] using norm_add_le (h z) ((g_new - h) z)
    have h2 : ‖(g_new - h) z‖ ≤ ‖h - g_new‖ := by
      have := (g_new - h).norm_coe_le_norm z
      rwa [norm_sub_rev] at this
    have hhalf : 1 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
      ring
    linarith

private lemma exists_min_circle_dist (N : ℕ) (hN : 2 ≤ N) (p : Fin N → Circle)
    (hp_inj : Function.Injective p) :
    ∃ d_min : ℝ, 0 < d_min ∧
      ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → d_min ≤ ‖(p r₁ : ℂ) - (p r₂ : ℂ)‖ := by
  let pairs : Finset (Fin N × Fin N) := (Finset.univ : Finset (Fin N)).offDiag
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs, Finset.mem_offDiag, Fin.ext_iff]
  refine ⟨pairs.inf' hpairs_ne (fun rr => ‖(p rr.1 : ℂ) - (p rr.2 : ℂ)‖), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro rr hrr
    have hne : rr.1 ≠ rr.2 := (Finset.mem_offDiag.mp hrr).2.2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hp_inj (Subtype.ext h))))
  · intro r₁ r₂ hne
    exact Finset.inf'_le (fun rr : Fin N × Fin N => ‖(p rr.1 : ℂ) - (p rr.2 : ℂ)‖)
      (show (r₁, r₂) ∈ pairs from
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ r₁, Finset.mem_univ r₂, hne⟩)

private lemma build_disjoint_sum {E : Set ℤ}
    (hbump : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    (N : ℕ) (hN_pos : 0 < N) (p : Fin N → Circle) (hp_fin : ∀ r : Fin N, IsOfFinOrder (p r))
    (rBall : ℝ) (hrBall_pos : 0 < rBall)
    (U : Fin N → Circle → Prop)
    (hU_tail : ∀ r z, ¬ U r z → rBall ≤ ‖(z : ℂ) - (p r : ℂ)‖)
    (hU_disj : ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → ∀ z : Circle, ¬ (U r₁ z ∧ U r₂ z)) :
    ∀ m : ℕ, m ≤ N →
      ∃ (F : Finset ℤ) (c : ℤ → ℂ) (G : C(Circle, ℂ)),
        (F : Set ℤ) ⊆ E ∧
        G = ∑ k ∈ F, c k • character k ∧
        (m : ℝ) / 2 ≤ ∑ k ∈ F, ‖c k‖ ∧
        (∀ z : Circle, ‖G z‖ ≤ 2 + (m : ℝ) / (2 * (N : ℝ))) ∧
        (∀ z : Circle, (∀ r : Fin N, (r : ℕ) < m → ¬ U r z) →
          ‖G z‖ ≤ (m : ℝ) / (2 * (N : ℝ))) := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨∅, 0, 0, by simp, by simp, by simp, fun z => by simp, fun z _ => by simp⟩
  | succ m ih =>
      intro hm_succ
      obtain ⟨F, c, G, hFE, hG_eq, hc_sum, hG_bd, hG_out⟩ := ih (Nat.le_of_succ_le hm_succ)
      let r₀ : Fin N := ⟨m, hm_succ⟩
      obtain ⟨s_new, a_new, g_new, hsE, hdisj, hg_eq, ha_sum, hg_le2, hg_tail⟩ :=
        single_step_bump hbump (p r₀) (hp_fin r₀) F hrBall_pos N hN_pos
      let F' : Finset ℤ := F ∪ s_new
      let c' : ℤ → ℂ := fun k => if k ∈ F then c k else a_new k
      let G' : C(Circle, ℂ) := G + g_new
      have hdisj' : Disjoint F s_new := hdisj.symm
      have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hstep_le : (m : ℝ) / (2 * (N : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
        push_cast
        have : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
        linarith [show ((m : ℝ) + 1) / (2 * (N : ℝ)) =
          (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) by ring]
      have hadd :
          (m : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) =
            ((m + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
        push_cast
        ring
      refine ⟨F', c', G', by rw [Finset.coe_union]; exact Set.union_subset hFE hsE,
        ?_, ?_, fun z => ?_, fun z hno => ?_⟩
      · rw [Finset.sum_union hdisj']
        have h1 : ∑ k ∈ F, c' k • character k = ∑ k ∈ F, c k • character k :=
          Finset.sum_congr rfl (fun k hk => by simp [c', hk])
        have h2 : ∑ k ∈ s_new, c' k • character k = ∑ k ∈ s_new, a_new k • character k := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hnk : k ∉ F := Finset.disjoint_right.mp hdisj' hk
          simp [c', hnk]
        rw [h1, h2, ← hG_eq, ← hg_eq]
      · rw [Finset.sum_union hdisj']
        have h1 : ∑ k ∈ F, ‖c' k‖ = ∑ k ∈ F, ‖c k‖ :=
          Finset.sum_congr rfl (fun k hk => by simp [c', hk])
        have h2 : ∑ k ∈ s_new, ‖c' k‖ = ∑ k ∈ s_new, ‖a_new k‖ := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hnk : k ∉ F := Finset.disjoint_right.mp hdisj' hk
          simp [c', hnk]
        rw [h1, h2]
        push_cast
        linarith
      · have htri : ‖G' z‖ ≤ ‖G z‖ + ‖g_new z‖ := by
          simpa [G'] using norm_add_le (G z) (g_new z)
        by_cases hz : U r₀ z
        · have hno : ∀ r : Fin N, (r : ℕ) < m → ¬ U r z := by
            intro r hrm hzr
            have hne : r ≠ r₀ := fun h => by subst h; exact Nat.lt_irrefl _ hrm
            exact hU_disj r r₀ hne z ⟨hzr, hz⟩
          have hGz := hG_out z hno
          have hg2 := hg_le2 z
          linarith
        · have hGz := hG_bd z
          have hgt := hg_tail z (hU_tail r₀ z hz)
          linarith
      · have htri : ‖G' z‖ ≤ ‖G z‖ + ‖g_new z‖ := by
          simpa [G'] using norm_add_le (G z) (g_new z)
        have hno_prev : ∀ r : Fin N, (r : ℕ) < m → ¬ U r z :=
          fun r hrm => hno r (Nat.lt_succ_of_lt hrm)
        have hno_r0 : ¬ U r₀ z := hno r₀ (Nat.lt_succ_self m)
        have hGz := hG_out z hno_prev
        have hgt := hg_tail z (hU_tail r₀ z hno_r0)
        linarith

end OMA.P_mo_393960

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C₀, hC₀_pos, hSidon⟩, _, hbump⟩
  obtain ⟨N, hN_ge2, hN_real⟩ : ∃ N : ℕ, 2 ≤ N ∧ 6 * C₀ < (N : ℝ) := by
    refine ⟨max 2 (Nat.ceil (6 * C₀) + 1), le_max_left _ _, ?_⟩
    have h1 : 6 * C₀ ≤ (Nat.ceil (6 * C₀) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (6 * C₀) + 1 ≤ max 2 (Nat.ceil (6 * C₀) + 1) := le_max_right _ _
    have h3 : (Nat.ceil (6 * C₀) : ℝ) + 1 ≤
        ((max 2 (Nat.ceil (6 * C₀) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let p : Fin N → Circle := fun r => Circle.exp (2 * Real.pi * ((r : ℝ) / (N : ℝ)))
  have hp_fin : ∀ r : Fin N, IsOfFinOrder (p r) := by
    intro r
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨N, hN_pos, ?_⟩
    dsimp [p]
    rw [OMA.P_mo_393960.circleExp_pow,
      show (N : ℝ) * (2 * Real.pi * ((r : ℝ) / (N : ℝ))) = ((r : ℕ) : ℝ) * (2 * Real.pi) by
        field_simp [hN_real_pos.ne'],
      ← OMA.P_mo_393960.circleExp_pow, Circle.exp_two_pi, one_pow]
  have hp_inj : Function.Injective p := by
    intro r₁ r₂ heq
    dsimp [p] at heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have hdiv : (r₁ : ℝ) / (N : ℝ) = (r₂ : ℝ) / (N : ℝ) + (m : ℝ) := by
      have hm' : 2 * Real.pi * ((r₁ : ℝ) / (N : ℝ)) =
          2 * Real.pi * ((r₂ : ℝ) / (N : ℝ) + (m : ℝ)) := by
        linarith
      exact mul_left_cancel₀ h2pi hm'
    have hmul : (r₁ : ℝ) = (r₂ : ℝ) + (m : ℝ) * (N : ℝ) := by
      calc
        (r₁ : ℝ) = (N : ℝ) * ((r₁ : ℝ) / (N : ℝ)) := by field_simp [hN_real_pos.ne']
        _ = (N : ℝ) * ((r₂ : ℝ) / (N : ℝ) + (m : ℝ)) := by rw [hdiv]
        _ = (r₂ : ℝ) + (m : ℝ) * (N : ℝ) := by field_simp [hN_real_pos.ne']
    have hr1 : (r₁ : ℝ) < N := Nat.cast_lt.mpr r₁.isLt
    have hr2 : (r₂ : ℝ) < N := Nat.cast_lt.mpr r₂.isLt
    have hm_lt1 : |(m : ℝ)| < 1 := by
      have hdiff_lt : |(r₁ : ℝ) - (r₂ : ℝ)| < (N : ℝ) := by
        rw [abs_lt]
        constructor <;> linarith [show (0 : ℝ) ≤ r₁ from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ r₂ from Nat.cast_nonneg _]
      have hmeq : (r₁ : ℝ) - (r₂ : ℝ) = (m : ℝ) * (N : ℝ) := by linarith
      rw [hmeq, abs_mul, abs_of_pos hN_real_pos] at hdiff_lt
      nlinarith
    have hm0 : m = 0 := by
      have hmz : |m| < 1 := by exact_mod_cast hm_lt1
      rw [abs_lt] at hmz
      omega
    have hreq : (r₁ : ℝ) = (r₂ : ℝ) := by rw [hmul, hm0]; simp
    exact Fin.ext (Nat.cast_injective hreq)
  obtain ⟨d_min, hd_pos, hd_le⟩ := OMA.P_mo_393960.exists_min_circle_dist N hN_ge2 p hp_inj
  let rBall : ℝ := d_min / 3
  have hrBall_pos : 0 < rBall := by positivity
  let U : Fin N → Circle → Prop := fun r z => ‖(z : ℂ) - (p r : ℂ)‖ < rBall
  have hU_tail : ∀ r z, ¬ U r z → rBall ≤ ‖(z : ℂ) - (p r : ℂ)‖ := fun r z hz => by
    simpa [U, not_lt] using hz
  have hU_disj : ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → ∀ z : Circle, ¬ (U r₁ z ∧ U r₂ z) := by
    intro r₁ r₂ hne z ⟨hz₁, hz₂⟩
    have hdl := hd_le r₁ r₂ hne
    have htri : ‖(p r₁ : ℂ) - (p r₂ : ℂ)‖ ≤
        ‖(z : ℂ) - (p r₁ : ℂ)‖ + ‖(z : ℂ) - (p r₂ : ℂ)‖ := by
      have h1 : (p r₁ : ℂ) - (p r₂ : ℂ) = ((z : ℂ) - (p r₂ : ℂ)) - ((z : ℂ) - (p r₁ : ℂ)) := by
        ring
      rw [h1]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    dsimp [U, rBall] at hz₁ hz₂
    linarith
  obtain ⟨F, c, G, hFE, hG_eq, hc_sum, hG_bd, _⟩ :=
    OMA.P_mo_393960.build_disjoint_sum hbump N hN_pos p hp_fin rBall hrBall_pos U
      hU_tail hU_disj N le_rfl
  have hG_norm : ‖G‖ ≤ 3 := by
    refine (ContinuousMap.norm_le G (by norm_num)).mpr (fun z => ?_)
    have hbd := hG_bd z
    have hdiv : (N : ℝ) / (2 * (N : ℝ)) = 1 / 2 := by field_simp [hN_real_pos.ne']
    linarith
  have hsid := hSidon F hFE c
  rw [← hG_eq] at hsid
  have hbound : (N : ℝ) / 2 ≤ 3 * C₀ := by
    calc
      (N : ℝ) / 2 ≤ ∑ k ∈ F, ‖c k‖ := hc_sum
      _ ≤ C₀ * ‖G‖ := hsid
      _ ≤ C₀ * 3 := mul_le_mul_of_nonneg_left hG_norm hC₀_pos.le
      _ = 3 * C₀ := by ring
  linarith
