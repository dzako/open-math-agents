import OMAStatements.S_mo_186083
import Mathlib

namespace P186083
open OMA.S_mo_186083 MeasureTheory

noncomputable def T (t : ℝ) : ℝ := max 0 (1 - |t|)
noncomputable def h (x : ℝ) : ℝ := max 0 (min 1 (min (x - 9) (21 - x)))

theorem T_cont : Continuous T := continuous_const.max (continuous_const.sub continuous_abs)
theorem h_cont : Continuous h :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id)))
theorem T_nonneg (t : ℝ) : 0 ≤ T t := le_max_left _ _
theorem T_zero_of (t : ℝ) (ht : 1 ≤ |t|) : T t = 0 := max_eq_left (by linarith)
theorem T_lt_one (t : ℝ) (ht : t ≠ 0) : T t < 1 :=
  max_lt (by norm_num) (by linarith [abs_pos.2 ht])
theorem T_zero : T 0 = 1 := by simp [T]
theorem h_nonneg (x : ℝ) : 0 ≤ h x := le_max_left _ _
theorem h_le_one (x : ℝ) : h x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem h_eq_one (x : ℝ) (hx : 10 ≤ x) (hx' : x ≤ 20) : h x = 1 := by
  unfold h
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
theorem h_zero (x : ℝ) (hx : x ≤ 9) : h x = 0 := by
  unfold h
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))

theorem s_cs (δ : ℝ) (hδ : 0 < δ) : HasCompactSupport (fun t => 2 * T (t / δ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ)) (fun t ht => ?_)
  have : δ < |t| := by
    by_contra hc
    push Not at hc
    exact ht (abs_le.1 hc)
  rw [T_zero_of _ (by rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]; linarith), mul_zero]

end P186083

open OMA.S_mo_186083 MeasureTheory P186083 in
theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hφnn hφsupp hφint
  have hφc : Continuous φ := hφ.continuous
  have hcs : HasCompactSupport φ := HasCompactSupport.intro isCompact_Icc hφsupp
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hcs
  have hM : ∀ y, φ y ≤ C := fun y => (le_abs_self _).trans (by simpa using hC y)
  have hM0 : 0 ≤ C := (hφnn 0).trans (hM 0)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ t, T t := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg T_nonneg
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * ((C + 1) * (I + 1))) := ⟨_, rfl⟩
  have hQ : 0 < (C + 1) * (I + 1) := by positivity
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have h2δ : 2 * δ * ((C + 1) * (I + 1)) = 1 := by
    rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 2 := by nlinarith
  let f : ℝ → ℝ := fun x => h x + 2 * T (x / δ)
  have hfc : Continuous f :=
    h_cont.add (continuous_const.mul (T_cont.comp (continuous_id.div_const δ)))
  have hplat : ∀ x, 11 ≤ x → x ≤ 19 → mollify φ f x = 1 := by
    intro x hx1 hx2
    unfold mollify
    refine Eq.trans ?_ hφint
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    show φ y * (h (x - y) + 2 * T ((x - y) / δ)) = φ y
    have hT : T ((x - y) / δ) = 0 := by
      apply T_zero_of
      rw [abs_of_pos (div_pos (by linarith [hy.2]) hδpos), le_div_iff₀ hδpos]
      linarith [hy.2]
    rw [h_eq_one _ (by linarith [hy.2]) (by linarith [hy.1]), hT]
    ring
  have hint1 : ∀ x, IntervalIntegrable (fun y => φ y * f (x - y)) volume (-1) 1 := fun x =>
    (hφc.mul (hfc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hbound : ∀ x, mollify φ f x ≤ 1 := by
    intro x
    unfold mollify
    by_cases hx : 4 ≤ |x|
    · calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y) ≤ ∫ y in (-1 : ℝ)..1, φ y := by
            apply intervalIntegral.integral_mono_on (by norm_num) (hint1 x)
              (hφc.intervalIntegrable _ _)
            intro y hy
            have hy' : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
            have hxy : 3 ≤ |x - y| := by
              have := abs_sub_abs_le_abs_sub x y
              linarith
            have hT : T ((x - y) / δ) = 0 :=
              T_zero_of _ (by rw [abs_div, abs_of_pos hδpos, le_div_iff₀ hδpos]; linarith)
            show φ y * (h (x - y) + 2 * T ((x - y) / δ)) ≤ φ y
            rw [hT, mul_zero, add_zero]
            exact mul_le_of_le_one_right (hφnn y) (h_le_one _)
        _ = 1 := hφint
    · push Not at hx
      have hx' := abs_lt.1 hx
      have hs : ∀ y ∈ Set.Icc (-1 : ℝ) 1, φ y * f (x - y) ≤ C * (2 * T ((x - y) / δ)) := by
        intro y hy
        have h0 : h (x - y) = 0 := h_zero _ (by linarith [hy.1])
        show φ y * (h (x - y) + 2 * T ((x - y) / δ)) ≤ C * (2 * T ((x - y) / δ))
        rw [h0, zero_add]
        exact mul_le_mul_of_nonneg_right (hM y) (by linarith [T_nonneg ((x - y) / δ)])
      have hscont : Continuous (fun t => 2 * T (t / δ)) :=
        continuous_const.mul (T_cont.comp (continuous_id.div_const δ))
      have hsint : Integrable (fun t => 2 * T (t / δ)) :=
        hscont.integrable_of_hasCompactSupport (s_cs δ hδpos)
      have hsub := intervalIntegral.integral_comp_sub_left (fun t => 2 * T (t / δ)) x
        (a := -1) (b := 1)
      simp only [sub_neg_eq_add] at hsub
      calc ∫ y in (-1 : ℝ)..1, φ y * f (x - y)
            ≤ ∫ y in (-1 : ℝ)..1, C * (2 * T ((x - y) / δ)) :=
            intervalIntegral.integral_mono_on (by norm_num) (hint1 x)
              ((continuous_const.mul (hscont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _) hs
        _ = C * ∫ y in (-1 : ℝ)..1, 2 * T ((x - y) / δ) := intervalIntegral.integral_const_mul _ _
        _ = C * ∫ t in (x - 1)..(x + 1), 2 * T (t / δ) := by rw [hsub]
        _ ≤ C * ∫ t, 2 * T (t / δ) := by
            apply mul_le_mul_of_nonneg_left _ hM0
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral hsint
              (Filter.Eventually.of_forall fun t => by show (0:ℝ) ≤ 2 * T (t / δ); linarith [T_nonneg (t / δ)])
        _ = C * (2 * (δ * I)) := by
            rw [integral_const_mul, MeasureTheory.Measure.integral_comp_div (fun t => T t) δ,
              abs_of_pos hδpos, smul_eq_mul, hI]
        _ ≤ 1 := by nlinarith [mul_nonneg hM0 hI0, mul_nonneg hδpos.le (by linarith : (0:ℝ) ≤ C + I + 1)]
  refine ⟨f, hfc, fun x => add_nonneg (h_nonneg x) (by linarith [T_nonneg (x / δ)]), ?_,
    15, 16, by norm_num, ?_, ?_⟩
  · intro x hx
    have hf0 : f 0 = 2 := by
      show h 0 + 2 * T (0 / δ) = 2
      rw [h_zero 0 (by norm_num), zero_div, T_zero]
      ring
    rw [hf0]
    show h x + 2 * T (x / δ) < 2
    by_cases hx9 : |x| < 9
    · rw [h_zero x (by linarith [(abs_lt.1 hx9).2])]
      have := T_lt_one (x / δ) (div_ne_zero hx hδpos.ne')
      linarith
    · push Not at hx9
      rw [T_zero_of _ (by rw [abs_div, abs_of_pos hδpos, le_div_iff₀ hδpos]; linarith)]
      linarith [h_le_one x]
  · intro x
    rw [hplat 15 (by norm_num) (by norm_num)]
    exact hbound x
  · intro x
    rw [hplat 16 (by norm_num) (by norm_num)]
    exact hbound x
