import OMAStatements.S_mo_417593
import Mathlib

open MeasureTheory OMA.S_mo_417593

namespace OMA.P417593

noncomputable def F (x : ℝ) : ℝ := Real.log (1 + |x|)

lemma F_cont : Continuous F := by
  unfold F
  exact Continuous.log (continuous_const.add continuous_abs) (fun x => by positivity)

lemma F_nonneg (x : ℝ) : 0 ≤ F x := Real.log_nonneg (by linarith [abs_nonneg x])

lemma logdiff {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ Real.log (1 + u) - Real.log (1 + v) ∧
    Real.log (1 + u) - Real.log (1 + v) ≤ (u - v) / (1 + v) := by
  have h1 : 0 < 1 + v := by linarith
  have h2 : 0 < 1 + u := by linarith
  constructor
  · have := Real.log_le_log h1 (by linarith : 1 + v ≤ 1 + u); linarith
  · rw [← Real.log_div h2.ne' h1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have e : (1 + u) / (1 + v) - 1 = (u - v) / (1 + v) := by field_simp; ring
    linarith

lemma F_lip (x y : ℝ) : |F x - F y| ≤ |x - y| := by
  unfold F
  have key : ∀ u v : ℝ, 0 ≤ v → v ≤ u → |Real.log (1 + u) - Real.log (1 + v)| ≤ u - v := by
    intro u v hv hvu
    obtain ⟨h0, h1⟩ := logdiff hv hvu
    rw [abs_of_nonneg h0]
    have : (u - v) / (1 + v) ≤ u - v := div_le_self (by linarith) (by linarith)
    linarith
  have h1 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
  have h2 : |y| - |x| ≤ |x - y| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y x
  rcases le_total |y| |x| with h | h
  · have := key |x| |y| (abs_nonneg _) h
    linarith
  · have := key |y| |x| (abs_nonneg _) h
    rw [abs_sub_comm] at this
    linarith

lemma osc_le (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b) (c : ℝ) :
    meanOsc f a b ≤ 2 * ((b - a)⁻¹ * ∫ y in a..b, |f y - c|) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hfc : Continuous (fun y => |f y - c|) := continuous_abs.comp (hf.sub continuous_const)
  have h1 : (b - a) * |c - OMA.S_mo_417593.average f a b| ≤ ∫ y in a..b, |f y - c| := by
    have e : (b - a) * (c - OMA.S_mo_417593.average f a b) = ∫ y in a..b, (c - f y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul]
      unfold OMA.S_mo_417593.average; field_simp
    calc (b - a) * |c - OMA.S_mo_417593.average f a b| = |(b - a) * (c - OMA.S_mo_417593.average f a b)| := by
          rw [abs_mul, abs_of_pos hL]
      _ = |∫ y in a..b, (c - f y)| := by rw [e]
      _ ≤ ∫ y in a..b, |c - f y| := intervalIntegral.abs_integral_le_integral_abs hab.le
      _ = ∫ y in a..b, |f y - c| := by congr 1; ext y; exact abs_sub_comm _ _
  have h2 : ∫ y in a..b, |f y - OMA.S_mo_417593.average f a b| ≤
      ∫ y in a..b, (|f y - c| + |c - OMA.S_mo_417593.average f a b|) := by
    apply intervalIntegral.integral_mono_on hab.le
    · exact (continuous_abs.comp (hf.sub continuous_const)).intervalIntegrable a b
    · exact (hfc.add continuous_const).intervalIntegrable a b
    · intro y _
      calc |f y - OMA.S_mo_417593.average f a b| = |(f y - c) + (c - OMA.S_mo_417593.average f a b)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
  rw [intervalIntegral.integral_add (hfc.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  unfold meanOsc
  have hinv : 0 < (b - a)⁻¹ := inv_pos.mpr hL
  have : (b - a)⁻¹ * ∫ y in a..b, |f y - OMA.S_mo_417593.average f a b| ≤
      (b - a)⁻¹ * (2 * ∫ y in a..b, |f y - c|) := by
    apply mul_le_mul_of_nonneg_left _ hinv.le; linarith
  linarith

lemma osc_le_const (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b) (c K : ℝ)
    (h : ∀ y ∈ Set.Icc a b, |f y - c| ≤ K) : meanOsc f a b ≤ 2 * K := by
  have h0 := osc_le f hf hab c
  have hfc : Continuous (fun y => |f y - c|) := continuous_abs.comp (hf.sub continuous_const)
  have h2 : ∫ y in a..b, |f y - c| ≤ ∫ y in a..b, K :=
    intervalIntegral.integral_mono_on hab.le (hfc.intervalIntegrable a b)
      intervalIntegrable_const h
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hL : 0 < b - a := sub_pos.mpr hab
  have : (b - a)⁻¹ * ∫ y in a..b, |f y - c| ≤ (b - a)⁻¹ * ((b - a) * K) :=
    mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hL).le
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at this
  linarith

lemma int_logF (S : ℝ) : ∫ y in (0:ℝ)..S, Real.log (1 + y) = (1 + S) * Real.log (1 + S) - S := by
  have := intervalIntegral.integral_comp_add_left (fun x => Real.log x) (1:ℝ) (a := 0) (b := S)
  simp only [add_zero] at this
  rw [this, integral_log]
  simp
  ring

lemma int_F_sym (S : ℝ) (hS : 0 ≤ S) :
    ∫ y in -S..S, F y = 2 * ((1 + S) * Real.log (1 + S) - S) := by
  have hc := F_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0:ℝ)..S, F y = ∫ y in (0:ℝ)..S, Real.log (1 + y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hS] at hy
    simp [F, abs_of_nonneg hy.1]
  have e2 : ∫ y in -S..0, F y = ∫ y in (0:ℝ)..S, F y := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := S) F
    simp only [neg_zero] at this
    rw [← this]
    congr 1; ext y; simp [F, abs_neg]
  rw [e2, e1, int_logF S]; ring

lemma F_bmo {a b : ℝ} (hab : a < b) : meanOsc F a b ≤ 8 := by
  have hc := F_cont
  by_cases hA1 : 0 ≤ a ∧ b - a ≤ 1 + a
  · have := osc_le_const F hc hab (F a) 1 (fun y hy => by
      have hy0 : 0 ≤ y := le_trans hA1.1 hy.1
      obtain ⟨h0, h1⟩ := logdiff hA1.1 hy.1
      simp only [F, abs_of_nonneg hy0, abs_of_nonneg hA1.1]
      rw [abs_of_nonneg h0]
      have : (y - a) / (1 + a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hy.2]
      linarith)
    linarith
  by_cases hA2 : b ≤ 0 ∧ b - a ≤ 1 - b
  · have := osc_le_const F hc hab (F b) 1 (fun y hy => by
      have hyb : y ≤ b := hy.2
      obtain ⟨h0, h1⟩ := logdiff (u := -y) (v := -b) (by linarith) (by linarith)
      simp only [F, abs_of_nonpos (le_trans hyb hA2.1), abs_of_nonpos hA2.1]
      rw [abs_of_nonneg h0]
      have : (-y - -b) / (1 + -b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hy.1]
      linarith)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * (b - a) := ⟨_, rfl⟩
  have hSab : -S ≤ a ∧ b ≤ S := by
    rw [not_and, not_le] at hA1 hA2
    rcases le_or_gt 0 a with h | h
    · have := hA1 h; constructor <;> linarith
    · rcases le_or_gt b 0 with h' | h'
      · have := hA2 h'; constructor <;> linarith
      · constructor <;> linarith
  have hS0 : 0 ≤ S := by linarith
  set c := Real.log (1 + S) with hcdef
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  have hle : ∀ y ∈ Set.Icc (-S) S, F y ≤ c := fun y hy =>
    Real.log_le_log (by positivity) (by linarith [abs_le.mpr ⟨hy.1, hy.2⟩])
  have hcF : Continuous (fun y => c - F y) := continuous_const.sub hc
  have e1 : ∫ y in a..b, |F y - c| = ∫ y in a..b, (c - F y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hab.le] at hy
    have := hle y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only
    rw [abs_of_nonpos (by linarith)]; ring
  have e2 : ∫ y in a..b, (c - F y) ≤ ∫ y in -S..S, (c - F y) := by
    apply intervalIntegral.integral_mono_interval hSab.1 hab.le hSab.2
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
      intro y hy
      have := hle y ⟨hy.1.le, hy.2⟩
      simp only [Pi.zero_apply]; linarith
    · exact hcF.intervalIntegrable _ _
  have e3 : ∫ y in -S..S, (c - F y) = 2 * S * c - 2 * ((1 + S) * c - S) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, int_F_sym S hS0]
    ring
  have hI : ∫ y in a..b, |F y - c| ≤ 4 * (b - a) := by
    rw [e1]; linarith
  have h0 := osc_le F hc hab c
  have hL : 0 < b - a := sub_pos.mpr hab
  have : (b - a)⁻¹ * ∫ y in a..b, |F y - c| ≤ (b - a)⁻¹ * (4 * (b - a)) :=
    mul_le_mul_of_nonneg_left hI (inv_pos.mpr hL).le
  rw [mul_comm 4, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at this
  linarith

lemma F_vmo : IsVMO F := by
  refine ⟨⟨F_cont.locallyIntegrable, 8, fun a b h => F_bmo h⟩, ?_⟩
  intro ε hε
  refine ⟨ε / 2, by positivity, fun a b hab hlt => ?_⟩
  have := osc_le_const F F_cont hab (F a) (b - a) (fun y hy => by
    have := F_lip y a
    rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - a)] at this
    linarith [hy.2])
  linarith

lemma H_not_bmo : ¬ IsBMO (fun x => F x * F x) := by
  rintro ⟨_, C, hC⟩
  have hHc : Continuous (fun x => F x * F x) := F_cont.mul F_cont
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.exp (9 * |C| + 1) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_exp (by positivity)
  have hT0 : 0 < T := by linarith
  obtain ⟨l1, hl1d⟩ : ∃ l, l = Real.log (1 + T) := ⟨_, rfl⟩
  obtain ⟨l2, hl2d⟩ : ∃ l, l = Real.log (1 + 2 * T) := ⟨_, rfl⟩
  have hl1 : 9 * |C| + 1 ≤ l1 := by
    have : Real.log T ≤ l1 := by rw [hl1d]; exact Real.log_le_log hT0 (by linarith)
    rw [hT, Real.log_exp] at this; exact this
  have hl1n : 0 ≤ l1 := by rw [hl1d]; exact Real.log_nonneg (by linarith)
  have hd : 1 / 3 ≤ l2 - l1 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (1 + 2 * T) / (1 + T)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have : (1 + T) / (1 + 2 * T) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hl1d, hl2d]; linarith
  have hg : 2 / 3 * l1 ≤ l2 * l2 - l1 * l1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l2 - l1 - 1 / 3) (by linarith : (0:ℝ) ≤ l2 + l1)]
  set m := OMA.S_mo_417593.average (fun x => F x * F x) 0 (3 * T) with hm
  have hlow1 : ∀ y ∈ Set.Icc 0 T, F y * F y ≤ l1 * l1 := by
    intro y hy
    have : F y ≤ l1 := by
      rw [hl1d]; unfold F
      exact Real.log_le_log (by positivity) (by rw [abs_of_nonneg hy.1]; linarith [hy.2])
    exact mul_self_le_mul_self (F_nonneg y) this
  have hlow2 : ∀ y ∈ Set.Icc (2 * T) (3 * T), l2 * l2 ≤ F y * F y := by
    intro y hy
    have : l2 ≤ F y := by
      rw [hl2d]; unfold F
      exact Real.log_le_log (by positivity) (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
    exact mul_self_le_mul_self (by rw [hl2d]; exact Real.log_nonneg (by linarith)) this
  have hAc : Continuous (fun y => |F y * F y - m|) := continuous_abs.comp (hHc.sub continuous_const)
  have hii : ∀ u v : ℝ, IntervalIntegrable (fun y => |F y * F y - m|) volume u v :=
    fun u v => hAc.intervalIntegrable u v
  have split : ∫ y in (0:ℝ)..(3 * T), |F y * F y - m| =
      (∫ y in (0:ℝ)..T, |F y * F y - m|) + (∫ y in T..(2 * T), |F y * F y - m|) +
        ∫ y in (2 * T)..(3 * T), |F y * F y - m| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have n1 : 0 ≤ ∫ y in (0:ℝ)..T, |F y * F y - m| :=
    intervalIntegral.integral_nonneg hT0.le (fun _ _ => abs_nonneg _)
  have n2 : 0 ≤ ∫ y in T..(2 * T), |F y * F y - m| :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)
  have n3 : 0 ≤ ∫ y in (2 * T)..(3 * T), |F y * F y - m| :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)
  have hbig : T * ((l2 * l2 - l1 * l1) / 2) ≤ ∫ y in (0:ℝ)..(3 * T), |F y * F y - m| := by
    rw [split]
    rcases le_total m ((l1 * l1 + l2 * l2) / 2) with hm' | hm'
    · have : ∫ y in (2 * T)..(3 * T), ((l2 * l2 - l1 * l1) / 2) ≤
          ∫ y in (2 * T)..(3 * T), |F y * F y - m| := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hii _ _)
        intro y hy
        have := hlow2 y hy
        exact le_trans (by linarith) (le_abs_self _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : 3 * T - 2 * T = T := by ring
      rw [e] at this
      linarith
    · have : ∫ y in (0:ℝ)..T, ((l2 * l2 - l1 * l1) / 2) ≤
          ∫ y in (0:ℝ)..T, |F y * F y - m| := by
        apply intervalIntegral.integral_mono_on hT0.le intervalIntegrable_const (hii _ _)
        intro y hy
        have := hlow1 y hy
        exact le_trans (by linarith) (neg_le_abs _)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      linarith
  have hC0 := hC 0 (3 * T) (by linarith)
  unfold meanOsc at hC0
  rw [← hm, sub_zero] at hC0
  have h3 : (3 * T)⁻¹ * (T * ((l2 * l2 - l1 * l1) / 2)) ≤
      (3 * T)⁻¹ * ∫ y in (0:ℝ)..(3 * T), |F y * F y - m| :=
    mul_le_mul_of_nonneg_left hbig (by positivity)
  have e : (3 * T)⁻¹ * (T * ((l2 * l2 - l1 * l1) / 2)) = (l2 * l2 - l1 * l1) / 6 := by
    field_simp; ring
  rw [e] at h3
  have := le_abs_self C
  linarith

end OMA.P417593

open OMA.P417593 in
theorem OMA.solution : type_of% @OMA.S_mo_417593.main := by
  refine ⟨F, F, F_vmo, F_vmo, fun h => H_not_bmo h.1⟩
