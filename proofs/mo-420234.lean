import OMAStatements.S_mo_420234
import Mathlib

namespace OMA.H420234
open OMA.S_mo_420234 Filter MeasureTheory
open scoped Topology

lemma taylor (u h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1) :
    |Real.sin (u + h) - Real.sin u - h * Real.cos u| ≤ h ^ 2 := by
  rw [Real.sin_add]
  have c1 := Real.one_sub_sq_div_two_le_cos (x := h)
  have c2 := Real.cos_le_one h
  have s1 := Real.sin_le h0.le
  have s2 := Real.sin_gt_sub_cube h0
  have a1 := Real.abs_sin_le_one u
  have a2 := Real.abs_cos_le_one u
  have h3 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have e : Real.sin u * Real.cos h + Real.cos u * Real.sin h - Real.sin u - h * Real.cos u
      = Real.sin u * (Real.cos h - 1) + Real.cos u * (Real.sin h - h) := by ring
  rw [e]
  calc _ ≤ |Real.sin u * (Real.cos h - 1)| + |Real.cos u * (Real.sin h - h)| := abs_add_le _ _
    _ = |Real.sin u| * |Real.cos h - 1| + |Real.cos u| * |Real.sin h - h| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (h ^ 2 / 2) + 1 * (h ^ 2 / 2) := by
        gcongr
        · rw [abs_le]; constructor <;> nlinarith
        · rw [abs_le]; constructor <;> nlinarith
    _ = h ^ 2 := by ring

noncomputable def fs (n : ℕ) : Tests :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.sin (n * x) / n) (by fun_prop)
    (1 / |(n : ℝ)|) (fun x => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))

noncomputable def gc (n : ℕ) : Tests :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (n * x)) (by fun_prop) 1
    (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma gen (n : ℕ) (hn : 1 ≤ n) : IsGeneratorValue translation (fs n) (gc n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  unfold IsGeneratorValue
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / n) (ε / (2 * n)), by positivity, fun t ht htd => ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
  have ht1 : t < 1 / n := lt_of_lt_of_le htd (min_le_left _ _)
  have ht2 : t < ε / (2 * n) := lt_of_lt_of_le htd (min_le_right _ _)
  have hnt1 : n * t ≤ 1 := by
    rw [lt_div_iff₀ hnpos] at ht1; linarith
  have hdist : dist (t⁻¹ • (translation t (fs n) - fs n)) (gc n) ≤ n * t := by
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    simp only [BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, translation, fs, gc,
      BoundedContinuousFunction.mkOfBound_coe, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      ContinuousMap.coe_mk, Real.dist_eq]
    have hT := taylor (n * x) (n * t) (by positivity) hnt1
    have e : t⁻¹ * (Real.sin (n * (x + t)) / n - Real.sin (n * x) / n) - Real.cos (n * x)
        = (Real.sin (n * x + n * t) - Real.sin (n * x) - n * t * Real.cos (n * x)) / (n * t) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < n * t), div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ (n : ℝ) * t := hdist
    _ < n * (ε / (2 * n)) := by gcongr
    _ = ε / 2 := by field_simp
    _ ≤ ε := by linarith

theorem X : type_of% @OMA.S_mo_420234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ P D A hA μ
    refine ⟨μ.toLinearMap.comp A, fun f => rfl, fun f => ?_, fun f => ?_⟩
    · have := (μ.continuous.tendsto (A f)).comp (hA f)
      refine this.congr (fun t => ?_)
      simp only [Function.comp, map_smul, map_sub, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply]
      calc ‖μ (A f)‖ ≤ ‖μ‖ * ‖A f‖ := μ.le_opNorm _
        _ ≤ ‖μ‖ * (‖(f : E)‖ + ‖A f‖) := by
          gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
  · intro f g h
    have := ((continuous_apply (0 : ℝ) |>.comp BoundedContinuousFunction.continuous_coe).tendsto g).comp h
    refine this.congr (fun t => ?_)
    simp only [Function.comp, BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, translation, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk, zero_add, integral_dirac]
    rw [div_eq_inv_mul]
  · rintro ⟨νp, νm, _, _, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (νp.real Set.univ + νm.real Set.univ + 1)
    have hp := νp.real Set.univ
    have h1 : (1 : ℝ) ≤ n := by
      have : 0 ≤ νp.real Set.univ + νm.real Set.univ := by positivity
      linarith
    have hnpos : (0 : ℝ) < n := by linarith
    have key := h (fs n) (gc n) (gen n (by exact_mod_cast h1))
    have hg0 : gc n 0 = 1 := by simp [gc]
    rw [hg0] at key
    have hb : ∀ x, ‖fs n x‖ ≤ 1 / n := by
      intro x
      simp only [fs, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs, abs_div,
        abs_of_pos hnpos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hnpos.le
    have b1 := norm_integral_le_of_norm_le_const (μ := νp) (Filter.Eventually.of_forall hb)
    have b2 := norm_integral_le_of_norm_le_const (μ := νm) (Filter.Eventually.of_forall hb)
    rw [Real.norm_eq_abs] at b1 b2
    have : (1 : ℝ) ≤ 1 / n * νp.real Set.univ + 1 / n * νm.real Set.univ := by
      linarith [le_abs_self (∫ x, fs n x ∂νp), neg_abs_le (∫ x, fs n x ∂νm)]
    rw [← mul_add, div_mul_eq_mul_div, one_mul, le_div_iff₀ hnpos] at this
    linarith
end OMA.H420234

theorem OMA.solution : type_of% @OMA.S_mo_420234.main := OMA.H420234.X
