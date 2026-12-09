import OMAStatements.S_arxiv_2402_10657
import Mathlib

namespace A240210657P

open MeasureTheory Set OMA.S_arxiv_2402_10657

theorem bound (ρ : ℝ → ℝ) (hρ : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ))) (σ : ℝ)
    (hσ : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
    0 ≤ enclosedMass ρ r ∧ enclosedMass ρ r ≤ totalMass ρ ∧
      3 * enclosedMass ρ r ≤ 4 * Real.pi * σ * r ^ 3 := by
  have hii : IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr (hInt.mono_set Ioc_subset_Ioi_self)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold enclosedMass
    have := intervalIntegral.integral_nonneg (μ := volume) hr.le
      (fun t ht => mul_nonneg (sq_nonneg t) (hρ t ht.1))
    positivity
  · unfold enclosedMass totalMass
    have : (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * ρ t := by
      rw [intervalIntegral.integral_of_le hr.le]
      apply setIntegral_mono_set hInt
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun t ht => mul_nonneg (sq_nonneg t) (hρ t (le_of_lt ht)))
      · exact Ioc_subset_Ioi_self.eventuallyLE
    nlinarith
  · unfold enclosedMass
    have h1 : (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) ≤ ∫ t in (0 : ℝ)..r, t ^ 2 * σ := by
      apply intervalIntegral.integral_mono_on hr.le hii
      · exact (continuous_pow 2 |>.mul continuous_const).intervalIntegrable _ _
      · intro t ht
        exact mul_le_mul_of_nonneg_left (hσ t ht.1) (sq_nonneg t)
    have h2 : (∫ t in (0 : ℝ)..r, t ^ 2 * σ) = r ^ 3 / 3 * σ := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
    rw [h2] at h1
    nlinarith

theorem cube_root_le (x c : ℝ) (hx : 0 ≤ x) (h : x ^ 3 ≤ c) : x ≤ c ^ ((1 : ℝ) / 3) := by
  have e : (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e]
  calc x = (x ^ 3) ^ (((3 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ c ^ (((3 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

end A240210657P

open MeasureTheory Set OMA.S_arxiv_2402_10657 A240210657P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hMdef : M = totalMass ρ := rfl
  have hσMdef : σM = 3 / (32 * Real.pi * M ^ 2) := rfl
  clear_value M σM
  rw [← hMdef] at hMass
  have hpi : 0 < Real.pi := Real.pi_pos
  have hσM0 : 0 < σM := by rw [hσMdef]; positivity
  have hratio : ∀ σ : ℝ, σ / σM = 32 * Real.pi * σ * M ^ 2 / 3 := by
    intro σ
    rw [hσMdef]
    field_simp
  have key : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 < r →
      0 ≤ 2 * enclosedMass ρ r / r ∧ (2 * enclosedMass ρ r / r) ^ 3 ≤ σ / σM := by
    intro σ hσ r hr
    obtain ⟨h0, hM, hb⟩ := bound ρ hρ hInt σ hσ r hr
    rw [← hMdef] at hM
    set m := enclosedMass ρ r
    refine ⟨by positivity, ?_⟩
    rw [hratio, div_pow, div_le_iff₀ (by positivity)]
    have hmm : m * m ≤ M * M := mul_le_mul hM hM h0 (h0.trans hM)
    have hmmm : m * m * m ≤ M * M * m := mul_le_mul_of_nonneg_right hmm h0
    have hM2 : M * M * (3 * m) ≤ M * M * (4 * Real.pi * σ * r ^ 3) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ _ r hr
    obtain ⟨h0, h3⟩ := key σ hσ r hr
    exact cube_root_le _ _ h0 h3
  · intro σ hσ hlt r hr
    obtain ⟨h0, h3⟩ := key σ hσ r hr
    refine ⟨cube_root_le _ _ h0 h3, ?_⟩
    have hσ0 : 0 ≤ σ := (hρ 0 le_rfl).trans (hσ 0 le_rfl)
    apply Real.rpow_lt_one (div_nonneg hσ0 hσM0.le) ((div_lt_one hσM0).mpr hlt) (by norm_num)
  · intro hσ r hr heq
    obtain ⟨h0, hM, hb⟩ := bound ρ hρ hInt σM hσ r hr
    rw [← hMdef] at hM
    set m := enclosedMass ρ r
    have hm : m = r / 2 := by
      field_simp at heq
      linarith
    rw [hm] at hM hb
    rw [hσMdef] at hb
    have hb' : 3 * (r / 2) * (32 * Real.pi * M ^ 2) ≤ 4 * Real.pi * 3 * r ^ 3 := by
      have := hb
      rw [show 4 * Real.pi * (3 / (32 * Real.pi * M ^ 2)) * r ^ 3 =
        4 * Real.pi * 3 * r ^ 3 / (32 * Real.pi * M ^ 2) by ring] at this
      rwa [le_div_iff₀ (by positivity)] at this
    have hr2' : (12 * Real.pi * r) * (4 * M ^ 2) ≤ (12 * Real.pi * r) * r ^ 2 := by
      have e1 : 3 * (r / 2) * (32 * Real.pi * M ^ 2) = (12 * Real.pi * r) * (4 * M ^ 2) := by ring
      have e2 : 4 * Real.pi * 3 * r ^ 3 = (12 * Real.pi * r) * r ^ 2 := by ring
      rw [e1, e2] at hb'
      exact hb'
    have hr2 : 4 * M ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_left hr2' (by positivity)
    nlinarith
