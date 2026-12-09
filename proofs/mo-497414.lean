import OMAStatements.S_mo_497414
import Mathlib

open scoped InnerProductSpace

namespace OMA.Aux497414

theorem tangent (r a : ℝ) (hr2 : r ^ 2 = 3) (hr0 : 0 < r) (ha : 0 < a) :
    r / 2 - r / 18 * a ^ 2 ≤ 1 / a := by
  have key : 0 ≤ r * a ^ 3 - 9 * r * a + 18 := by
    have e : r * a ^ 3 - 9 * r * a + 18 = 9 * (r * a / 3 - 1) ^ 2 * (r * a / 3 + 2) := by
      linear_combination (-(r * a ^ 3) / 3) * hr2
    rw [e]
    positivity
  have ha' : a ≠ 0 := ha.ne'
  have e2 : 1 / a - (r / 2 - r / 18 * a ^ 2) = (r * a ^ 3 - 9 * r * a + 18) / (18 * a) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have h3 : 0 ≤ 1 / a - (r / 2 - r / 18 * a ^ 2) := by
    rw [e2]
    exact div_nonneg key (by positivity)
  linarith

theorem third (r : ℝ) (hr2 : r ^ 2 = 3) (hr0 : 0 < r) : 1 / r + 1 / r + 1 / r = r := by
  have hr : r ≠ 0 := hr0.ne'
  field_simp
  nlinarith [hr2]

end OMA.Aux497414

theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p₁ p₂ p₃ h1 h2 h3 h12 h13 h23
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hb : 0 < ‖p₁ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h13)
  have hc : 0 < ‖p₂ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  have ea : ‖p₁ - p₂‖ ^ 2 = 2 - 2 * ⟪p₁, p₂⟫_ℝ := by
    rw [norm_sub_sq_real, h1, h2]
    ring
  have eb : ‖p₁ - p₃‖ ^ 2 = 2 - 2 * ⟪p₁, p₃⟫_ℝ := by
    rw [norm_sub_sq_real, h1, h3]
    ring
  have ec : ‖p₂ - p₃‖ ^ 2 = 2 - 2 * ⟪p₂, p₃⟫_ℝ := by
    rw [norm_sub_sq_real, h2, h3]
    ring
  have eN : ‖p₁ + p₂ + p₃‖ ^ 2 = 3 + 2 * (⟪p₁, p₂⟫_ℝ + ⟪p₁, p₃⟫_ℝ + ⟪p₂, p₃⟫_ℝ) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, h1, h2, h3]
    ring
  have ta := OMA.Aux497414.tangent (Real.sqrt 3) ‖p₁ - p₂‖ hr2 hr0 ha
  have tb := OMA.Aux497414.tangent (Real.sqrt 3) ‖p₁ - p₃‖ hr2 hr0 hb
  have tc := OMA.Aux497414.tangent (Real.sqrt 3) ‖p₂ - p₃‖ hr2 hr0 hc
  have hsum : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 = 9 - ‖p₁ + p₂ + p₃‖ ^ 2 := by
    rw [ea, eb, ec, eN]
    ring
  have hlow : Real.sqrt 3 + Real.sqrt 3 / 18 * ‖p₁ + p₂ + p₃‖ ^ 2
      ≤ 1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ := by
    have h5 : Real.sqrt 3 / 18 * (‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2)
        = Real.sqrt 3 / 18 * (9 - ‖p₁ + p₂ + p₃‖ ^ 2) := by rw [hsum]
    linarith
  have hNn : 0 ≤ Real.sqrt 3 / 18 * ‖p₁ + p₂ + p₃‖ ^ 2 := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · intro heq
    have h0' : ‖p₁ + p₂ + p₃‖ ^ 2 ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < ‖p₁ + p₂ + p₃‖ ^ 2 := not_le.mp hpos
      have h6 : 0 < Real.sqrt 3 / 18 * ‖p₁ + p₂ + p₃‖ ^ 2 := mul_pos (by positivity) hpos'
      linarith
    have h7 : ‖p₁ + p₂ + p₃‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h0' (sq_nonneg _))
    exact norm_eq_zero.mp h7
  · intro hzero
    have e3 : p₃ = -(p₁ + p₂) := by
      rw [eq_neg_iff_add_eq_zero, ← hzero]
      abel
    have e2 : p₂ = -(p₁ + p₃) := by
      rw [eq_neg_iff_add_eq_zero, ← hzero]
      abel
    have e1 : p₁ = -(p₂ + p₃) := by
      rw [eq_neg_iff_add_eq_zero, ← hzero]
      abel
    have n12 : ‖p₁ + p₂‖ = 1 := by
      have h8 := congrArg norm e3
      rw [norm_neg, h3] at h8
      exact h8.symm
    have n13 : ‖p₁ + p₃‖ = 1 := by
      have h8 := congrArg norm e2
      rw [norm_neg, h2] at h8
      exact h8.symm
    have n23 : ‖p₂ + p₃‖ = 1 := by
      have h8 := congrArg norm e1
      rw [norm_neg, h1] at h8
      exact h8.symm
    have s12 : ⟪p₁, p₂⟫_ℝ = -1 / 2 := by
      have h9 := norm_add_sq_real p₁ p₂
      rw [n12, h1, h2] at h9
      linarith
    have s13 : ⟪p₁, p₃⟫_ℝ = -1 / 2 := by
      have h9 := norm_add_sq_real p₁ p₃
      rw [n13, h1, h3] at h9
      linarith
    have s23 : ⟪p₂, p₃⟫_ℝ = -1 / 2 := by
      have h9 := norm_add_sq_real p₂ p₃
      rw [n23, h2, h3] at h9
      linarith
    have ha3 : ‖p₁ - p₂‖ = Real.sqrt 3 := by
      apply (sq_eq_sq₀ ha.le hr0.le).mp
      rw [ea, s12, hr2]
      norm_num
    have hb3 : ‖p₁ - p₃‖ = Real.sqrt 3 := by
      apply (sq_eq_sq₀ hb.le hr0.le).mp
      rw [eb, s13, hr2]
      norm_num
    have hc3 : ‖p₂ - p₃‖ = Real.sqrt 3 := by
      apply (sq_eq_sq₀ hc.le hr0.le).mp
      rw [ec, s23, hr2]
      norm_num
    rw [ha3, hb3, hc3]
    exact OMA.Aux497414.third (Real.sqrt 3) hr2 hr0
