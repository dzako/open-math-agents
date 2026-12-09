import OMAStatements.S_mo_358978
import Mathlib

namespace OMA.Aux358978

lemma refl' (M : Type) [MetricSpace M] : OMA.S_mo_358978.Rel M M := by
  refine ⟨id, 1, 0, 0, le_refl _, le_refl _, le_refl _, ?_, ?_⟩
  · intro x y
    simp
  · intro z
    exact ⟨z, by simp⟩

lemma symm' (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂] (h : OMA.S_mo_358978.Rel M₁ M₂) : OMA.S_mo_358978.Rel M₂ M₁ := by
  obtain ⟨φ, A, B, C, hA, hB, hC, hφ, hsurj⟩ := h
  choose ψ hψ using hsurj
  have hApos : 0 < A := by linarith
  have hA2 : 0 ≤ A * A - 1 := by nlinarith
  refine ⟨ψ, A, A * (2 * C + B), A * (B + C), hA, by positivity, by positivity, ?_, ?_⟩
  · intro z w
    have h1 := hφ (ψ z) (ψ w)
    have hz := hψ z
    have hw := hψ w
    have t1 : dist (φ (ψ z)) (φ (ψ w)) ≤ dist z w + 2 * C := by
      have h := dist_triangle4 (φ (ψ z)) z w (φ (ψ w))
      rw [dist_comm (φ (ψ z)) z] at h
      linarith
    have t2 : dist z w ≤ dist (φ (ψ z)) (φ (ψ w)) + 2 * C := by
      have h := dist_triangle4 z (φ (ψ z)) (φ (ψ w)) w
      rw [dist_comm (φ (ψ w)) w] at h
      linarith
    have hd : 0 ≤ dist (ψ z) (ψ w) := dist_nonneg
    constructor
    · have hD : dist z w ≤ A * dist (ψ z) (ψ w) + (B + 2 * C) := by linarith [h1.2]
      have h3 : 1 / A * dist z w ≤ 1 / A * (A * dist (ψ z) (ψ w) + (B + 2 * C)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      have e : 1 / A * (A * dist (ψ z) (ψ w) + (B + 2 * C))
          = dist (ψ z) (ψ w) + (B + 2 * C) / A := by
        field_simp
      have h4 : (B + 2 * C) / A ≤ A * (2 * C + B) := by
        rw [div_le_iff₀ hApos]
        nlinarith [mul_nonneg hA2 (show 0 ≤ B + 2 * C by linarith)]
      linarith
    · have h3 : 1 / A * dist (ψ z) (ψ w) ≤ dist z w + 2 * C + B := by linarith [h1.1]
      rw [one_div, inv_mul_le_iff₀ hApos] at h3
      linarith
  · intro x
    refine ⟨φ x, ?_⟩
    have h1 := (hφ x (ψ (φ x))).1
    have h2 := hψ (φ x)
    have h3 : 1 / A * dist x (ψ (φ x)) ≤ B + C := by linarith
    rw [one_div, inv_mul_le_iff₀ hApos] at h3
    exact h3

lemma trans' (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃]
    (h12 : OMA.S_mo_358978.Rel M₁ M₂) (h23 : OMA.S_mo_358978.Rel M₂ M₃) : OMA.S_mo_358978.Rel M₁ M₃ := by
  obtain ⟨φ, A₁, B₁, C₁, hA₁, hB₁, hC₁, hφ, hs₁⟩ := h12
  obtain ⟨ψ, A₂, B₂, C₂, hA₂, hB₂, hC₂, hψ, hs₂⟩ := h23
  have hA₁pos : 0 < A₁ := by linarith
  have hA₂pos : 0 < A₂ := by linarith
  refine ⟨fun x => ψ (φ x), A₁ * A₂, A₂ * B₁ + B₂, C₂ + A₂ * C₁ + B₂, ?_, by positivity,
    by positivity, ?_, ?_⟩
  · nlinarith
  · intro x y
    have h1 := hφ x y
    have h2 := hψ (φ x) (φ y)
    constructor
    · have k1 : 1 / A₂ * (1 / A₁ * dist x y - B₁) ≤ 1 / A₂ * dist (φ x) (φ y) :=
        mul_le_mul_of_nonneg_left h1.1 (by positivity)
      have k2 : 1 / (A₁ * A₂) * dist x y = 1 / A₂ * (1 / A₁ * dist x y) := by
        rw [one_div, one_div, one_div, mul_inv]
        ring
      have k3 : 1 / A₂ * B₁ ≤ A₂ * B₁ := by
        have h : 1 / A₂ ≤ A₂ := by
          rw [div_le_iff₀ hA₂pos]
          nlinarith
        exact mul_le_mul_of_nonneg_right h hB₁
      have k4 : 1 / A₂ * (1 / A₁ * dist x y - B₁)
          = 1 / A₂ * (1 / A₁ * dist x y) - 1 / A₂ * B₁ := by ring
      linarith [h2.1]
    · have k1 : A₂ * dist (φ x) (φ y) ≤ A₂ * (A₁ * dist x y + B₁) :=
        mul_le_mul_of_nonneg_left h1.2 hA₂pos.le
      have k2 : A₂ * (A₁ * dist x y + B₁) = A₁ * A₂ * dist x y + A₂ * B₁ := by ring
      linarith [h2.2]
  · intro z
    obtain ⟨y, hy⟩ := hs₂ z
    obtain ⟨x, hx⟩ := hs₁ y
    refine ⟨x, ?_⟩
    have h1 := (hψ y (φ x)).2
    have h2 := dist_triangle z (ψ y) (ψ (φ x))
    have h3 : A₂ * dist y (φ x) ≤ A₂ * C₁ := mul_le_mul_of_nonneg_left hx hA₂pos.le
    linarith

end OMA.Aux358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    exact OMA.Aux358978.refl' M
  · intro M₁ M₂ _ _ h
    exact OMA.Aux358978.symm' M₁ M₂ h
  · intro M₁ M₂ M₃ _ _ _ h12 h23
    exact OMA.Aux358978.trans' M₁ M₂ M₃ h12 h23
