import OMAStatements.S_mo_78205
import Mathlib

namespace OMA.S_mo_78205.Pf

open OMA.S_mo_78205

theorem key {n : ℕ} (x a c : Fin n → ℝ) (i : Fin n) :
    (∑ j, a j * (axis x i j - c j) ^ 2) =
      a i * x i ^ 2 - 2 * a i * c i * x i + ∑ j, a j * c j ^ 2 := by
  have h : ∀ j, a j * (axis x i j - c j) ^ 2 =
      a j * c j ^ 2 + (if j = i then a i * x i ^ 2 - 2 * a i * c i * x i else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [axis]; ring
    · simp [axis, hj]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end OMA.S_mo_78205.Pf

open OMA.S_mo_78205 OMA.S_mo_78205.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha, fun i => ⟨(h i).1, ?_, ?_⟩⟩
    · have h1 := (h i).2.1
      rw [key] at h1
      linarith
    · intro j
      linear_combination (h i).2.2 j
  · rintro ⟨a, b, t, s, ha, h⟩
    have hne : ∀ j, a j ≠ 0 := fun j => (ha j).ne'
    set c : Fin (n + 1) → ℝ := fun j => -(b j / a j) with hc
    have hnorm : ∀ i j, a j * (axis x i j - c j) = t i * u i j := by
      intro i j
      rw [← (h i).2.2 j, hc]
      have hj := hne j
      field_simp
      ring
    have hsum : ∀ i, (∑ j, a j * (axis x i j - c j) ^ 2) = s + ∑ j, b j ^ 2 / a j := by
      intro i
      rw [key, ← (h i).2.1]
      have : ∀ j, a j * c j ^ 2 = b j ^ 2 / a j := by
        intro j; rw [hc]; have hj := hne j; field_simp
      rw [Finset.sum_congr rfl (fun j _ => this j)]
      have : a i * c i = - b i := by rw [hc]; have hi := hne i; field_simp
      linear_combination (-2 * x i) * this
    refine ⟨a, c, t, s + ∑ j, b j ^ 2 / a j, ?_, ha, fun i => ⟨(h i).1, hsum i, hnorm i⟩⟩
    by_contra hle
    push Not at hle
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ a j * (axis x 0 j - c j) ^ 2 :=
      fun j _ => mul_nonneg (ha j).le (sq_nonneg _)
    have h0 : (∑ j, a j * (axis x 0 j - c j) ^ 2) = 0 :=
      le_antisymm (by rw [hsum 0]; exact hle) (Finset.sum_nonneg hnn)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have hu0 : ∀ j, u 0 j = 0 := by
      intro j
      have hj := h0 j (Finset.mem_univ j)
      have hsq : (axis x 0 j - c j) = 0 := by
        rcases mul_eq_zero.mp hj with h' | h'
        · exact absurd h' (hne j)
        · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
      have := hnorm 0 j
      rw [hsq, mul_zero] at this
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' (h 0).1.ne'
      · exact h'
    have := hu 0
    simp [hu0] at this
