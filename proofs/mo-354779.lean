import OMAStatements.S_mo_354779
import Mathlib

namespace OMA.S_mo_354779

theorem solution_aux : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c ha
  constructor
  · intro h u v hu hv
    have hx := h (u - v)
    have hsum : ∑ i, (if 0 ≤ (u - v) i then aPlus i else aMinus i) * ((u - v) i) ^ 2 ≤
        ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hap : 0 < aPlus i := (ha i).1
      have ham : 0 < aMinus i := (ha i).2
      have hui : 0 ≤ u i := hu i
      have hvi : 0 ≤ v i := hv i
      simp only [Pi.sub_apply]
      split_ifs with hsub
      · have h1 : (u i - v i) ^ 2 ≤ (u i) ^ 2 := by nlinarith
        have h2 : aPlus i * (u i - v i) ^ 2 ≤ aPlus i * (u i) ^ 2 := by nlinarith
        have h3 : 0 ≤ aMinus i * (v i) ^ 2 := by positivity
        linarith
      · have h1 : (u i - v i) ^ 2 ≤ (v i) ^ 2 := by nlinarith
        have h2 : aMinus i * (u i - v i) ^ 2 ≤ aMinus i * (v i) ^ 2 := by nlinarith
        have h3 : 0 ≤ aPlus i * (u i) ^ 2 := by positivity
        linarith
    linarith
  · intro h x
    let u : Fin n → ℝ := fun i => max (x i) 0
    let v : Fin n → ℝ := fun i => max (-x i) 0
    have hu : ∀ i, 0 ≤ u i := fun i => le_max_right _ _
    have hv : ∀ i, 0 ≤ v i := fun i => le_max_right _ _
    have huv : u - v = x := by
      ext i
      simp only [Pi.sub_apply, u, v]
      by_cases hxi : 0 ≤ x i
      · rw [max_eq_left hxi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hsum : ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) =
        ∑ i, (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u, v]
      split_ifs with hxi
      · rw [max_eq_left hxi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have h0 := h u v hu hv
    rw [huv, hsum] at h0
    exact h0

end OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := OMA.S_mo_354779.solution_aux
