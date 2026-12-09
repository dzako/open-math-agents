import OMAStatements.S_mo_248921
import Mathlib

/-!
# Proof of OMA.S_mo_248921.main

Proves all three bounds for an optimal decomposition `(u, v)` of a positive sequence `a : Fin n → ℝ`:
1. `0 ≤ η` by testing `w = 0` in the optimality inequality, and `η ≤ (√n - t) * y` via
   `l1 a ≤ l1 u + l1 v` and Cauchy–Schwarz `l1 v ≤ √n * l2 v`.
2. `(√n - t) * (√n * δ) ≤ η` for any common lower bound `0 ≤ δ ≤ a i` by testing the constant
   vector `w = fun _ => δ`.
3. `√n < t → x = l1 a ∧ y = 0` from `0 ≤ η ≤ (√n - t) * y ≤ 0`.
-/

open OMA.S_mo_248921
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ ha_pos ht ⟨hsum, hopt⟩
  dsimp only
  have hy_nonneg : 0 ≤ l2 v := Real.sqrt_nonneg _
  have h_zero : l1 u + t * l2 v ≤ l1 a := by
    have h0 := hopt 0
    have hl2_zero : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
    simpa [hl2_zero] using h0
  have hη_nonneg : 0 ≤ l1 a - (l1 u + t * l2 v) := sub_nonneg.mpr h_zero
  have htri : l1 a ≤ l1 u + l1 v := by
    calc
      l1 a = ∑ i, |u i + v i| := by simp [l1, ← hsum]
      _ ≤ ∑ i, (|u i| + |v i|) := Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
      _ = l1 u + l1 v := by simp [l1, Finset.sum_add_distrib]
  have hl1_le : l1 v ≤ Real.sqrt n * l2 v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => |v i|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm] at hsqrt
    exact hsqrt
  have hη_le : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by linarith
  refine ⟨⟨hη_nonneg, hη_le⟩, ?_, ?_⟩
  · intro δ hδ hδ_le
    have hw := hopt (fun _ => δ)
    have hl1_sub : l1 (a - fun _ => δ) = l1 a - (n : ℝ) * δ := by
      have ha_abs : ∀ i, |a i| = a i := fun i => abs_of_pos (ha_pos i)
      have hsub_abs : ∀ i, |a i - δ| = a i - δ := fun i => abs_of_nonneg (sub_nonneg.mpr (hδ_le i))
      simp only [l1, Pi.sub_apply, hsub_abs, ha_abs, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hl2_const : l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      simp only [l2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [hl1_sub, hl2_const] at hw
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  · intro hlt
    have hmul_nonneg : 0 ≤ (Real.sqrt n - t) * l2 v := hη_nonneg.trans hη_le
    have hdiff_neg : Real.sqrt n - t < 0 := sub_neg.mpr hlt
    have hy_nonpos : l2 v ≤ 0 := nonpos_of_mul_nonneg_right hmul_nonneg hdiff_neg
    have hy_zero : l2 v = 0 := le_antisymm hy_nonpos hy_nonneg
    rw [hy_zero] at hη_nonneg hη_le
    have hx_eq : l1 u = l1 a := by linarith
    exact ⟨hx_eq, hy_zero⟩
