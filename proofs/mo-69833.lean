import OMAStatements.S_mo_69833
import Mathlib

open Finset in
theorem sn_prod_aux {ι : Type*} (s : Finset ι) (q a : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, q i * (1 + a i) ≤ 1) :
    (∏ i ∈ s, q i) * (1 + ∑ i ∈ s, a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hP : 0 ≤ ∏ i ∈ s, q i := Finset.prod_nonneg (fun i _ => hq i)
    have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
    have h1 := h j
    have h0 := hq j
    have h2 := ha j
    have : q j * (∏ i ∈ s, q i) * (1 + (a j + ∑ i ∈ s, a i)) ≤
        (q j * (1 + a j)) * ((∏ i ∈ s, q i) * (1 + ∑ i ∈ s, a i)) := by
      have : 0 ≤ q j * (∏ i ∈ s, q i) * (a j * ∑ i ∈ s, a i) := by positivity
      nlinarith
    calc _ ≤ _ := this
      _ ≤ 1 * 1 := by
        apply mul_le_mul h1 ih (by positivity) (by norm_num)
      _ = 1 := by norm_num

theorem sn_sinc (y : ℝ) : Real.sinc y ^ 2 * (1 + y ^ 2 / 10) ≤ 1 := by
  by_cases hy : y = 0
  · subst hy; simp [Real.sinc_zero]
  rw [Real.sinc_of_ne_zero hy, div_pow]
  have hy2 : 0 < y ^ 2 := by positivity
  have key : Real.sin y ^ 2 * (1 + y ^ 2 / 10) ≤ y ^ 2 := by
    by_cases hc : y ^ 2 ≤ 2
    · have hcos := Real.one_sub_sq_div_two_le_cos (x := y)
      have h0 : 0 ≤ 1 - y ^ 2 / 2 := by linarith
      have hsq : (1 - y ^ 2 / 2) ^ 2 ≤ Real.cos y ^ 2 := by nlinarith
      have := Real.sin_sq_add_cos_sq y
      have hs : Real.sin y ^ 2 ≤ y ^ 2 - y ^ 4 / 4 := by nlinarith
      have hpos : 0 ≤ 1 + y ^ 2 / 10 := by positivity
      calc Real.sin y ^ 2 * (1 + y ^ 2 / 10) ≤ (y ^ 2 - y ^ 4 / 4) * (1 + y ^ 2 / 10) :=
            mul_le_mul_of_nonneg_right hs hpos
        _ ≤ y ^ 2 := by nlinarith [pow_pos hy2 2, pow_pos hy2 3]
    · push_neg at hc
      have := Real.sin_sq_le_one y
      nlinarith
  rw [div_mul_eq_mul_div, div_le_one hy2]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_69833.main := by
  refine ⟨2, fun n ξ => ?_⟩
  unfold OMA.S_mo_69833.m
  set S := ∑ i, ξ i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set P := ∏ i, Real.sinc (Real.pi * ξ i) with hP
  have hprod : (∏ i, Real.sinc (Real.pi * ξ i) ^ 2) * (1 + Real.pi ^ 2 / 10 * S) ≤ 1 := by
    have := sn_prod_aux (Finset.univ : Finset (Fin n)) (fun i => Real.sinc (Real.pi * ξ i) ^ 2)
      (fun i => (Real.pi * ξ i) ^ 2 / 10) (fun i => by positivity) (fun i => by positivity)
      (fun i => sn_sinc _)
    have e : ∑ i, (Real.pi * ξ i) ^ 2 / 10 = Real.pi ^ 2 / 10 * S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simpa [e] using this
  have hP2 : P ^ 2 = ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 := by
    rw [hP, ← Finset.prod_pow]
  have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hm2 : (Real.sqrt S * P) ^ 2 = S * P ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS0]
  have hP20 : 0 ≤ P ^ 2 := sq_nonneg _
  have hfin : (Real.sqrt S * P) ^ 2 ≤ 2 ^ 2 := by
    rw [hm2]
    rw [hP2] at *
    set Q := ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 with hQ
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg (fun i _ => sq_nonneg _)
    have : S * Q * (1 + Real.pi ^ 2 / 10 * S) ≤ S := by
      calc _ = S * (Q * (1 + Real.pi ^ 2 / 10 * S)) := by ring
        _ ≤ S * 1 := mul_le_mul_of_nonneg_left hprod hS0
        _ = S := by ring
    nlinarith [mul_nonneg hS0 hQ0, mul_nonneg (mul_nonneg hS0 hQ0) hS0]
  exact abs_le_of_sq_le_sq' hfin (by norm_num) |>.2 |> fun h => by
    simpa [abs_le] using (abs_le.mpr ⟨(abs_le_of_sq_le_sq' hfin (by norm_num)).1, h⟩)
