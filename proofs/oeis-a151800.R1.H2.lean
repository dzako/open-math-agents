import OMAReductions.R_oeis_a151800_R1

/-!
# Proof of OEIS A151800 reduction step H2

Proves that `f(x) = x ^ (x ^ (1 / x)) - x` is monotone nondecreasing on `[4, ∞)` and
satisfies `5 < 4 ^ (4 ^ (1 / 4))`.
-/

namespace OMA.P_oeis_a151800_R1

private noncomputable def fExp (x : ℝ) : ℝ :=
  Real.exp (Real.exp (Real.log x / x) * Real.log x) - x

private lemma fExp_eq {x : ℝ} (hx : 0 < x) :
    fExp x = x ^ (x ^ (1 / x)) - x := by
  unfold fExp
  have hu : x ^ (1 / x) = Real.exp (Real.log x / x) := by
    rw [Real.rpow_def_of_pos hx, mul_one_div]
  have hp : x ^ (x ^ (1 / x)) = Real.exp (Real.exp (Real.log x / x) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx, hu, mul_comm]
  rw [hp]

private lemma hasDerivAt_fExp {x : ℝ} (hx : 0 < x) :
    HasDerivAt fExp
      (Real.exp (Real.exp (Real.log x / x) * Real.log x) *
        Real.exp (Real.log x / x) * (x + Real.log x - (Real.log x) ^ 2) / x ^ 2 - 1) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hdiv : HasDerivAt (fun y => Real.log y / y) ((1 - Real.log x) / x ^ 2) x :=
    (hlog.div (hasDerivAt_id x) hx.ne').congr_deriv (by dsimp [id]; rw [inv_mul_cancel₀ hx.ne', mul_one])
  have hu : HasDerivAt (fun y => Real.exp (Real.log y / y))
      (Real.exp (Real.log x / x) * ((1 - Real.log x) / x ^ 2)) x :=
    (Real.hasDerivAt_exp _).comp x hdiv
  have hv : HasDerivAt (fun y => Real.exp (Real.log y / y) * Real.log y)
      (Real.exp (Real.log x / x) * ((1 - Real.log x) / x ^ 2) * Real.log x +
        Real.exp (Real.log x / x) * x⁻¹) x :=
    hu.mul hlog
  have hexp : HasDerivAt (fun y => Real.exp (Real.exp (Real.log y / y) * Real.log y))
      (Real.exp (Real.exp (Real.log x / x) * Real.log x) *
        (Real.exp (Real.log x / x) * ((1 - Real.log x) / x ^ 2) * Real.log x +
          Real.exp (Real.log x / x) * x⁻¹)) x :=
    (Real.hasDerivAt_exp _).comp x hv
  refine (hexp.sub (hasDerivAt_id x)).congr_deriv ?_
  field_simp [hx.ne']
  ring

private lemma fExp_deriv_nonneg {x : ℝ} (hx : 4 ≤ x) :
    0 ≤ Real.exp (Real.exp (Real.log x / x) * Real.log x) *
      Real.exp (Real.log x / x) * (x + Real.log x - (Real.log x) ^ 2) / x ^ 2 - 1 := by
  have hx0 : 0 < x := by linarith
  set t : ℝ := Real.log x
  set u : ℝ := Real.exp (t / x)
  set v : ℝ := u * t
  have ht : 0 < t := Real.log_pos (by linarith)
  have hx_exp : Real.exp t = x := Real.exp_log hx0
  have hu_ge : 1 + t / x ≤ u := by linarith [Real.add_one_le_exp (t / x)]
  set A : ℝ := (t ^ 2 + t) / x
  have hA_nn : 0 ≤ A := by positivity
  have hA_le : A ≤ v - t + t / x := by
    have hmul : t / x * t ≤ (u - 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    have hvt : v - t = (u - 1) * t := by dsimp [v]; ring
    dsimp [A]
    linarith [show t / x * t = t ^ 2 / x by ring, show (t ^ 2 + t) / x = t ^ 2 / x + t / x by ring]
  have hexp_A : Real.exp A ≤ Real.exp v * u / x := by
    have h1 : Real.exp A ≤ Real.exp (v - t + t / x) := Real.exp_le_exp.mpr hA_le
    have h2 : Real.exp (v - t + t / x) = Real.exp v * u / x := by
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_neg, hx_exp]
      dsimp [u]
      ring
    exact h1.trans_eq h2
  have hA3 : 1 + A + A ^ 2 / 2 ≤ Real.exp A := by
    have hs := Real.sum_le_exp_of_nonneg hA_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hx5 : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ x := by
    have hs := Real.sum_le_exp_of_nonneg ht.le 5
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [hx_exp] at hs
    linarith
  have hx4 : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ x := by
    have ht4 : 0 ≤ t ^ 4 / 24 := by positivity
    linarith
  have h1B_num : 0 ≤ x + t - t ^ 2 := by
    have hsq : 0 ≤ t * (t - 3 / 2) ^ 2 := mul_nonneg ht.le (sq_nonneg _)
    nlinarith
  set B : ℝ := (t - t ^ 2) / x
  have h1B_eq : 1 + B = (x + t - t ^ 2) / x := by
    dsimp [B]
    field_simp [hx0.ne']
    ring
  have h1B_nn : 0 ≤ 1 + B := by
    rw [h1B_eq]
    exact div_nonneg h1B_num hx0.le
  have hprod : 1 ≤ (1 + A + A ^ 2 / 2) * (1 + B) := by
    have hdiff : (1 + A + A ^ 2 / 2) * (1 + B) - 1 =
        (4 * t * x ^ 2 + (3 * t ^ 2 + 2 * t ^ 3 - t ^ 4) * x +
          t ^ 3 * (t + 1) ^ 2 * (1 - t)) / (2 * x ^ 3) := by
      dsimp [A, B]
      field_simp [hx0.ne']
      ring
    have hnum_nn : 0 ≤ 4 * t * x ^ 2 + (3 * t ^ 2 + 2 * t ^ 3 - t ^ 4) * x +
        t ^ 3 * (t + 1) ^ 2 * (1 - t) := by
      set x0 : ℝ := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24
      set y : ℝ := x - x0
      have hy : 0 ≤ y := sub_nonneg.mpr hx5
      have hid : 576 * (4 * t * x ^ 2 + (3 * t ^ 2 + 2 * t ^ 3 - t ^ 4) * x +
          t ^ 3 * (t + 1) ^ 2 * (1 - t)) =
          4 * t ^ 9 + 8 * t ^ 8 + 100 * t ^ 7 + 12 * t ^ 5 * (t - 1) ^ 2 + 1236 * t ^ 5 +
            5088 * t ^ 4 + 8064 * t ^ 3 + 6336 * t ^ 2 + 2304 * t +
            2304 * t * y ^ 2 +
            y * (192 * t ^ 5 + 192 * t ^ 4 + 3456 * t ^ 3 + 6336 * t ^ 2 + 4608 * t) := by
        have hxy : x = x0 + y := by dsimp [y]; ring
        rw [hxy]
        dsimp [x0]
        ring
      have hrhs : 0 ≤ 4 * t ^ 9 + 8 * t ^ 8 + 100 * t ^ 7 + 12 * t ^ 5 * (t - 1) ^ 2 +
          1236 * t ^ 5 + 5088 * t ^ 4 + 8064 * t ^ 3 + 6336 * t ^ 2 + 2304 * t +
          2304 * t * y ^ 2 +
          y * (192 * t ^ 5 + 192 * t ^ 4 + 3456 * t ^ 3 + 6336 * t ^ 2 + 4608 * t) := by
        positivity
      linarith
    have hden_pos : 0 < 2 * x ^ 3 := by positivity
    linarith [div_nonneg hnum_nn hden_pos.le]
  have hmul : (1 + A + A ^ 2 / 2) * (1 + B) ≤ (Real.exp v * u / x) * (1 + B) :=
    mul_le_mul_of_nonneg_right (hA3.trans hexp_A) h1B_nn
  have hgoal_eq : (Real.exp v * u / x) * (1 + B) =
      Real.exp v * u * (x + t - t ^ 2) / x ^ 2 := by
    dsimp [B]
    field_simp [hx0.ne']
    ring
  linarith [hprod, hmul, hgoal_eq]

private lemma four_pow_gt_five : (5 : ℝ) < (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hq : (7 : ℝ) / 5 < (4 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp4 : ((7 : ℝ) / 5) ^ (4 : ℕ) < ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      have hpow : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hpow]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) hp4
  have hp5 : (5 : ℝ) < (4 : ℝ) ^ ((7 : ℝ) / 5) := by
    have hpow5 : (5 : ℝ) ^ (5 : ℕ) < ((4 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) := by
      have hpow : ((4 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) = (4 : ℝ) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((7 : ℝ) / 5) * (5 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) hpow5
  exact hp5.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq)

end OMA.P_oeis_a151800_R1

open OMA.S_oeis_a151800 OMA.R_oeis_a151800_R1 OMA.P_oeis_a151800_R1

/-- Ordowski's allowance `x ^ (x ^ (1 / x)) - x` increases on `[4, ∞)` and exceeds `5` at `x = 4`. -/
theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  refine ⟨?_, four_pow_gt_five⟩
  have hcont : ContinuousOn fExp (Set.Ici 4) := by
    intro x hx
    exact (hasDerivAt_fExp (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ fExp (interior (Set.Ici 4)) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_fExp (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici 4), 0 ≤ deriv fExp x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx4 : 4 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [(hasDerivAt_fExp (by linarith)).deriv]
    exact fExp_deriv_nonneg hx4
  have hmono : MonotoneOn fExp (Set.Ici 4) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 4) hcont hdiff hderiv
  intro x hx y hy hxy
  dsimp only
  rw [← fExp_eq (by linarith [Set.mem_Ici.mp hx]), ← fExp_eq (by linarith [Set.mem_Ici.mp hy])]
  exact hmono hx hy hxy
