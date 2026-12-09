import OMAStatements.S_mo_41739
import Mathlib

open OMA.S_mo_41739 in
theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  have hn : ‖inner2 v w‖ ^ 2 = Complex.normSq (inner2 v w) := Complex.sq_norm _
  have hs0 : 0 ≤ ‖inner2 v w‖ := norm_nonneg _
  simp only [roundDist, dFS, toSphere, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [inner2, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hn hv hw hs0 ⊢
  generalize ‖(starRingEnd ℂ) (v 0) * w 0 + (starRingEnd ℂ) (v 1) * w 1‖ = s at hn hs0 ⊢
  generalize (v 0).re = a at *
  generalize (v 0).im = b at *
  generalize (v 1).re = c at *
  generalize (v 1).im = d at *
  generalize (w 0).re = e at *
  generalize (w 0).im = f at *
  generalize (w 1).re = g at *
  generalize (w 1).im = h at *
  have hlag : (a*a+b*b+(c*c+d*d)) * (e*e+f*f+(g*g+h*h)) -
      ((a * e - -b * f + (c * g - -d * h)) * (a * e - -b * f + (c * g - -d * h)) +
        (a * f + -b * e + (c * h + -d * g)) * (a * f + -b * e + (c * h + -d * g))) =
      (a*g - b*h - c*e + d*f)^2 + (a*h + b*g - c*f - d*e)^2 := by ring
  have hs1 : s ^ 2 ≤ 1 := by
    rw [hn]
    rw [hv, hw] at hlag
    nlinarith [sq_nonneg (a*g - b*h - c*e + d*f), sq_nonneg (a*h + b*g - c*f - d*e)]
  have hs1' : s ≤ 1 := by nlinarith
  have harg : 2 * (a * c - -b * d) * (2 * (e * g - -f * h)) +
          2 * (a * d + -b * c) * (2 * (e * h + -f * g)) +
        (c * c + d * d - (a * a + b * b)) * (g * g + h * h - (e * e + f * f)) = 2 * s ^ 2 - 1 := by
    rw [hn]
    linear_combination (-1 : ℝ) * hv + (-(a*a+b*b+(c*c+d*d))) * hw
  rw [harg]
  have hc : Real.cos (2 * Real.arccos s) = 2 * s ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) hs1']
  have hle : Real.arccos s ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hs0
  rw [← hc, Real.arccos_cos (by linarith [Real.arccos_nonneg s]) (by linarith)]
