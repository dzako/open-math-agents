import OMAStatements.S_mo_251013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs1 hs2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hre_gt : 1 < (s : ℂ).re := by simpa using hs1
  have hzeta : riemannZeta (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) :=
    zeta_eq_tsum_one_div_nat_cpow hre_gt
  have hterm_re : ∀ n : ℕ, (1 / (n : ℂ) ^ (s : ℂ)).re = 1 / (n : ℝ) ^ s := by
    intro n
    have hpow : (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsumm_c : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (s : ℂ)) :=
    (Complex.summable_one_div_nat_cpow).mpr hre_gt
  have hsumm_r : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    (Real.summable_one_div_nat_rpow).mpr hs1
  have hzeta_re : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
    rw [hzeta, Complex.re_tsum hsumm_c]
    exact tsum_congr hterm_re
  have h1_le : (1 : ℝ) ≤ (riemannZeta (s : ℂ)).re := by
    rw [hzeta_re]
    have hle := hsumm_r.le_tsum (1 : ℕ) (fun n _ => by positivity)
    simpa using hle
  exact mul_neg_of_neg_of_pos hlog (by linarith)
