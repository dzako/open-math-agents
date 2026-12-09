import OMAStatements.S_mo_480673
import Mathlib

open Real Complex

namespace OMA.P_mo_480673

/-- `e(t) = exp(2πi t)`. -/
noncomputable def e (n : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * π * I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))

lemma e_mul_conj (m n : ℕ) (x : ℝ) :
    e m x * (starRingEnd ℂ) (e n x) =
      Complex.exp ((2 * π * I * (((2 : ℤ) ^ m - (2 : ℤ) ^ n : ℤ) : ℂ)) * (x : ℂ)) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma integral_e (d : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp ((2 * π * I * (d : ℂ)) * (x : ℂ)) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd; simp
  · have hc : (2 * π * I * (d : ℂ)) ≠ 0 := by
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * I * (d : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show 2 * π * I * (d : ℂ) * ((1 : ℝ) : ℂ) = (d : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [h1]; simp

end OMA.P_mo_480673

open OMA.P_mo_480673 in
theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  change ∫ x in (0 : ℝ)..1, ‖∑ n ∈ Finset.range (N + 1), e n x‖ ^ 2 = N + 1
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ x : ℝ, ((‖∑ n ∈ Finset.range (N + 1), e n x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        Complex.exp ((2 * π * I * (((2 : ℤ) ^ m - (2 : ℤ) ^ n : ℤ) : ℂ)) * (x : ℂ)) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    simp only [e_mul_conj]
  simp_rw [hpt]
  have hcont : ∀ d : ℤ, Continuous fun x : ℝ =>
      Complex.exp ((2 * π * I * (d : ℂ)) * (x : ℂ)) := fun d => by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum _ fun n _ => hcont _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont _).intervalIntegrable _ _),
    integral_e]
  have hd : ∀ m n : ℕ, ((2 : ℤ) ^ m - (2 : ℤ) ^ n = 0) ↔ m = n := by
    intro m n
    rw [sub_eq_zero]
    constructor
    · intro h; exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)
    · rintro rfl; rfl
  simp_rw [hd]
  simp only [Finset.sum_ite_eq, Finset.mem_range, Finset.sum_boole]

  rw [Finset.filter_true_of_mem (fun y hy => Finset.mem_range.mp hy), Finset.card_range]
  push_cast; ring
