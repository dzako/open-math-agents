import OMAStatements.S_mo_311890
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.P_mo_311890

open OMA.S_mo_311890 Filter Topology

private lemma hasDerivAt_cosh (x : ℝ) :
    HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hd : HasDerivAt (fun t => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    (h1.add h2).div_const 2
  have heq : (fun t => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh :=
    funext fun t => (Real.cosh_eq t).symm
  have hval : (Real.exp x + Real.exp (-x) * (-1)) / 2 = Real.sinh x := by
    rw [Real.sinh_eq]; ring
  rwa [heq, hval] at hd

private lemma hasDerivAt_sinh (x : ℝ) :
    HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hd : HasDerivAt (fun t => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    (h1.sub h2).div_const 2
  have heq : (fun t => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh :=
    funext fun t => (Real.sinh_eq t).symm
  have hval : (Real.exp x - Real.exp (-x) * (-1)) / 2 = Real.cosh x := by
    rw [Real.cosh_eq]; ring
  rwa [heq, hval] at hd

private lemma hasDerivAt_Q (x : ℝ) :
    HasDerivAt Q (-Real.sinh x / Real.cosh x ^ 2) x :=
  (hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'

private lemma deriv_Q (x : ℝ) :
    deriv Q x = -Real.sinh x / Real.cosh x ^ 2 :=
  (hasDerivAt_Q x).deriv

private lemma ode_Q (x : ℝ) :
    deriv (deriv Q) x + 2 * Q x ^ 3 - Q x = 0 := by
  have hfn : deriv Q = fun t => -Real.sinh t / Real.cosh t ^ 2 := funext deriv_Q
  have h1 : HasDerivAt (fun t => -Real.sinh t) (-Real.cosh x) x :=
    (hasDerivAt_sinh x).neg
  have h2 : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    have hp := (hasDerivAt_cosh x).pow 2
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat] at hp
    exact hp
  have hd : HasDerivAt (fun t => -Real.sinh t / Real.cosh t ^ 2)
      ((-Real.cosh x * Real.cosh x ^ 2 - (-Real.sinh x) * (2 * Real.cosh x * Real.sinh x)) /
        (Real.cosh x ^ 2) ^ 2) x :=
    h1.div h2 (pow_ne_zero 2 (Real.cosh_pos x).ne')
  rw [hfn, hd.deriv]
  have hc0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hs2 : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  dsimp [Q]
  rw [show (-Real.cosh x * Real.cosh x ^ 2 - (-Real.sinh x) * (2 * Real.cosh x * Real.sinh x)) =
      Real.cosh x ^ 3 - 2 * Real.cosh x by
    calc -Real.cosh x * Real.cosh x ^ 2 - (-Real.sinh x) * (2 * Real.cosh x * Real.sinh x)
        = 2 * Real.cosh x * Real.sinh x ^ 2 - Real.cosh x ^ 3 := by ring
      _ = 2 * Real.cosh x * (Real.cosh x ^ 2 - 1) - Real.cosh x ^ 3 := by rw [hs2]
      _ = Real.cosh x ^ 3 - 2 * Real.cosh x := by ring]
  field_simp [hc0]
  ring

end OMA.P_mo_311890

open OMA.S_mo_311890 OMA.P_mo_311890 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ode_Q, ?_, ?_, ?_⟩
  · have hcosh : ContDiff ℝ 2 Real.cosh := by
      have hfn : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
      rw [hfn]
      exact ((Real.contDiff_exp.of_le (le_top)).add
        ((Real.contDiff_exp.of_le (le_top)).comp contDiff_neg)).div_const 2
    exact hcosh.inv (fun x => (Real.cosh_pos x).ne')
  · simp [deriv_Q]
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0))
      (by simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).const_mul (2 : ℝ))
      (fun x => (inv_pos.mpr (Real.cosh_pos x)).le)
      (fun x => ?_)
    have hle : Real.exp x / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-x)]
    have hinv : (Real.cosh x)⁻¹ ≤ 2 * (Real.exp x)⁻¹ := by
      calc (Real.cosh x)⁻¹ ≤ (Real.exp x / 2)⁻¹ :=
            inv_anti₀ (div_pos (Real.exp_pos x) two_pos) hle
        _ = 2 * (Real.exp x)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]
    exact hinv
