import OMAStatements.S_mo_503383
import Mathlib

namespace MO503383P

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem hE (Z : A) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Z)) (NormedSpace.exp (t • Z) * Z) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) Z t

theorem hN (Z : A) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • Z)) (-(NormedSpace.exp ((-t) • Z) * Z)) t := by
  have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (-t)).scomp t (hasDerivAt_neg t)
  rw [neg_one_smul] at this
  exact this

theorem d1 (X Y : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y))
      ((((NormedSpace.exp (t • X) * X) * NormedSpace.exp (t • Y) +
          NormedSpace.exp (t • X) * (NormedSpace.exp (t • Y) * Y)) * NormedSpace.exp ((-t) • X) +
        (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) * (-(NormedSpace.exp ((-t) • X) * X))) *
          NormedSpace.exp ((-t) • Y) +
        (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * NormedSpace.exp ((-t) • X)) *
          (-(NormedSpace.exp ((-t) • Y) * Y))) t :=
  (((hE X t).fun_mul (hE Y t)).fun_mul (hN X t)).fun_mul (hN Y t)

end MO503383P

open MO503383P in
theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  have hderiv : deriv (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) =
      fun t : ℝ => ((((NormedSpace.exp (t • X) * X) * NormedSpace.exp (t • Y) +
          NormedSpace.exp (t • X) * (NormedSpace.exp (t • Y) * Y)) * NormedSpace.exp ((-t) • X) +
        (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) * (-(NormedSpace.exp ((-t) • X) * X))) *
          NormedSpace.exp ((-t) • Y) +
        (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * NormedSpace.exp ((-t) • X)) *
          (-(NormedSpace.exp ((-t) • Y) * Y))) := by
    funext t
    exact (d1 X Y t).deriv
  have dE := hE X 0
  have dF := hE Y 0
  have dG := hN X 0
  have dH := hN Y 0
  have h2 := ((((dE.mul_const X).fun_mul dF).fun_add (dE.fun_mul (dF.mul_const Y))).fun_mul dG |>.fun_add
      ((dE.fun_mul dF).fun_mul (dG.mul_const X).fun_neg)).fun_mul dH |>.fun_add
      (((dE.fun_mul dF).fun_mul dG).fun_mul (dH.mul_const Y).fun_neg)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, h2.deriv]
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, two_smul]
  noncomm_ring
