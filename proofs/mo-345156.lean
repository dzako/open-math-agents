import OMAStatements.S_mo_345156
import Mathlib

/-!
f is a polynomial, hence smooth. The partial derivatives come from the chain rule for the square
of x^2+y^2. The inequalities follow from nonnegativity of squares, the critical points from
x (4x s) + y (4y s) = 4 s^2 with s = x^2+y^2, and the second derivatives at the origin from the
explicit derivative 4x^3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hd : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (t,y)) (4*x*(x^2+y^2)) x ∧
      HasDerivAt (fun t => OMA.S_mo_345156.f (x,t)) (4*y*(x^2+y^2)) y := by
    intro x y
    constructor
    · exact (((hasDerivAt_pow 2 x).add_const (y^2)).pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    · exact (((hasDerivAt_pow 2 y).const_add (x^2)).pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  refine ⟨?_, hd, ?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1^2 + p.2^2)^2)
    fun_prop
  · intro x y
    show 0 ≤ (x^2+y^2)^2 ∧ ((x^2+y^2)^2 = 0 ↔ x = 0 ∧ y = 0) ∧
      (x^2+y^2 ≤ 1 → (x^2+y^2)^2 ≤ 1) ∧ (x^2+y^2 = 1 → (x^2+y^2)^2 = 1)
    refine ⟨by positivity, ⟨fun h => ?_, ?_⟩, fun h => pow_le_one₀ (by positivity) h,
      fun h => by rw [h]; norm_num⟩
    · have h0 : x^2+y^2 = 0 := (pow_eq_zero_iff two_ne_zero).1 h
      have hx : x^2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      have hy : y^2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      exact ⟨(pow_eq_zero_iff two_ne_zero).1 hx, (pow_eq_zero_iff two_ne_zero).1 hy⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      have hs : (x^2+y^2)^2 = 0 := by linear_combination (x*h1 + y*h2)/4
      have h0 : x^2+y^2 = 0 := (pow_eq_zero_iff two_ne_zero).1 hs
      have hx : x^2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      have hy : y^2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
      exact ⟨(pow_eq_zero_iff two_ne_zero).1 hx, (pow_eq_zero_iff two_ne_zero).1 hy⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [show (fun x => deriv (fun t => OMA.S_mo_345156.f (t,0)) x) =
        fun x : ℝ => 4*x*(x^2+0^2) from funext fun x => (hd x 0).1.deriv]
    exact (((hasDerivAt_id' (0:ℝ)).const_mul 4).mul
      ((hasDerivAt_pow 2 (0:ℝ)).add_const (0^2))).deriv.trans (by simp)
  · rw [show (fun y => deriv (fun t => OMA.S_mo_345156.f (0,t)) y) =
        fun y : ℝ => 4*y*(0^2+y^2) from funext fun y => (hd 0 y).2.deriv]
    exact (((hasDerivAt_id' (0:ℝ)).const_mul 4).mul
      ((hasDerivAt_pow 2 (0:ℝ)).const_add (0^2))).deriv.trans (by simp)
