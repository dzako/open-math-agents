import OMAStatements.S_mo_83880
import Mathlib

/-!
Write the equation coordinatewise and follow the cases of the test.
Nonzero determinant D: Cramer's rule, D x = det c b and D y = det a c.
D = 0 with a nonzero first coordinate: necessity is direct; sufficiency solves the first
coordinate by Bezout and recovers the second one after multiplying by a nonzero first
coordinate, using the collinearity relations. The remaining cases are Bezout or trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  intro a b c
  have key : (∃ x y : ℤ, x • a + y • b = c) ↔
      ∃ x y : ℤ, x * a.1 + y * b.1 = c.1 ∧ x * a.2 + y * b.2 = c.2 := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [key]
  unfold OMA.S_mo_83880.latticeTest OMA.S_mo_83880.det
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨x, y, hx, hy⟩
      exact ⟨⟨x, by rw [← hx, ← hy]; ring⟩, ⟨y, by rw [← hx, ← hy]; ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_⟩
      · linear_combination (-a.1) * hx + (-b.1) * hy
      · linear_combination (-a.2) * hx + (-b.2) * hy
  · have hD : a.1 * b.2 - a.2 * b.1 = 0 := not_not.1 h1
    constructor
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨by rw [← hx, ← hy]; linear_combination y * hD,
        by rw [← hx, ← hy]; linear_combination (-x) * hD, ?_⟩
      rw [← hx]
      exact dvd_add ((Int.gcd_dvd_left ..).mul_left x) ((Int.gcd_dvd_right ..).mul_left y)
    · rintro ⟨h3', h4', k, hk⟩
      have hf : Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1 = c.1 := by
        rw [hk, Int.gcd_eq_gcd_ab]; ring
      refine ⟨Int.gcdA a.1 b.1 * k, Int.gcdB a.1 b.1 * k, hf, ?_⟩
      rcases h2 with ha | hb
      · exact mul_left_cancel₀ ha
          (by linear_combination Int.gcdB a.1 b.1 * k * hD + a.2 * hf - h3')
      · exact mul_left_cancel₀ hb
          (by linear_combination (-(Int.gcdA a.1 b.1 * k)) * hD + b.2 * hf - h4')
  · obtain ⟨ha1, hb1⟩ := not_or.1 h2
    rw [not_not] at ha1 hb1
    constructor
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨by rw [← hx, ha1, hb1]; ring, ?_⟩
      rw [← hy]
      exact dvd_add ((Int.gcd_dvd_left ..).mul_left x) ((Int.gcd_dvd_right ..).mul_left y)
    · rintro ⟨hc1, k, hk⟩
      refine ⟨Int.gcdA a.2 b.2 * k, Int.gcdB a.2 b.2 * k, by rw [ha1, hb1, hc1]; ring, ?_⟩
      rw [hk, Int.gcd_eq_gcd_ab]; ring
  · obtain ⟨ha1, hb1⟩ := not_or.1 h2
    obtain ⟨ha2, hb2⟩ := not_or.1 h3
    rw [not_not] at ha1 hb1 ha2 hb2
    constructor
    · rintro ⟨x, y, hx, hy⟩
      exact Prod.ext (show c.1 = 0 by rw [← hx, ha1, hb1]; ring)
        (show c.2 = 0 by rw [← hy, ha2, hb2]; ring)
    · rintro rfl
      exact ⟨0, 0, by simp, by simp⟩
