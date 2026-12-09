import OMAStatements.S_mo_504020
import Mathlib

namespace OMA.Aux504020

open ComplexOrder

theorem expr_re (a b c z : ℂ) : (a + b * z + c * star z).re =
    a.re + (b.re * z.re - b.im * z.im) + (c.re * z.re + c.im * z.im) := by
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem expr_im (a b c z : ℂ) : (a + b * z + c * star z).im =
    a.im + (b.re * z.im + b.im * z.re) + (c.im * z.re - c.re * z.im) := by
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem eval (a b c z : ℂ) : (0 ≤ a + b * z + c * star z) ↔
    (0 ≤ a.re + (b.re * z.re - b.im * z.im) + (c.re * z.re + c.im * z.im) ∧
      0 = a.im + (b.re * z.im + b.im * z.re) + (c.im * z.re - c.re * z.im)) := by
  rw [Complex.nonneg_iff, expr_re, expr_im]

theorem evalmk (a b c : ℂ) (x y : ℝ) :
    (0 ≤ a + b * (⟨x, y⟩ : ℂ) + c * star (⟨x, y⟩ : ℂ)) ↔
    (0 ≤ a.re + (b.re * x - b.im * y) + (c.re * x + c.im * y) ∧
      0 = a.im + (b.re * y + b.im * x) + (c.im * x - c.re * y)) :=
  eval a b c ⟨x, y⟩

theorem norm_mk (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  have h2 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show x * x + y * y = 1
    nlinarith [h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem norm_sq_b (b : ℂ) : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- the unit vector opposite to `b`, in real coordinates -/
theorem unit_dir (b : ℂ) (hb : ‖b‖ ≠ 0) :
    (-b.re * ‖b‖⁻¹) ^ 2 + (b.im * ‖b‖⁻¹) ^ 2 = 1 ∧
      2 * ‖b‖⁻¹ * (b.re ^ 2 + b.im ^ 2) = 2 * ‖b‖ := by
  have hs : ‖b‖⁻¹ * ‖b‖ = 1 := inv_mul_cancel₀ hb
  have hn := norm_sq_b b
  constructor
  · have e : (-b.re * ‖b‖⁻¹) ^ 2 + (b.im * ‖b‖⁻¹) ^ 2 = (‖b‖⁻¹ * ‖b‖) ^ 2 := by
      rw [mul_pow ‖b‖⁻¹ ‖b‖, hn]
      ring
    rw [e, hs, one_pow]
  · rw [← hn]
    calc 2 * ‖b‖⁻¹ * ‖b‖ ^ 2 = 2 * (‖b‖⁻¹ * ‖b‖) * ‖b‖ := by ring
      _ = 2 * ‖b‖ := by rw [hs, mul_one]

theorem cond_iff (a b c : ℂ) :
    (c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a) ↔
      (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  rw [Complex.le_def, Complex.ext_iff]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4.symm⟩

theorem part1 (a b c : ℂ) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
      (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  have hn := norm_sq_b b
  have hn0 : 0 ≤ ‖b‖ := norm_nonneg b
  constructor
  · intro H
    obtain ⟨p1, q1⟩ := (evalmk a b c 1 0).mp (H _ (norm_mk 1 0 (by norm_num)))
    obtain ⟨p2, q2⟩ := (evalmk a b c (-1) 0).mp (H _ (norm_mk (-1) 0 (by norm_num)))
    obtain ⟨p3, q3⟩ := (evalmk a b c 0 1).mp (H _ (norm_mk 0 1 (by norm_num)))
    have ha : a.im = 0 := by linarith
    have h1 : c.re = b.re := by linarith
    have h2 : c.im = -b.im := by linarith
    refine ⟨h1, h2, ?_, ha⟩
    by_cases hb : ‖b‖ = 0
    · rw [hb]
      linarith
    · obtain ⟨hu, he⟩ := unit_dir b hb
      obtain ⟨p4, _⟩ := (evalmk a b c (-b.re * ‖b‖⁻¹) (b.im * ‖b‖⁻¹)).mp (H _ (norm_mk _ _ hu))
      rw [h1, h2] at p4
      linarith [p4, he]
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    rw [eval]
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h
      nlinarith [h]
    constructor
    · rw [h1, h2]
      have hprod : (b.re ^ 2 + b.im ^ 2) * (z.re ^ 2 + z.im ^ 2) = b.re ^ 2 + b.im ^ 2 := by
        rw [hz2, mul_one]
      have ht : (b.re * z.re - b.im * z.im) ^ 2 ≤ ‖b‖ ^ 2 := by
        rw [hn]
        nlinarith [sq_nonneg (b.re * z.im + b.im * z.re), hprod]
      have hab := abs_le_of_sq_le_sq' ht hn0
      linarith [hab.1]
    · rw [h1, h2, h4]
      ring

theorem psd_re (a b c : ℂ)
    (hx : ∀ v : Fin 2 → ℂ, 0 ≤ star v ⬝ᵥ ((!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).mulVec v))
    (x y : ℝ) :
    0 ≤ a.re * (1 + (x ^ 2 + y ^ 2)) + 2 * (b.re * x - b.im * y) + 2 * (c.re * x + c.im * y) := by
  have h := (Complex.nonneg_iff.mp (hx ![1, (⟨x, y⟩ : ℂ)])).1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.star_def] at h
  nlinarith [h]

theorem part2 (a b c : ℂ) :
    (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
      (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  have hn := norm_sq_b b
  have hn0 : 0 ≤ ‖b‖ := norm_nonneg b
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hx⟩
    have e01 : star (2 * c) = 2 * b := hH.apply 0 1
    have e00 : star a = a := hH.apply 0 0
    have r1 := congrArg Complex.re e01
    have i1 := congrArg Complex.im e01
    have i0 := congrArg Complex.im e00
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at r1 i1 i0
    have h1 : c.re = b.re := by linarith
    have h2 : c.im = -b.im := by linarith
    have ha : a.im = 0 := by linarith
    refine ⟨h1, h2, ?_, ha⟩
    by_cases hb : ‖b‖ = 0
    · have p1 := psd_re a b c hx 1 0
      have p2 := psd_re a b c hx (-1) 0
      rw [hb]
      nlinarith [p1, p2]
    · obtain ⟨hu, he⟩ := unit_dir b hb
      have p4 := psd_re a b c hx (-b.re * ‖b‖⁻¹) (b.im * ‖b‖⁻¹)
      rw [hu, h1, h2] at p4
      linarith [p4, he]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩
    · refine Matrix.IsHermitian.ext (fun i j => ?_)
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Complex.star_def, h1, h2, h4]
    · intro v
      rw [Complex.nonneg_iff]
      have hS : 0 ≤ (v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2) := by positivity
      have hT : (2 * (b.re * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) -
            b.im * ((v 0).re * (v 1).im - (v 0).im * (v 1).re))) ^ 2 ≤
          (‖b‖ * ((v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2))) ^ 2 := by
        rw [mul_pow ‖b‖, hn]
        nlinarith [mul_nonneg (add_nonneg (sq_nonneg b.re) (sq_nonneg b.im))
            (sq_nonneg ((v 0).re ^ 2 + (v 0).im ^ 2 - ((v 1).re ^ 2 + (v 1).im ^ 2))),
          sq_nonneg (b.re * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) +
            b.im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im))]
      have hab := abs_le_of_sq_le_sq' hT (mul_nonneg hn0 hS)
      have h5 : 2 * ‖b‖ * ((v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2)) ≤
          a.re * ((v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2)) :=
        mul_le_mul_of_nonneg_right h3 hS
      constructor
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.star_def, h1, h2, h4]
        nlinarith [hab.1, h5]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.star_def, h1, h2, h4]
        ring

end OMA.Aux504020

open ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_504020.main := by
  intro a b c
  rw [OMA.Aux504020.cond_iff]
  exact ⟨OMA.Aux504020.part1 a b c, OMA.Aux504020.part2 a b c⟩
