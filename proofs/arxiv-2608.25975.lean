import OMAStatements.S_arxiv_2608_25975
import Mathlib

namespace OMA.P_arxiv_2608_25975

open OMA.S_arxiv_2608_25975

lemma det_eq (a b c d e f : ℤ) :
    (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det =
      2 * a * (4 * c * f - e ^ 2) - b * (2 * b * f - d * e) + d * (b * e - 2 * c * d) := by
  rw [Matrix.det_fin_three]
  simp
  ring

lemma hom_cast (a b c d e f X Y U : ℤ) :
    ((hom a b c d e f X Y U : ℤ) : ℚ) = hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) := by
  unfold hom
  push_cast
  ring

lemma conic_line (a b c d e f : ℤ) (α β s x0 y0 : ℚ) :
    conic a b c d e f (α + s * x0) (β + s * y0) = conic a b c d e f α β
      + s * ((2 * a * x0 + b * y0) * α + (b * x0 + 2 * c * y0) * β + (d * x0 + e * y0))
      + s ^ 2 * (a * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2) := by
  unfold conic
  ring

lemma affine_of_line (a b c d e f : ℤ) (x0 y0 α β : ℚ)
    (hQ : (a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0)
    (hL : (2 * a * x0 + b * y0) * α + (b * x0 + 2 * c * y0) * β + (d * x0 + e * y0) ≠ 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  refine ⟨α + (-(conic a b c d e f α β) /
      ((2 * a * x0 + b * y0) * α + (b * x0 + 2 * c * y0) * β + (d * x0 + e * y0))) * x0,
    β + (-(conic a b c d e f α β) /
      ((2 * a * x0 + b * y0) * α + (b * x0 + 2 * c * y0) * β + (d * x0 + e * y0))) * y0, ?_⟩
  rw [conic_line, hQ, div_mul_cancel₀ _ hL]
  ring

lemma affine_of_inf (a b c d e f : ℤ)
    (hdet : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0)
    (x0 y0 : ℚ) (hne : x0 ≠ 0 ∨ y0 ≠ 0)
    (hQ : (a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  rw [det_eq] at hdet
  have hdetQ : (2 * a * (4 * c * f - e ^ 2) - b * (2 * b * f - d * e)
      + d * (b * e - 2 * c * d) : ℚ) ≠ 0 := by exact_mod_cast hdet
  by_cases h0 : ((2 * a * x0 + b * y0) * 0 + (b * x0 + 2 * c * y0) * 0
      + (d * x0 + e * y0) : ℚ) = 0
  · by_cases h1 : ((2 * a * x0 + b * y0) * 1 + (b * x0 + 2 * c * y0) * 0
        + (d * x0 + e * y0) : ℚ) = 0
    · by_cases h2 : ((2 * a * x0 + b * y0) * 0 + (b * x0 + 2 * c * y0) * 1
          + (d * x0 + e * y0) : ℚ) = 0
      · exfalso
        have e3 : (d * x0 + e * y0 : ℚ) = 0 := by linarith
        have e1 : (2 * a * x0 + b * y0 : ℚ) = 0 := by linarith
        have e2 : (b * x0 + 2 * c * y0 : ℚ) = 0 := by linarith
        have k1 : (2 * a * (4 * c * f - e ^ 2) - b * (2 * b * f - d * e)
            + d * (b * e - 2 * c * d) : ℚ) * x0 = 0 := by
          linear_combination (4 * c * f - e ^ 2 : ℚ) * e1 + (d * e - 2 * b * f : ℚ) * e2
            + (b * e - 2 * c * d : ℚ) * e3
        have k2 : (2 * a * (4 * c * f - e ^ 2) - b * (2 * b * f - d * e)
            + d * (b * e - 2 * c * d) : ℚ) * y0 = 0 := by
          linear_combination (d * e - 2 * b * f : ℚ) * e1 + (4 * a * f - d ^ 2 : ℚ) * e2
            + (b * d - 2 * a * e : ℚ) * e3
        rcases hne with h | h
        · exact hdetQ ((mul_eq_zero.mp k1).resolve_right h)
        · exact hdetQ ((mul_eq_zero.mp k2).resolve_right h)
      · exact affine_of_line a b c d e f x0 y0 0 1 hQ h2
    · exact affine_of_line a b c d e f x0 y0 1 0 hQ h1
  · exact affine_of_line a b c d e f x0 y0 0 0 hQ h0

lemma clear_den (a b c d e f : ℤ) (x y u : ℚ) (hne : (x, y, u) ≠ (0, 0, 0))
    (h : hom a b c d e f x y u = 0) :
    ∃ X Y U : ℤ, (X, Y, U) ≠ (0, 0, 0) ∧ hom a b c d e f X Y U = 0 ∧ (u ≠ 0 → U ≠ 0) := by
  have hD : ((x.den : ℚ) * y.den * u.den) ≠ 0 := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℤ, (X : ℚ) = ((x.den : ℚ) * y.den * u.den) * x := by
    refine ⟨x.num * y.den * u.den, ?_⟩
    have hx := Rat.mul_den_eq_num x
    push_cast
    linear_combination (-(y.den : ℚ) * u.den) * hx
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, (Y : ℚ) = ((x.den : ℚ) * y.den * u.den) * y := by
    refine ⟨y.num * x.den * u.den, ?_⟩
    have hy := Rat.mul_den_eq_num y
    push_cast
    linear_combination (-(x.den : ℚ) * u.den) * hy
  obtain ⟨U, hU⟩ : ∃ U : ℤ, (U : ℚ) = ((x.den : ℚ) * y.den * u.den) * u := by
    refine ⟨u.num * x.den * y.den, ?_⟩
    have hu := Rat.mul_den_eq_num u
    push_cast
    linear_combination (-(x.den : ℚ) * y.den) * hu
  refine ⟨X, Y, U, ?_, ?_, ?_⟩
  · intro hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hX0, hY0, hU0⟩ := hc
    rw [hX0, Int.cast_zero] at hX
    rw [hY0, Int.cast_zero] at hY
    rw [hU0, Int.cast_zero] at hU
    apply hne
    have hx0 : x = 0 := (mul_eq_zero.mp hX.symm).resolve_left hD
    have hy0 : y = 0 := (mul_eq_zero.mp hY.symm).resolve_left hD
    have hu0 : u = 0 := (mul_eq_zero.mp hU.symm).resolve_left hD
    rw [hx0, hy0, hu0]
  · have : ((hom a b c d e f X Y U : ℤ) : ℚ) = 0 := by
      rw [hom_cast, hX, hY, hU]
      unfold hom at h ⊢
      linear_combination ((x.den : ℚ) * y.den * u.den) ^ 2 * h
    exact_mod_cast this
  · intro hu hU0
    rw [hU0, Int.cast_zero] at hU
    exact hu ((mul_eq_zero.mp hU.symm).resolve_left hD)

theorem solution_main : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hdet
  have proj_aff : ∀ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) → hom a b c d e f x y u = 0 →
      ∃ x y : ℚ, conic a b c d e f x y = 0 := by
    intro x y u hne h
    by_cases hu : u = 0
    · subst hu
      apply affine_of_inf a b c d e f hdet x y
      · by_contra hc
        push Not at hc
        exact hne (by rw [hc.1, hc.2])
      · unfold hom at h
        linear_combination h
    · refine ⟨x / u, y / u, ?_⟩
      have key : conic a b c d e f (x / u) (y / u) = hom a b c d e f x y u / u ^ 2 := by
        unfold conic hom
        field_simp
      rw [key, h, zero_div]
  have aff_int : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, h⟩
    obtain ⟨X, Y, U, -, h1, h2⟩ := clear_den a b c d e f x y 1 (by simp)
      (by unfold hom; unfold conic at h; linear_combination h)
    exact ⟨X, Y, U, h2 one_ne_zero, h1⟩
  have int_rat : (∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, u, hne, h⟩
    refine ⟨x, y, u, ?_, ?_⟩
    · intro hc
      apply hne
      simp only [Prod.mk.injEq, Int.cast_eq_zero] at hc ⊢
      exact hc
    · rw [← hom_cast]
      exact_mod_cast h
  have rat_int : (∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, u, hne, h⟩
    obtain ⟨X, Y, U, h1, h2, -⟩ := clear_den a b c d e f x y u hne h
    exact ⟨X, Y, U, h1, h2⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨int_rat, rat_int⟩, aff_int⟩
  · obtain ⟨x, y, u, hu, h⟩ := aff_int h
    exact ⟨x, y, u, by simp [hu], h⟩
  · obtain ⟨x, y, u, hne, h⟩ := int_rat h
    exact proj_aff x y u hne h

end OMA.P_arxiv_2608_25975

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main :=
  OMA.P_arxiv_2608_25975.solution_main
