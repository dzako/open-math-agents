import OMAStatements.S_mo_333916
import Mathlib

/-! In `ZMod 7` one has `2 + 4 = -1` and `2 * 4 = 1`, which gives the factorisation. A linear
equivalence satisfies `e (2 v) = 2 e v`, so the relation forces `e 1 = 0`, against injectivity. -/

theorem OMA.solution : type_of% @OMA.S_mo_333916.main := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.cyclotomic_three]
    have h1 : (2 : ZMod 7) + 4 = -1 := by decide
    have h2 : (2 : ZMod 7) * 4 = 1 := by decide
    have h3 : (Polynomial.X - Polynomial.C (2 : ZMod 7)) * (Polynomial.X - Polynomial.C (4 : ZMod 7))
        = Polynomial.X ^ 2 - Polynomial.C ((2 : ZMod 7) + 4) * Polynomial.X
          + Polynomial.C ((2 : ZMod 7) * 4) := by
      rw [Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [h3, h1, h2, Polynomial.C_neg, Polynomial.C_1]
    ring
  · rintro ⟨e, he⟩
    have h := he 1
    rw [mul_one] at h
    have h3 := e.map_smul (2 : ZMod 7) (1 : ZMod 7)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at h3
    have key : ∀ x : ZMod 7, 2 * x = 4 * x → x = 0 := by decide
    have h4 : e 1 = 0 := key _ (h3.symm.trans h)
    have h7 : (1 : ZMod 7) = 0 := e.injective (h4.trans (map_zero e).symm)
    exact absurd h7 (by decide)
