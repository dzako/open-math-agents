import OMAStatements.S_mo_73260
import Mathlib

-- Proof: a vanishing row combination a + b t^m1 + c t^m2 would have three distinct positive
-- roots; Rolle gives two positive roots y1 < y2 of the derivative, so b m1 + c m2 y^(m2-m1) = 0
-- at both, forcing c = 0, then b = 0, then a = 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_73260
open OMA.S_mo_73260
/-- Rolle step: a nonzero derivative-root forces `b * m1 + c * m2 * y ^ (m2 - m1) = 0`. -/
lemma deriv_root (m1 m2 : ℕ) (h1 : 0 < m1) (h12 : m1 < m2) (b c y : ℝ) (hy : 0 < y)
    (h : b * (m1 * y ^ (m1 - 1)) + c * (m2 * y ^ (m2 - 1)) = 0) :
    b * m1 + c * m2 * y ^ (m2 - m1) = 0 := by
  rw [show m2 - 1 = m1 - 1 + (m2 - m1) by omega, pow_add] at h
  exact (mul_eq_zero.mp (by linear_combination h :
    y ^ (m1 - 1) * (b * m1 + c * m2 * y ^ (m2 - m1)) = 0)).resolve_left (pow_ne_zero _ hy.ne')

lemma key (m1 m2 : ℕ) (h1 : 0 < m1) (h12 : m1 < m2) (a b c p q r : ℝ) (hp : 0 < p)
    (hpq : p < q) (hqr : q < r)
    (hfp : a + b * p ^ m1 + c * p ^ m2 = 0) (hfq : a + b * q ^ m1 + c * q ^ m2 = 0)
    (hfr : a + b * r ^ m1 + c * r ^ m2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd t := ((((hasDerivAt_pow m1 t).const_mul b).const_add a).add
      ((hasDerivAt_pow m2 t).const_mul c))
  have hcont : Continuous fun t : ℝ => a + b * t ^ m1 + c * t ^ m2 := by fun_prop
  obtain ⟨y1, hy1, hy1z⟩ := exists_hasDerivAt_eq_zero hpq hcont.continuousOn
    (by simp only [hfp, hfq]) (fun t _ => hd t)
  obtain ⟨y2, hy2, hy2z⟩ := exists_hasDerivAt_eq_zero hqr hcont.continuousOn
    (by simp only [hfq, hfr]) (fun t _ => hd t)
  have hy1p : 0 < y1 := hp.trans hy1.1
  have hy12 : y1 < y2 := hy1.2.trans hy2.1
  have e1 := deriv_root m1 m2 h1 h12 b c y1 hy1p hy1z
  have e2 := deriv_root m1 m2 h1 h12 b c y2 (hy1p.trans hy12) hy2z
  have hc : c = 0 := by
    simpa [(pow_lt_pow_left₀ hy12 hy1p.le (Nat.sub_ne_zero_of_lt h12)).ne', sub_eq_zero, (h1.trans h12).ne'] using
      (by linear_combination e2 - e1 : c * m2 * (y2 ^ (m2 - m1) - y1 ^ (m2 - m1)) = 0)
  have hb : b = 0 := by simpa [hc, h1.ne'] using e1
  exact ⟨by simpa [hb, hc] using hfp, hb, hc⟩

theorem solution : ∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
    Function.Injective x →
      (Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det ≠ 0 := by
  intro m1 m2 h1 h12 x hpos hinj hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hf j : v 0 + v 1 * x j ^ m1 + v 2 * x j ^ m2 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hv j
  have hall : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases (hinj.ne (by decide : (0 : Fin 3) ≠ 1)).lt_or_gt with a | a <;>
      rcases (hinj.ne (by decide : (1 : Fin 3) ≠ 2)).lt_or_gt with b | b <;>
      rcases (hinj.ne (by decide : (0 : Fin 3) ≠ 2)).lt_or_gt with c | c <;>
      first
      | exact absurd (a.trans b) c.not_gt | exact absurd (b.trans a) c.not_gt
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 0) ‹_› ‹_› (hf 0) (hf 1) (hf 2)
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 0) ‹_› ‹_› (hf 0) (hf 2) (hf 1)
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 1) ‹_› ‹_› (hf 1) (hf 0) (hf 2)
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 1) ‹_› ‹_› (hf 1) (hf 2) (hf 0)
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 2) ‹_› ‹_› (hf 2) (hf 0) (hf 1)
      | exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 2) ‹_› ‹_› (hf 2) (hf 1) (hf 0)
  exact hv0 (funext fun i => by fin_cases i <;> simp [hall])

end OMA.P_mo_73260

theorem OMA.solution : type_of% @OMA.S_mo_73260.main := OMA.P_mo_73260.solution
