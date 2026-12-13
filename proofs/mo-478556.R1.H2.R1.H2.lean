import OMAReductions.R_mo_478556_R1_H2_R1
import Mathlib

/-!
An elementary size bound for ordered solutions outside the mixed-sign
Pell family. The pair repeated twice requires a quadratic estimate.
All other bounded solutions satisfy a cubic estimate.
-/

namespace CubeSize

private lemma below (x y : ℤ) (h : x+y ≤ 0) : x^3+y^3 ≤ 0 := by
  have hh : x^3 ≤ (-y)^3 := (show Odd 3 by decide).strictMono_pow.monotone (by omega)
  linarith

private lemma sq_le (x : ℤ) (h : 0 ≤ x) : x^2 ≤ x^3 := by
  rcases h.eq_or_lt with h0|h1
  · rw [← h0]; norm_num
  · nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x-1 by omega)]

end CubeSize

open CubeSize

theorem OMA.solution : OMA.R_mo_478556_R1_H2_R1.H2 := by
  intro a b c d k hk hdc hcb hba he
  have hab : 0 < a+b := by
    by_contra! h
    linarith [below a b h,below c d (by omega)]
  by_cases h : c+d < 0
  · by_cases hm : 0 < a-b+(c-d)
    · exact Or.inl ⟨hab,h,hm⟩
    have hab' : a=b := by omega
    have hcd : c=d := by omega
    refine Or.inr ⟨?_, Or.inr ⟨hab',hcd⟩⟩
    rw [← hab',hcd] at he
    have had : 1 ≤ a+d := by
      by_contra! h'
      linarith [below a d (by omega)]
    have hi : k = (a+d)*(a^2+d^2+(a-d)^2) := by linarith
    have hn : 0 ≤ a^2+d^2+(a-d)^2 := by positivity
    nlinarith only [hi, sq_nonneg (a-d), mul_le_mul_of_nonneg_right had hn]
  · have hc : |d| ≤ c := abs_le.mpr ⟨by omega, hdc⟩
    have ha : 0 ≤ a := by omega
    have hd : 0 ≤ c^3+d^3 := by
      have hh := below (-c) (-d) (by omega)
      linarith
    have hh : |d|^3 ≤ b^3 :=
      (show Odd 3 by decide).strictMono_pow.monotone (hc.trans hcb)
    have hsum : a^3+|d|^3 ≤ k := by linarith
    refine Or.inr ⟨?_, Or.inl ⟨hc,hsum⟩⟩
    have hs := CubeSize.sq_le |d| (abs_nonneg d)
    rw [sq_abs] at hs
    linarith [CubeSize.sq_le a ha]
