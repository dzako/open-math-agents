import OMAStatements.S_arxiv_2211_00570
import Mathlib

open OMA.S_arxiv_2211_00570 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r _ n
  have hn : n ≠ 0 := by
    show ((2 * r + 1 : ℕ) : ℂ) ≠ 0
    exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
  refine ⟨fun τ => ?_, fun f p q => ?_⟩
  · funext p q
    simp only [meridian, thetaSection]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  · simp only [meridian, longitude]
    have h1 : Complex.exp (-phase * q) * (Complex.exp (phase * (p + 1 / n)) * f (p + 1 / n) (q + 1 / n))
        = Complex.exp (-phase * q + phase * (p + 1 / n)) * f (p + 1 / n) (q + 1 / n) := by
      rw [Complex.exp_add]; ring
    have h2 : Complex.exp (2 * phase / n) * (Complex.exp (phase * p) * (Complex.exp (-phase * (q + 1 / n)) * f (p + 1 / n) (q + 1 / n)))
        = Complex.exp (2 * phase / n + phase * p + -phase * (q + 1 / n)) * f (p + 1 / n) (q + 1 / n) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [h1, h2]
    congr 2
    ring
