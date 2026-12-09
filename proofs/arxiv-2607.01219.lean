import OMAStatements.S_arxiv_2607_01219
import Mathlib

open Finset

private theorem cons (f : ℤ → ℚ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ m ∈ Ico a b, f m + ∑ m ∈ Ico b c, f m = ∑ m ∈ Ico a c, f m := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private theorem single (f : ℤ → ℚ) (a : ℤ) : ∑ m ∈ Ico a (a + 1), f m = f a := by
  have : Ico a (a + 1) = {a} := by ext x; simp; omega
  rw [this, Finset.sum_singleton]

private theorem window (w : ℤ → ℚ) (P Δ : ℤ) (hΔ : 0 < Δ) (hw : ∀ m ≥ P, w (m + Δ) = w m) :
    ∀ a, P ≤ a → ∑ m ∈ Ico a (a + Δ), w m = ∑ m ∈ Ico P (P + Δ), w m := by
  intro a ha
  induction a, ha using Int.leInduction with
  | base => rfl
  | succ a ha ih =>
    have e1 := cons w (show a ≤ a + Δ by omega) (show a + Δ ≤ a + Δ + 1 by omega)
    have e2 := cons w (show a ≤ a + 1 by omega) (show a + 1 ≤ a + Δ + 1 by omega)
    rw [single] at e1 e2
    rw [hw a ha] at e1
    have : a + 1 + Δ = a + Δ + 1 := by ring
    rw [this, ← ih]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hev hp _ hper j hj w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    simp only [w]
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hev.neg_one_zpow, mul_one]
  have hwin := window w P Δ hΔ hw (j + p + 1) (by omega)
  have hsplit := cons w (show L ≤ j + p + 1 by omega) (show j + p + 1 ≤ j + p + 1 + Δ by omega)
  have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Ico P (P + Δ), w m := by
    simp only [χ]; field_simp
  simp only [f]
  have : j + Δ + p + 1 = j + p + 1 + Δ := by ring
  rw [this, ← hsplit, hwin]
  push_cast
  linear_combination (-1 : ℚ) * hχ
