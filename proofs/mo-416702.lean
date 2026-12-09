import OMAStatements.S_mo_416702
import Mathlib

namespace OMAH416702
open OMA.S_mo_416702

theorem thr_nonneg (b : ProjectiveLine → ℝ) : 0 ≤ threshold b := by
  unfold threshold
  by_cases hb : BddAbove {t : ℝ | 0 ≤ t ∧ ∀ z, t * b z ≤ 1}
  · exact le_csSup hb ⟨le_refl 0, fun z => by simp⟩
  · rw [Real.sSup_of_not_bddAbove hb]

theorem thr_le (c : ℝ) (hc : 0 < c) (m : ℕ) :
    threshold (boundary c m (Polynomial.X ^ m)) ≤ 1 / ((m : ℝ) + c) := by
  have hpos : 0 < (m : ℝ) + c := by positivity
  have hb0 : boundary c m (Polynomial.X ^ m) (some 0) = (m : ℝ) + c := by
    simp only [boundary, sectionDivisor, if_true]
    have : (Polynomial.X ^ m : Polynomial ℂ).rootMultiplicity 0 = m := by
      have := Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) m
      simpa using this
    rw [this]
  unfold threshold
  apply Real.sSup_le
  · rintro t ⟨_, ht⟩
    have := ht (some 0)
    rw [hb0] at this
    rw [le_div_iff₀ hpos]; linarith
  · positivity
end OMAH416702

open OMA.S_mo_416702 OMAH416702 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  have h1 := h (1 / 2) (by norm_num) (by norm_num)
  set S := sInf (thresholds (1 / 2))
  have hbdd : BddBelow (thresholds (1 / 2)) := by
    refine ⟨0, ?_⟩
    rintro t ⟨m, s, _, _, _, rfl⟩
    exact thr_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / S)
  have hm1 : 0 < m := by
    have : (0:ℝ) < 1 / S := by positivity
    exact_mod_cast lt_trans this hm
  have hmem : threshold (boundary (1 / 2) m (Polynomial.X ^ m)) ∈ thresholds (1 / 2) :=
    ⟨m, Polynomial.X ^ m, hm1, pow_ne_zero _ Polynomial.X_ne_zero, by simp, rfl⟩
  have h2 := (csInf_le hbdd hmem).trans (thr_le (1 / 2) (by norm_num) m)
  have h3 : (1 : ℝ) / ((m : ℝ) + 1 / 2) < S := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ h1] at hm
    nlinarith
  linarith
