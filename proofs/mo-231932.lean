import OMAStatements.S_mo_231932
import Mathlib

open OMA.S_mo_231932


theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have hq : (0:ℝ) < 1 - p := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : 1 - p ≠ 0 := hq.ne'
  refine ⟨fun x hx0 hx1 => ?_, fun b u hu0 hu1 => ?_⟩
  · unfold enc dec
    by_cases hxp : x < p
    · rw [if_pos hxp]
      refine ⟨div_nonneg hx0 hp.le, (div_lt_one hp).mpr hxp, ?_⟩
      show p * (x / p) = x
      field_simp
    · rw [if_neg hxp]
      push_neg at hxp
      refine ⟨div_nonneg (by linarith) hq.le, (div_lt_one hq).mpr (by linarith), ?_⟩
      show p + (1-p) * ((x-p)/(1-p)) = x
      field_simp <;> ring
  · cases b
    · show 0 ≤ p + (1-p)*u ∧ p + (1-p)*u < 1 ∧ enc p (p + (1-p)*u) = (false, u)
      have h1 : 0 ≤ (1-p)*u := mul_nonneg hq.le hu0
      have h2 : (1-p)*u < 1 - p := by nlinarith
      refine ⟨by linarith, by linarith, ?_⟩
      unfold enc
      rw [if_neg (by linarith)]
      congr 1
      rw [div_eq_iff hq0]; ring
    · show 0 ≤ p*u ∧ p*u < 1 ∧ enc p (p*u) = (true, u)
      have h2 : p*u < p := by nlinarith
      refine ⟨mul_nonneg hp.le hu0, by linarith, ?_⟩
      unfold enc
      rw [if_pos h2]
      congr 1
      rw [div_eq_iff hp0]; ring
