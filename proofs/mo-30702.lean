import OMAStatements.S_mo_30702
import Mathlib

namespace OMA.S_mo_30702

theorem solution_aux : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by linarith
  have hab : a + b ≠ 0 := by linarith
  have hpos : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by
    positivity
  have hiff : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    have hdiff : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
        b * (a + b + c) *
          ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) /
          ((b + c) ^ 2 * (a + b) ^ 2) := by
      field_simp [hbc, hab]
      ring
    have hden : (b + c) ^ 2 * (a + b) ^ 2 ≠ 0 := by positivity
    have hfac : b * (a + b + c) ≠ 0 := by positivity
    constructor
    · intro heq
      have h0 : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) = 0 :=
        sub_eq_zero.mpr heq
      rw [hdiff, div_eq_zero_iff] at h0
      rcases h0 with hnum | hden0
      · exact (mul_eq_zero.mp hnum).resolve_left hfac
      · exact absurd hden0 hden
    · intro h0
      apply sub_eq_zero.mp
      rw [hdiff, h0, mul_zero, zero_div]
  refine ⟨hiff, fun heq => ?_⟩
  have h0 := hiff.mp heq
  rcases mul_eq_zero.mp h0 with hca | hpos0
  · linarith
  · linarith

end OMA.S_mo_30702

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := OMA.S_mo_30702.solution_aux
