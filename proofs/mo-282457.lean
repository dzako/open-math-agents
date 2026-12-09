import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha hdiv hd
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply hdiv
    have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    exact (h'.trans ⟨3, by norm_num⟩).mul_right a
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have ha' : (a : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hdiv (h.mul_left 6)
  have hd' : (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 - ((b : ZMod p) ^ 2 - 4 * a * c) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at this
    exact this
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective ((-(b : ZMod p) / (a : ZMod p) - (r : ZMod p)) / 2)
  refine ⟨n, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn]
    linear_combination (norm := (field_simp; ring)) (1 / (4 * (a : ZMod p))) * hd'
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn]
    linear_combination (norm := (field_simp; ring)) (1 / (4 * (a : ZMod p))) * hd'
