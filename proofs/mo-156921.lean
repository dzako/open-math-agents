import OMAStatements.S_mo_156921
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hnn hsum hdep hind b z
  simp only [Finset.sum_filter, Fin.sum_univ_two, OMA.S_mo_156921.pX,
    OMA.S_mo_156921.pY] at hind hdep hsum ⊢
  by_cases h : f 0 = f 1
  · have hS : (p 0 0 + p 1 0) + (p 0 1 + p 1 1) = 1 := by linarith
    have h1 : f 1 = f 0 := h.symm
    by_cases hz : f 0 = z
    · fin_cases b
      · simp only [h1, hz, if_true, Fin.zero_eta, Fin.isValue]
        linear_combination (-(p 0 0 + p 1 0)) * hS
      · simp only [h1, hz, if_true, Fin.mk_one, Fin.isValue]
        linear_combination (-(p 0 1 + p 1 1)) * hS
    · fin_cases b <;> simp [h1, hz]
  · exfalso
    obtain ⟨a, b', hab⟩ := hdep
    have h0 := hind a (f 0)
    have h1 := hind a (f 1)
    have h' : f 1 ≠ f 0 := Ne.symm h
    simp only [h, h', if_true, if_false, add_zero, zero_add] at h0 h1
    fin_cases b'
    · exact hab h0
    · exact hab h1
