import OMAStatements.S_oeis_a349179
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349179.main) := by
  intro h
  have h0 : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a349179.rec_ k ∧ k < 36} := by
    show OMA.S_oeis_a349179.rec_ 0 ∧ (0 : ℕ) < 36
    exact ⟨fun m _ hlt => absurd hlt (Nat.not_lt_zero m), by norm_num⟩
  rw [h.1] at h0
  have h1 : (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 ∨ (0 : ℕ) = 4 ∨ (0 : ℕ) = 6 ∨ (0 : ℕ) = 12 ∨
      (0 : ℕ) = 18 ∨ (0 : ℕ) = 24 ∨ (0 : ℕ) = 30 := by
    simpa using h0
  omega
