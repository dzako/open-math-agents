import OMAStatements.S_oeis_a173515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  have h : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  refine ⟨(N + 2) ^ 3 - 2, ?_, ?_⟩
  · generalize (N + 2) ^ 3 = m at h ⊢
    omega
  · unfold OMA.S_oeis_a173515.NearMiss
    refine ⟨1, 1, N + 2, one_pos, one_pos, by omega, ?_⟩
    have e : (1 : ℕ) ^ 3 = 1 := by norm_num
    rw [e]
    generalize (N + 2) ^ 3 = m at h ⊢
    omega
