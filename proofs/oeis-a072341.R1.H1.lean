import OMAReductions.R_oeis_a072341_R1

-- Step oeis-a072341.R1.H1: the finite range n ≤ 60, by a kernel-checked search.
-- Credit: @TKainZero

open OMA.S_oeis_a072341

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  have h : ∀ n < 61, 1 ≤ n → ∃ k < n + 1, 0 < k * sigma n ∧
      (k * sigma n + 1).minFac = k * sigma n + 1 := by decide +kernel
  intro n hn h1
  obtain ⟨k, hk, h1, h2⟩ := h n (by omega) h1
  exact ⟨k, by omega, Nat.prime_def_minFac.2 ⟨by omega, h2⟩⟩
