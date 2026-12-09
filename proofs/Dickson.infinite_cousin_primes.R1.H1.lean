import OMAReductions.R_Dickson_infinite_cousin_primes_R1

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  have hinf : ({p : ℕ | Prime p ∧ Prime (p + 4)} : Set ℕ).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨k, hkN, _, hp1, hp5⟩ := h (N + 1)
    refine ⟨6 * k + 1, ?_, by omega⟩
    refine ⟨Nat.prime_iff.mp hp1, ?_⟩
    have hadd : 6 * k + 1 + 4 = 6 * k + 5 := by omega
    rw [hadd]
    exact Nat.prime_iff.mp hp5
  exact Set.infinite_coe_iff.mpr hinf
