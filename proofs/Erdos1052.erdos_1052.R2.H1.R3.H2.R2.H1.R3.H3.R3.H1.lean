import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3

-- Credit: @eltociear
-- Reduce mod 3: (1 + p^e) % 3 = (1 + (p % 3)^e % 3) % 3. If p ≡ 1 this is 2; if p ≡ 2 then 2^(2k) ≡ 1, so an even exponent gives 2 and an odd exponent gives 1 + 2 ≡ 0.

namespace EltQ_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3

theorem key : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have h4 : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := fun k => by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have hm : (1 + p ^ e) % 3 = (1 + (p % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  refine ⟨fun ⟨hp, k, hk⟩ => ?_, fun h => ?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [hm, hp, hk, pow_succ, Nat.mul_mod, h4]
  · rw [Nat.dvd_iff_mod_eq_zero, hm]
    rcases h with hp | ⟨hp, k, hk⟩
    · rw [hp, one_pow]; norm_num
    · rw [hp, hk, ← two_mul, h4]; norm_num

end EltQ_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.H1 := EltQ_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.key
