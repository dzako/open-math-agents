import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R3_H2_R1.H1 := by
  intro a c S ha hc hS u hu
  have hne : ∀ s ∈ S, s ≠ 2 := by
    intro s hs hs2
    subst hs2
    exact (hS 2 hs).2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hev : ∀ s ∈ S, 2 ∣ 1 + s := by
    intro s hs
    rcases (hS s hs).1.eq_two_or_odd with h | h
    · exact absurd h (hne s hs)
    · omega
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    have := Finset.prod_dvd_prod_of_dvd (s := S) (fun _ => 2) (fun s => 1 + s) hev
    simpa using this
  have h2 : ∏ s ∈ S, (1 + s) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = 2 * (2 ^ a * c) * ∏ s ∈ S, s := by ring
    rw [this, ← hu]
    exact Dvd.intro_left _ rfl
  have hcop : Nat.Coprime 2 (c * ∏ s ∈ S, s) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.mpr hc
    · apply Nat.Coprime.prod_right
      intro s hs
      exact (Nat.coprime_primes Nat.prime_two (hS s hs).1).mpr (hne s hs).symm
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := h1.trans h2
  have h4 : 2 ^ S.card ∣ 2 ^ (a + 1) :=
    (Nat.Coprime.pow_left _ hcop).dvd_of_dvd_mul_right h3
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
