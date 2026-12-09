import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R2_H2_R1.H1 := by
  intro a c S ha hc hS u h
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hp, hnd⟩ := hS s hs
    rcases hp.eq_two_or_odd' with h2 | h2
    · exfalso; apply hnd
      subst h2
      exact Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c
    · exact h2
  have hdiv : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    have : ∏ s ∈ S, (2 : ℕ) ∣ ∏ s ∈ S, (1 + s) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => by
        obtain ⟨k, hk⟩ := hodd s hs
        exact ⟨k + 1, by omega⟩)
    simpa using this
  have hprododd : Odd (∏ s ∈ S, s) := Finset.prod_induction _ Odd (fun a b => Odd.mul) odd_one hodd
  have h1 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have : 2 ^ S.card ∣ u * ∏ s ∈ S, (1 + s) := Dvd.dvd.mul_left hdiv u
    rw [h] at this
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rwa [e] at this
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 (hc.mul hprododd))
  have h2 := hcop.dvd_of_dvd_mul_right h1
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h2
