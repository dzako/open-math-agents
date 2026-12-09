import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1
import Mathlib

namespace Erdos249R1H2R1H1

open scoped Nat

private lemma sum_M4 : ∑ n ∈ Finset.range 5, φ n * 2 ^ (4 - n) = 18 := by decide

private lemma sum_M5 : ∑ n ∈ Finset.range 6, φ n * 2 ^ (5 - n) = 40 := by decide

private theorem solve_H1 : OMA.R_Erdos249_erdos_249_R1_H2_R1.H1 := by
  intro hcore p q hq
  by_cases hpq : p ≤ q
  · refine ⟨4, Or.inl ?_⟩
    rw [sum_M4]
    omega
  · by_cases h32 : 3 * q ≤ 2 * p
    · refine ⟨5, Or.inr ?_⟩
      rw [sum_M5]
      omega
    · let g : ℕ := Nat.gcd p q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p (by omega)
      let p' : ℕ := p / g
      let q' : ℕ := q / g
      have hp_eq : p = g * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
      have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
      have hcop : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hq'_lt_p' : q' < p' := by
        by_contra hle
        have : p' ≤ q' := by omega
        have : g * p' ≤ g * q' := Nat.mul_le_mul_left g this
        omega
      have h2p'_lt_3q' : 2 * p' < 3 * q' := by
        by_contra hge
        have : 3 * q' ≤ 2 * p' := by omega
        have : g * (3 * q') ≤ g * (2 * p') := Nat.mul_le_mul_left g this
        have h1 : g * (3 * q') = 3 * (g * q') := by ring
        have h2 : g * (2 * p') = 2 * (g * p') := by ring
        omega
      have hq'_ge3 : 3 ≤ q' := by omega
      obtain ⟨M, hM⟩ := hcore p' q' hq'_ge3 hcop hq'_lt_p' h2p'_lt_3q'
      refine ⟨M, ?_⟩
      rw [hp_eq, hq_eq]
      rcases hM with hle | hlt
      · left
        have := Nat.mul_le_mul_left g hle
        linarith
      · right
        have := Nat.mul_lt_mul_of_pos_left hlt hg_pos
        linarith

end Erdos249R1H2R1H1

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1.H1 :=
  Erdos249R1H2R1H1.solve_H1
