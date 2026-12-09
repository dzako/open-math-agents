import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1.H1 := by
  intro S d u v hS huv p hp hpv hpu
  have hpP : p.Prime := (hS p hp).1
  have hpd : ¬ p ∣ d := (hS p hp).2
  have hprod : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S (fun q => q) hp).symm
  have hR : ¬ p ∣ ∏ q ∈ S.erase p, q := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpP.prime _).mp h
    have hqP : q.Prime := (hS q (Finset.mem_of_mem_erase hq)).1
    have : p = q := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq
    exact (Finset.ne_of_mem_erase hq) this.symm
  have h2 : p * p ∣ d * (p * ∏ q ∈ S.erase p, q) := by
    rw [← hprod, ← huv]; exact Nat.mul_dvd_mul hpu hpv
  have h3 : p ∣ d * ∏ q ∈ S.erase p, q := by
    have : p * p ∣ p * (d * ∏ q ∈ S.erase p, q) := by
      calc p * p ∣ d * (p * ∏ q ∈ S.erase p, q) := h2
        _ = p * (d * ∏ q ∈ S.erase p, q) := by ring
    exact Nat.dvd_of_mul_dvd_mul_left hpP.pos this
  rcases (Nat.Prime.dvd_mul hpP).mp h3 with h | h
  · exact hpd h
  · exact hR h
