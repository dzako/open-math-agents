import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m hp
  have h := Nat.factorization_choose (p := p) (n := 2 * m) (k := m) (b := 2 * m + 1) hp
    (by omega) (by
      have := Nat.log_le_self p (2 * m)
      omega)
  have e : 2 * m - m = m := by omega
  rw [e] at h
  rw [Nat.centralBinom, h]
  apply le_of_eq
  congr 1
  ext r
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega
