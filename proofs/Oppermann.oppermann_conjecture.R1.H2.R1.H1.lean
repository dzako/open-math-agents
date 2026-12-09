import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1

theorem OMA.solution :
    OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro hcore x hx
  obtain ⟨⟨d1, hd1_1, hd1_2, _, hp1⟩, ⟨d2, hd2_1, hd2_2, _, hp2⟩⟩ := hcore (x - 1) (by omega)
  have hx1 : x - 1 + 1 = x := by omega
  rw [hx1] at hp1 hp2
  constructor
  · refine ⟨(x - 1) * x + d1, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp1⟩
    · rw [Nat.mul_comm]; omega
    · nlinarith
  · refine ⟨x ^ 2 + d2, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp2⟩
    · omega
    · nlinarith
