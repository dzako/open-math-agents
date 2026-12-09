import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro hcore x y hx hy
  have hpi : ∀ n : ℕ, Nat.primeCounting n = ((Finset.Ioc 0 n).filter Nat.Prime).card := by
    intro n
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨hp2.pos, by omega⟩, hp2⟩
    · rintro ⟨⟨_, hp1⟩, hp2⟩
      exact ⟨by omega, hp2⟩
  have hstep : ∀ a b : ℕ, 27 ≤ a → a ≤ b →
      Nat.primeCounting (a + b) ≤ Nat.primeCounting a + Nat.primeCounting b := by
    intro a b ha hab
    rw [hpi (a + b), hpi a, hpi b]
    have hunion : Finset.Ioc 0 (a + b) = Finset.Ioc 0 b ∪ Finset.Ioc b (b + a) := by
      ext p
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 b) (Finset.Ioc b (b + a)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
    have hle := hcore a b ha hab
    omega
  unfold HardyLittlewood.SecondHardyLittlewoodConjectureFor
  rcases le_total x y with hxy | hyx
  · exact hstep x y hx hxy
  · rw [add_comm x y, add_comm (Nat.primeCounting x)]
    exact hstep y x hy hyx
