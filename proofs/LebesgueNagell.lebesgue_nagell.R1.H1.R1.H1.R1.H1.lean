import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro hcore p hp hodd a b hsum
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by
    have hp2 := hp.two_le
    omega
  apply hcore m hm1 hp a b
  have hpair : ∀ n : ℕ, ∀ f : ℕ → ℤ,
      ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  have hrew : ∑ k ∈ Finset.range (2 * m + 1 + 1),
        ((2 * m + 1).choose k : ℤ) * a ^ (2 * m + 1 - k) * b ^ k * 2 ^ (k / 2) =
      ∑ j ∈ Finset.range (m + 1),
        (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
          ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) * 2 ^ j := by
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h2, hpair (m + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : (2 * j) / 2 = j := by omega
    have hd2 : (2 * j + 1) / 2 = j := by omega
    have hs : 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j := by omega
    rw [hd1, hd2, hs]
    ring
  rw [← hrew]
  exact hsum
