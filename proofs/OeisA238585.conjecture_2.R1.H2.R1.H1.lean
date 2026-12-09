import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1

/-!
# Step `OeisA238585.conjecture_2.R1.H2.R1.H1`

Certifies the first `45` primes via `Nat.nth_count` and exhibits two distinct prime witnesses
`p1 < p2 < n` for every `7 ≤ n ≤ 44` outside `{4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44}`.
-/

namespace A238585R1H2R1H1Proof

private def ps : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

set_option maxRecDepth 65536 in
private lemma prime_table :
    ∀ i : Fin 45, Nat.Prime (ps.getD i.val 0) ∧ Nat.count Nat.Prime (ps.getD i.val 0) = i.val := by
  decide

private lemma nth_prime_eq {j : ℕ} (hj : j < 45) : Nat.nth Nat.Prime j = ps.getD j 0 := by
  obtain ⟨hp, hc⟩ := prime_table ⟨j, hj⟩
  dsimp only at hp hc
  nth_rw 1 [← hc]
  exact Nat.nth_count hp

private lemma two_le_of_pair (n p1 p2 : ℕ) (hp1 : 1 ≤ p1) (h12 : p1 < p2) (hp2n : p2 < n)
    (hn45 : n ≤ 44) (hpr1 : p1.Prime) (hpr2 : p2.Prime)
    (hs1 : Nat.Prime (ps.getD (p1 - 1) 0 ^ 2 + (ps.getD (n - 1) 0 - 1) ^ 2))
    (hs2 : Nat.Prime (ps.getD (p2 - 1) 0 ^ 2 + (ps.getD (n - 1) 0 - 1) ^ 2)) :
    2 ≤ OeisA238585.a n := by
  classical
  rw [← nth_prime_eq (show p1 - 1 < 45 by omega), ← nth_prime_eq (show n - 1 < 45 by omega)] at hs1
  rw [← nth_prime_eq (show p2 - 1 < 45 by omega), ← nth_prime_eq (show n - 1 < 45 by omega)] at hs2
  unfold OeisA238585.a
  have hsub : ({p1, p2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun p =>
    if p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + (Nat.nth Nat.Prime (n - 1) - 1) ^ 2)
    then 1 else 0) hsub
  rw [Finset.sum_pair (by omega : p1 ≠ p2), if_pos ⟨hpr1, hs1⟩, if_pos ⟨hpr2, hs2⟩] at hle
  exact hle

end A238585R1H2R1H1Proof

open A238585R1H2R1H1Proof in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1.H1 := by
  intro n hlo hhi hnot
  interval_cases n
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 8 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 9 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
  · exfalso; apply hnot; simp
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 13 2 5 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 14 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 15 3 5 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 16 2 3 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 17 2 3 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 18 7 11 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 20 2 5 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 23 2 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 24 2 23 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 25 3 5 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 26 2 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 27 3 23 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 28 3 11 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 29 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 30 2 3 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 32 5 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 33 3 5 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 34 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 35 3 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 36 5 13 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 37 13 17 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 38 31 37 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 39 3 11 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 40 7 23 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exact two_le_of_pair 41 7 37 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
  · exact two_le_of_pair 43 2 7 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by dsimp [ps]; norm_num) (by dsimp [ps]; norm_num)
  · exfalso; apply hnot; simp
