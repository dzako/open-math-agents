import OMAStatements.S_oeis_a332021
import Mathlib

open OMA.S_oeis_a332021 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := by
  intro h
  have hnr : ∀ m : ℕ, 1 ≤ m → (nonresidue m ↔ ¬ residue m) := by
    intro m hm1
    unfold nonresidue
    constructor
    · exact fun h => h.2
    · intro h2
      refine ⟨?_, h2⟩
      intro h0
      have hp : m + 1 ≤ primeAt m := by
        unfold primeAt
        have := Nat.add_two_le_nth_prime (m - 1)
        omega
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
  have hc : ∀ x : ℝ, residueCount x + nonresidueCount x = ⌊x⌋₊ := by
    intro x
    unfold residueCount nonresidueCount
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    by_cases hr : residue m
    · have hn : ¬ nonresidue m := fun hn => ((hnr m hm1).mp hn) hr
      simp [hr, hn]
    · have hn : nonresidue m := (hnr m hm1).mpr hr
      simp [hr, hn]
  have key : ∀ x : ℝ, (nonresidueCount x : ℝ) / x
      = (⌊x⌋₊ : ℝ) / x - (residueCount x : ℝ) / x := by
    intro x
    rw [← hc x]
    push_cast
    ring
  have h1 : Filter.Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop
  have h2 := h1.sub h
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h3] at h2
  exact h2.congr (fun x => (key x).symm)
