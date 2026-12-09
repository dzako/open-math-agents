import OMAStatements.S_arxiv_2311_17106
import Mathlib

open OMA.S_arxiv_2311_17106

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb hbe hd hdm
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hdiv : (m : ℤ) * (a / m) + a % m = a := Int.mul_ediv_add_emod a m
  constructor
  · rintro ⟨hc, hrd⟩
    dsimp [qme, rme] at hc hrd
    nlinarith
  · intro hcop heq
    dsimp [qme, rme]
    have hr0 : 0 ≤ a % m := Int.emod_nonneg a (ne_of_gt hm_pos)
    have hrm : a % m < m := Int.emod_lt_of_pos a hm_pos
    have hdvd : (m : ℤ) ∣ (e : ℤ) * (a % m - d) := by
      refine ⟨c - b - (e : ℤ) * (a / m), ?_⟩
      rw [← hdiv] at heq
      linear_combination heq
    have hcopz : IsCoprime (m : ℤ) (e : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
    have hdvd2 : (m : ℤ) ∣ a % m - d := hcopz.dvd_of_dvd_mul_left hdvd
    rcases hdvd2 with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hrd : a % m = d := sub_eq_zero.mp hk
    refine ⟨?_, hrd⟩
    have hm_ne : (m : ℤ) ≠ 0 := ne_of_gt hm_pos
    have hmul : (m : ℤ) * ((e : ℤ) * (a / m) + b - c) = 0 := by
      rw [← hdiv, hrd] at heq
      linear_combination heq
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hm_ne
    · linarith
