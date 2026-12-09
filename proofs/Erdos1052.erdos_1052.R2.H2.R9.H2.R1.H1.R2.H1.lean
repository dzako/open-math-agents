import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H2.R1.H1.R2.H1: in (2^a + 1) * K * prod (1 + q) = n * prod q over a set S
-- of primes, at most K + 3 members p of S have 1 + p a power of two and divide no shift 1 + q.

/-!
Such a prime `p` divides the left side, hence `2 ^ a + 1` or `K` (it divides no `1 + q`). If `p ∣ 2 ^ a + 1`,
then `8 ∤ p + 1`: otherwise `p % 8 = 7`, so `2` is a square and `-1` is not a square modulo `p`, against
`2 ^ a = -1`. As `1 + p` is a power of two, `1 + p ∈ {1, 2, 4}` and `p = 3`. So the filter lies in
`insert 3 K.primeFactors`, which has at most `1 + (K + 1)` elements.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2.H1 := by
  have aux : ∀ a p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → (1 + p).factorization 2 ≤ 2 := by
    intro a p hp hdvd
    by_contra hlt
    have h3 : 3 ≤ (1 + p).factorization 2 := by omega
    have h8 : 2 ^ 3 ∣ 1 + p := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr (by omega))
    have hneg : ¬ IsSquare (-1 : ZMod p) := fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega)
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    refine hneg ⟨s ^ a, ?_⟩
    rw [← mul_pow, ← hs]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  intro a K n S hK heq hS
  have hcard : K.primeFactors.card ≤ K + 1 := by
    calc K.primeFactors.card ≤ (Finset.range (K + 1)).card :=
          Finset.card_le_card (fun q hq => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.le_of_dvd hK (Nat.dvd_of_mem_primeFactors hq))))
      _ = K + 1 := Finset.card_range _
  have hins := Finset.card_insert_le 3 K.primeFactors
  refine (Finset.card_le_card (t := insert 3 K.primeFactors) ?_).trans (by omega)
  intro p hp
  obtain ⟨hpS, hone, hno⟩ := Finset.mem_filter.mp hp
  have hpp := hS p hpS
  have hdv : p ∣ (2 ^ a + 1) * K * (∏ q ∈ S, (1 + q)) := by
    rw [heq]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun q => q) hpS) n
  rcases (Nat.Prime.dvd_mul hpp).mp hdv with h | h
  · rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
    · have hv := aux a p hpp h
      have hprod := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      rw [hone, mul_one] at hprod
      have h3 : p = 0 ∨ p = 1 ∨ p = 3 := by
        generalize (1 + p).factorization 2 = v at hv hprod
        interval_cases v <;> omega
      rcases h3 with rfl | rfl | rfl
      · exact absurd hpp (by norm_num)
      · exact absurd hpp (by norm_num)
      · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpp, h, hK.ne'⟩)
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    exact absurd ⟨q, hq, hpq⟩ hno
