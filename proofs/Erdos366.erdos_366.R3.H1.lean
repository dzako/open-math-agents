import OMAReductions.R_Erdos366_erdos_366_R3
import Mathlib

-- Step Erdos366.erdos_366.R3.H1: hypothesis H1 of reduction Erdos366.erdos_366.R3

/-!
Exponent count. At a prime `p` the exponent of `A ^ 3 X ^ 2` is `3 a + 2 x` (with `a`, `x` the
exponents of `p` in `A`, `X`), which is at least `2` once it is positive. The exponent of
`B ^ 3 Y ^ 2` is `3 b + 2 y`: if `b ≥ 1` it is at least `3`; if `b = 0` and `y ≥ 1`, then `p`
divides `B ^ 2 Y` with exponent `y`, which is at least `2` because `B ^ 2 Y` is powerful.
-/

namespace OMAE366R3H1

lemma full_iff (k n : ℕ) (hn : n ≠ 0) :
    Nat.Full k n ↔ ∀ p : ℕ, p.Prime → 0 < n.factorization p → k ≤ n.factorization p := by
  unfold Nat.Full
  constructor
  · intro h p hp hpos
    have hd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr hpos
    exact (hp.pow_dvd_iff_le_factorization hn).mp (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩))
  · intro h p hpm
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hpm
    exact (hp.pow_dvd_iff_le_factorization hn).mpr
      (h p hp ((hp.dvd_iff_one_le_factorization hn).mp hd))

end OMAE366R3H1

open OMAE366R3H1 in
theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  unfold OMA.R_Erdos366_erdos_366_R3.H1
  intro A B X Y hA hB hX hY hfull
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have hX0 : X ≠ 0 := by omega
  have hY0 : Y ≠ 0 := by omega
  have n1 : B ^ 2 * Y ≠ 0 := by positivity
  have n2 : A ^ 3 * X ^ 2 ≠ 0 := by positivity
  have n3 : B ^ 3 * Y ^ 2 ≠ 0 := by positivity
  rw [full_iff _ _ n1] at hfull
  rw [full_iff _ _ n2, full_iff _ _ n3]
  refine ⟨fun p hp hpos => ?_, fun p hp hpos => ?_⟩
  · simp only [Nat.factorization_mul (pow_ne_zero _ hA0) (pow_ne_zero _ hX0),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hpos ⊢
    omega
  · have h := hfull p hp
    simp only [Nat.factorization_mul (pow_ne_zero _ hB0) (pow_ne_zero _ hY0),
      Nat.factorization_mul (pow_ne_zero _ hB0) hY0,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hpos h ⊢
    omega
