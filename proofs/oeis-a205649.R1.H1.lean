import OMAReductions.R_oeis_a205649_R1
import Mathlib.NumberTheory.LucasPrimality

private def binaryPower {M : Type} [Monoid M] (a : M) (k : ℕ) : M :=
  if k = 0 then 1 else
    let b := binaryPower a (k / 2)
    b * b * (if k % 2 = 0 then 1 else a)
termination_by k
decreasing_by omega

private theorem binaryPower_eq {M : Type} [Monoid M] (a : M) (k : ℕ) :
    binaryPower a k = a ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [binaryPower]
    by_cases hk : k = 0
    · simp [hk]
    rw [if_neg hk, ih (k / 2) (by omega)]
    split
    · rename_i he
      rw [mul_one, ← pow_add, show k / 2 + k / 2 = k by omega]
    · rename_i ho
      change a ^ (k / 2) * a ^ (k / 2) * a = a ^ k
      rw [← pow_add, ← pow_succ, show k / 2 + k / 2 + 1 = k by omega]

private theorem mem_factors {q : ℕ} (hq : q.Prime) :
    ∀ (factors : List ℕ), (∀ p ∈ factors, p.Prime) → q ∣ factors.prod → q ∈ factors
  | [], _, h => False.elim (hq.not_dvd_one h)
  | p :: ps, hs, h => by
    rcases hq.dvd_mul.mp h with hp | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hs p (by simp))).mp hp))
    · exact List.mem_cons.mpr (Or.inr (mem_factors hq ps (fun r hr => hs r (by simp [hr])) ht))

private theorem certified {p : ℕ} (base : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hfull : binaryPower base (p - 1) = 1)
    (hproper : ∀ q ∈ factors, binaryPower base ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p base
  · simpa only [binaryPower_eq] using hfull
  · intro q hq hdiv
    rw [← hprod] at hdiv
    simpa only [binaryPower_eq] using hproper q (mem_factors hq factors hprime hdiv)

private theorem prime35115103 : Nat.Prime 35115103 := by
  apply certified 5 [2, 3, 3, 11, 67, 2647] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime140460413 : Nat.Prime 140460413 := by
  apply certified 2 [2, 2, 35115103] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime35115103 | norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

private theorem prime12079595519 : Nat.Prime 12079595519 := by
  apply certified 17 [2, 43, 140460413] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime140460413 | norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

private theorem primeLeft : Nat.Prime 24159191039 := by
  apply certified 7 [2, 12079595519] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact prime12079595519 | norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

private theorem primeRight : Nat.Prime 24159191041 := by
  apply certified 7 (List.replicate 29 2 ++ [3, 3, 5]) (by decide)
  · intro q hq
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · intro q hq
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨_, rfl⟩ | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, primeLeft, primeRight, ?_⟩
  have hd : OMA.S_oeis_a205649.hammingDist2 24159191039 (24159191039 + 2) = 29 := by
    decide +kernel
  rw [hd]
  omega
