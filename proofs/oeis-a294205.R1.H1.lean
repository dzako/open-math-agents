import OMAReductions.R_oeis_a294205_R1

-- Step oeis-a294205.R1.H1
-- Credit: @shingokmg
-- Method: bitwise. Exclusive or with 2^k flips exactly bit k, and bits at positions beyond
-- x + y vanish for both numbers, so a single differing bit determines y.

namespace OMA.P_oeis_a294205_R1_H1

lemma lt_of_bit {n i : ℕ} (h : n.testBit i = true) : i < n + 1 := by
  have h1 := Nat.ge_two_pow_of_testBit h
  have h2 : i < 2 ^ i := Nat.lt_two_pow_self
  omega

lemma bit_xor (x k i : ℕ) : (x ^^^ 2 ^ k).testBit i = (x.testBit i ^^ decide (k = i)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

end OMA.P_oeis_a294205_R1_H1

open OMA.P_oeis_a294205_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a294205_R1.H1 := by
  intro x y
  unfold OMA.S_oeis_a294205.hammingDist
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    refine ⟨k, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [bit_xor]
    by_cases hik : k = i
    · subst hik
      have hm : k ∈ (Finset.range (x + y + 1)).filter (fun i => x.testBit i ≠ y.testBit i) := by
        rw [hk]; exact Finset.mem_singleton_self k
      have hne := (Finset.mem_filter.mp hm).2
      cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp_all
    · have hd : decide (k = i) = false := by simp [hik]
      rw [hd, Bool.xor_false]
      by_cases hi : i < x + y + 1
      · have hnm : i ∉ (Finset.range (x + y + 1)).filter (fun i => x.testBit i ≠ y.testBit i) := by
          rw [hk, Finset.mem_singleton]; exact fun e => hik e.symm
        rw [Finset.mem_filter, not_and] at hnm
        have := hnm (Finset.mem_range.mpr hi)
        push_neg at this
        exact this.symm
      · have hx : x.testBit i = false := by
          cases hb : x.testBit i
          · rfl
          · have := lt_of_bit hb; omega
        have hy : y.testBit i = false := by
          cases hb : y.testBit i
          · rfl
          · have := lt_of_bit hb; omega
        rw [hx, hy]
  · rintro ⟨k, rfl⟩
    apply Finset.card_eq_one.mpr
    refine ⟨k, Finset.ext fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, bit_xor]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      have : decide (k = i) = false := by simp [Ne.symm hne]
      rw [this, Bool.xor_false] at h
      exact h rfl
    · rintro rfl
      refine ⟨?_, by cases x.testBit i <;> simp⟩
      cases hb : x.testBit i
      · have h2 : (x ^^^ 2 ^ i).testBit i = true := by rw [bit_xor, hb]; simp
        have := lt_of_bit h2; omega
      · have := lt_of_bit hb; omega
