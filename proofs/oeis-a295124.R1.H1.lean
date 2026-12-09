import OMAReductions.R_oeis_a295124_R1

-- Step oeis-a295124.R1.H1: hypothesis H1 of reduction oeis-a295124.R1
-- Each factor pair (d, e) of k with l not dividing d e forbids at most two residues of t,
-- pairs with l dividing d or e forbid nothing (squarefree), and t = 0 is excluded:
-- at most 2 * 2^omega + 1 < l residues are bad.

open Finset

namespace OMA.A295124H1

lemma divisors_card_le (k : ℕ) (hk : Squarefree k) :
    k.divisors.card ≤ 2 ^ k.primeFactorsList.length := by
  rw [Nat.card_divisors hk.ne_zero]
  calc ∏ p ∈ k.primeFactors, (k.factorization p + 1) ≤ ∏ _p ∈ k.primeFactors, 2 :=
        Finset.prod_le_prod' (fun p _ => by have := hk.natFactorization_le_one p; omega)
    _ = 2 ^ k.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ 2 ^ k.primeFactorsList.length :=
        Nat.pow_le_pow_right (by norm_num) (List.toFinset_card_le _)

lemma two_ne_zero' (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h')

lemma not_both (l d e : ℕ) (hl : l.Prime) (hk : Squarefree (d * e))
    (hd : (d : ZMod l) = 0) (he : (e : ZMod l) = 0) : False := by
  rw [ZMod.natCast_eq_zero_iff] at hd he
  have : l * l ∣ d * e := Nat.mul_dvd_mul hd he
  exact hl.one_lt.ne' (Nat.isUnit_iff.1 (hk l this))

lemma cardA (l k d : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hk : Squarefree k) (hd : d ∣ k) :
    ((range l).filter (fun t => l ∣ 2 * d + k / d * t)).card ≤ 1 := by
  have := Fact.mk hl
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hk
  rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)] at ha hb
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 ha.2
  have h2 := (ZMod.natCast_eq_zero_iff _ _).2 hb.2
  push_cast at h1 h2
  have h3 : (e : ZMod l) * ((a : ZMod l) - b) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with he | hab
  · exfalso
    rw [he, zero_mul, add_zero] at h1
    have hd' : (d : ZMod l) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (two_ne_zero' l hl hl2)
      · exact h
    exact not_both l d e hl hk hd' he
  · have : (a : ZMod l) = b := sub_eq_zero.1 hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    exact this

lemma cardB (l k d : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hk : Squarefree k) (hd : d ∣ k) :
    ((range l).filter (fun t => l ∣ 2 * d * t + k / d)).card ≤ 1 := by
  have := Fact.mk hl
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hk
  rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)] at ha hb
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 ha.2
  have h2 := (ZMod.natCast_eq_zero_iff _ _).2 hb.2
  push_cast at h1 h2
  have h3 : (2 * (d : ZMod l)) * ((a : ZMod l) - b) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with hd2 | hab
  · exfalso
    have hd' : (d : ZMod l) = 0 := by
      rcases mul_eq_zero.1 hd2 with h | h
      · exact absurd h (two_ne_zero' l hl hl2)
      · exact h
    rw [hd', mul_zero, zero_mul, zero_add] at h1
    exact not_both l d e hl hk hd' h1
  · have : (a : ZMod l) = b := sub_eq_zero.1 hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    exact this

def badSet (k l : ℕ) : Finset ℕ :=
  k.divisors.biUnion (fun d => ((range l).filter (fun t => l ∣ 2 * d + k / d * t)) ∪
    ((range l).filter (fun t => l ∣ 2 * d * t + k / d)))

lemma badSet_card (k l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hk : Squarefree k) :
    (badSet k l).card ≤ 2 * 2 ^ k.primeFactorsList.length := by
  unfold badSet
  calc _ ≤ ∑ d ∈ k.divisors, (((range l).filter (fun t => l ∣ 2 * d + k / d * t)) ∪
          ((range l).filter (fun t => l ∣ 2 * d * t + k / d))).card := card_biUnion_le
    _ ≤ ∑ _d ∈ k.divisors, 2 := by
        apply sum_le_sum
        intro d hd
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have h1 := cardA l k d hl hl2 hk hdk
        have h2 := cardB l k d hl hl2 hk hdk
        exact (card_union_le _ _).trans (by omega)
    _ = 2 * k.divisors.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * 2 ^ k.primeFactorsList.length := by
        have := divisors_card_le k hk
        omega

end OMA.A295124H1

open OMA.A295124H1 in
theorem OMA.solution : OMA.R_oeis_a295124_R1.H1 := by
  intro k _hodd hk l hl hlt
  have hbad := badSet_card k l hl
  have hl2 : l ≠ 2 := by
    rintro rfl
    have : 0 < 2 ^ (k.primeFactorsList.length + 1) := by positivity
    omega
  have hb := hbad hl2 hk
  rw [pow_succ] at hlt
  have hlt2 : (insert 0 (badSet k l)).card < (range l).card := by
    rw [card_range]
    have := card_insert_le 0 (badSet k l)
    generalize 2 ^ k.primeFactorsList.length = P at *
    omega
  obtain ⟨t, ht, htn⟩ := exists_mem_notMem_of_card_lt_card hlt2
  rw [mem_range] at ht
  rw [mem_insert, not_or] at htn
  obtain ⟨ht0, htb⟩ := htn
  refine ⟨t, fun h => ht0 (Nat.eq_zero_of_dvd_of_lt h ht), ?_⟩
  intro d e hde
  have hk0 : k ≠ 0 := hk.ne_zero
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hde
    exact hk0 hde
  have hdmem : d ∈ k.divisors := Nat.mem_divisors.2 ⟨⟨e, hde⟩, hk0⟩
  have hkd : k / d = e := by rw [hde]; exact Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)
  constructor
  · intro h
    apply htb
    unfold badSet
    rw [mem_biUnion]
    refine ⟨d, hdmem, ?_⟩
    rw [mem_union]
    left
    rw [mem_filter, mem_range, hkd]
    exact ⟨ht, h⟩
  · intro h
    apply htb
    unfold badSet
    rw [mem_biUnion]
    refine ⟨d, hdmem, ?_⟩
    rw [mem_union]
    right
    rw [mem_filter, mem_range, hkd]
    exact ⟨ht, h⟩
