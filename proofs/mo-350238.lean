import OMAStatements.S_mo_350238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hp : ∀ m : ℕ, ((Equiv.addRight (1 : ZMod n)) ^ m) 0 = (m : ZMod n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp
  have hcyc : (Equiv.addRight (1 : ZMod n)).IsCycle := by
    refine ⟨0, by simpa using h1, fun y _ => ⟨(y.val : ℤ), ?_⟩⟩
    rw [zpow_natCast, hp, ZMod.natCast_zmod_val]
  have hsupp : (Equiv.addRight (1 : ZMod n)).support = Finset.univ := by
    ext y
    simp [h1]
  have hrot : Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = -(-1) ^ n := by
    rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have hneg2 : (Equiv.neg (ZMod n)) ^ 2 = 1 := Equiv.ext fun x => by simp [sq]
  have hnegsign : Odd n → Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1) ^ ((n - 1) / 2) := by
    intro ho
    have hfix : Fintype.card (Function.fixedPoints (Equiv.neg (ZMod n))) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp [Function.IsFixedPt]⟩, fun ⟨b, hb⟩ => Subtype.ext ?_⟩
      have hb' : -b = b := hb
      have h2 : IsUnit (2 : ZMod n) := by
        have := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
        simpa using this
      have h3 : (2 : ZMod n) * b = 0 := by linear_combination -hb'
      exact h2.mul_right_eq_zero.1 h3
    rw [Equiv.Perm.sign_of_cycleType_eq_replicate (by norm_num)
      (Equiv.Perm.cycleType_of_pow_prime_eq_one hneg2), if_neg (by decide), hfix, ZMod.card]
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, hrot]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    constructor
    · rintro ⟨h, -⟩
      exact absurd h (by decide)
    · intro h
      obtain ⟨r, hr⟩ := he
      omega
  · rw [ho.neg_one_pow, neg_neg, hnegsign ho, neg_one_pow_eq_one_iff_even (by decide)]
    obtain ⟨r, hr⟩ := ho
    subst hr
    constructor
    · rintro ⟨-, s, hs⟩
      omega
    · intro h
      exact ⟨rfl, r / 2, by omega⟩
