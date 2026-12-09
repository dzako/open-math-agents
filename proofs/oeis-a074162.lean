import OMAStatements.S_oeis_a074162

/-!
Original proof: @agchua (PR #23177), subsequently shortened by @colorcatalyst (PR #65028) and @marbin2050.
Shorter proof: write m = r + 10^6 q with r = m mod 10^6 = 15625 j (j < 64). Kernel `decide` checks that every
nonzero such r has a forbidden digit; if q > 0, Mathlib's `Nat.digits_append_zeroes_append_digits` shows the
digits of m are those of r, then zero padding, then those of q (so r = 0 forces a forbidden digit 0).
-/

open OMA.S_oeis_a074162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074162.main := by
  intro k hk
  rw [show 5 ^ 6 = 15625 from rfl, a, if_neg (by omega), Nat.sInf_eq_zero, D,
    if_neg fun h => Nat.not_prime_mul (a := k * 3125) (b := 5) (by omega) (by omega) (by rwa [mul_assoc])]
  refine .inr (Set.eq_empty_of_forall_notMem fun m ⟨hlt, hdvd, hdig⟩ => ?_)
  obtain ⟨j, hj⟩ := (Nat.dvd_mod_iff (by norm_num : 15625 ∣ 10 ^ 6)).2 ((Dvd.intro_left k rfl).trans hdvd)
  have key : ∀ j < 64, (Nat.digits 10 (15625 * j)).length ≤ 6 ∧ (0 < j →
      ∃ d ∈ Nat.digits 10 (15625 * j), d ∉ ({1, 2, 3, 5, 7} : Finset ℕ)) := by decide +kernel
  have e := Nat.mod_add_div m (10 ^ 6)
  rw [hj] at e
  obtain ⟨hl, hk⟩ := key j (by omega)
  rcases (m / 10 ^ 6).eq_zero_or_pos with h0 | hq
  · obtain ⟨d, hd, hn⟩ := hk (by omega)
    exact hn (hdig d (by rwa [← e, h0, mul_zero, add_zero]))
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hl
    have := Nat.digits_append_zeroes_append_digits (b := 10) (n := 15625 * j) (k := t) (by norm_num) hq
    rw [← ht, e] at this
    rcases j.eq_zero_or_pos with rfl | hj0
    · simp at ht; exact absurd (hdig 0 (this ▸ by simp [← ht])) (by decide)
    · obtain ⟨d, hd, hn⟩ := hk hj0
      exact hn (hdig d (this ▸ by simp [hd]))
