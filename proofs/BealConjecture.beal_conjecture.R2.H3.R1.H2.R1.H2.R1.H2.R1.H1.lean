import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v m t hv hm hcop h5t
  dsimp only
  intro heq
  have h : t ^ 3 = v ^ 4 + 25 * (2 * m * v ^ 3 + 50 * m ^ 2 * v ^ 2 + 625 * m ^ 3 * v + 3125 * m ^ 4) := by
    linarith
  have hp5 : ∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1 := by
    intro p hp hpt
    have := Fact.mk hp
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    generalize 25 * m = d at heq hcop
    have hd (q : ℕ) : (q : ZMod p) = 0 → p ∣ q := (ZMod.natCast_eq_zero_iff q p).1
    have e := congrArg (Nat.cast : ℕ → ZMod p) (show (v + d) ^ 5 = v ^ 5 + d * (5 * t ^ 3) by rw [← heq]; ring)
    have e1 := congrArg (Nat.cast : ℕ → ZMod p) heq
    simp [(ZMod.natCast_eq_zero_iff t p).2 hpt] at e e1
    have hv0 : (v : ZMod p) ≠ 0 := fun h0 =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop (hd d (by simpa [h0] using e)) (hd v h0))
    have hd0 : (d : ZMod p) ≠ 0 := fun h0 => by
      simp [h0] at e1
      rcases e1 with h | h
      · exact h5t ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hd 5 (by exact_mod_cast h)) ▸ hpt)
      · exact hv0 h
    have hu : ((v + d) / v : ZMod p) ^ 5 = 1 := by rw [div_pow, e, div_self (pow_ne_zero 5 hv0)]
    have := ZMod.orderOf_dvd_card_sub_one (a := ((v + d) / v : ZMod p)) (fun h0 => by simp [h0] at hu)
    rw [orderOf_eq_prime hu (by rw [Ne, div_eq_one_iff_eq hv0]; simpa)] at this
    have := hp.two_le
    omega
  have h10 : ∀ n, (∀ p : ℕ, p.Prime → p ∣ n → p % 5 = 1) → n % 10 = 1 := by
    refine induction_on_primes (fun h => by simpa using h 2 Nat.prime_two) (fun _ => rfl) fun p a hp ih h => ?_
    have := h p hp (dvd_mul_right p a)
    have := hp.eq_two_or_odd
    rw [Nat.mul_mod, ih fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)]
    omega
  have : 0 < 2 * m * v ^ 3 := by positivity
  have : t ≠ 1 := by rintro rfl; omega
  refine ⟨by rw [h, Nat.add_mul_mod_self_left], hp5, h10 t hp5, ?_⟩
  have := h10 t hp5
  omega
