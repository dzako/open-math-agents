import OMAReductions.R_mo_408125_R1

/-!
Proof of `mo-408125.R1.H1`:
for `n, t ≥ 1`, `2^t * invPow2 n t` is even and congruent to `1` modulo `3^n`,
so it must strictly exceed `3^n`.
-/

open OMA.S_mo_408125

theorem OMA.solution : OMA.R_mo_408125_R1.H1 := by
  intro n t hn ht
  have h3n : 3 ≤ 3 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    simpa using this
  have _ : NeZero (3 ^ n) := ⟨by omega⟩
  have _ : Fact (1 < 3 ^ n) := ⟨by omega⟩
  have hcop : Nat.Coprime 2 (3 ^ n) := (by decide : Nat.Coprime 2 3).pow_right n
  have hmul_z : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 hcop
  have hpow_z : (2 : ZMod (3 ^ n)) ^ t * ((2 : ZMod (3 ^ n))⁻¹) ^ t = 1 := by
    rw [← mul_pow, hmul_z, one_pow]
  have hcast : ((2 ^ t * invPow2 n t : ℕ) : ZMod (3 ^ n)) = 1 := by
    unfold invPow2
    push_cast
    rw [ZMod.natCast_zmod_val, hpow_z]
  have hmod : (2 ^ t * invPow2 n t) % 3 ^ n = 1 := by
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have heven : 2 ∣ 2 ^ t * invPow2 n t :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hne1 : 2 ^ t * invPow2 n t ≠ 1 := by
    intro h1
    rw [h1] at heven
    omega
  have hdiv := Nat.div_add_mod (2 ^ t * invPow2 n t) (3 ^ n)
  rw [hmod] at hdiv
  by_contra hle
  have hq0 : (2 ^ t * invPow2 n t) / 3 ^ n = 0 := by
    by_contra hne0
    have hmul : 3 ^ n ≤ 3 ^ n * ((2 ^ t * invPow2 n t) / 3 ^ n) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne0)
    omega
  rw [hq0, mul_zero, zero_add] at hdiv
  exact hne1 hdiv.symm
