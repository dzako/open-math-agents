import OMAStatements.S_mo_335360
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hdvd
  haveI : Fintype G := Fintype.ofFinite G
  classical
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rw [hcard] at hdvd
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hdvd Fintype.card_pos
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf a = Fintype.card G := by
    rw [← hcard]; exact orderOf_eq_card_of_forall_mem_zpowers ha
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    have : 0 < n * m := by rw [← hm]; exact Fintype.card_pos
    exact Nat.pos_of_mul_pos_left this
  let f : Fin n → {g : G // g ^ n = 1} := fun k =>
    ⟨a ^ (m * k.1), by
      rw [← pow_mul, mul_assoc, mul_comm k.1 n, ← mul_assoc, mul_comm m n, ← hm, ← hord,
        pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro j k hjk
      have heq : a ^ (m * j.1) = a ^ (m * k.1) := congr_arg Subtype.val hjk
      have hmod := pow_eq_pow_iff_modEq.mp heq
      rw [hord, hm] at hmod
      have hlt1 : m * j.1 < n * m := by rw [mul_comm n m]; exact Nat.mul_lt_mul_of_pos_left j.2 hm_pos
      have hlt2 : m * k.1 < n * m := by rw [mul_comm n m]; exact Nat.mul_lt_mul_of_pos_left k.2 hm_pos
      have heqm : m * j.1 = m * k.1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos heqm)
    · rintro ⟨g, hg⟩
      obtain ⟨z, hz⟩ := ha g
      have hord_pos : (0 : ℤ) < (orderOf a : ℤ) := by
        rw [hord]; exact_mod_cast Fintype.card_pos (α := G)
      set k : ℕ := (z % (orderOf a : ℤ)).toNat
      have hk_cast : (k : ℤ) = z % (orderOf a : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z hord_pos.ne')
      have hk : a ^ k = g := by
        rw [← zpow_natCast, hk_cast, zpow_mod_orderOf]; exact hz
      have hkn : a ^ (k * n) = 1 := by rw [pow_mul, hk, hg]
      have hdvd' : n * m ∣ k * n := by
        rw [← hm, ← hord]
        exact orderOf_dvd_of_pow_eq_one hkn
      have hmk : m ∣ k := by
        have hdvd'' : m * n ∣ k * n := by rwa [mul_comm] at hdvd'
        exact (mul_dvd_mul_iff_right hn_pos.ne').mp hdvd''
      obtain ⟨q, hkq⟩ := hmk
      refine ⟨⟨q % n, Nat.mod_lt q hn_pos⟩, Subtype.ext ?_⟩
      dsimp only [f]
      have hmod' : m * (q % n) ≡ m * q [MOD orderOf a] := by
        rw [hord, hm, mul_comm n m]
        exact (Nat.mod_modEq q n).mul_left' m
      rw [pow_eq_pow_iff_modEq.mpr hmod', ← hkq, hk]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
