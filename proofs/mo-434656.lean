import OMAStatements.S_mo_434656
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have mf : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn0
  have mg : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn0
  have hfg : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) = (X ^ n + C s) * (X ^ n - C s) := by
    rw [C_pow, pow_mul']; ring
  have mh : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic := hfg ▸ mf.mul mg
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd mf, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd mg, sub_modByMonic, h2, sub_self]
  have hcop : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), -C (1 / (2 * s)), ?_⟩
    have h2s : (2 * s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs
    have : C (1 / (2 * s)) * (X ^ n + C s) + -C (1 / (2 * s)) * (X ^ n - C s)
        = C (1 / (2 * s) * (2 * s)) := by
      simp only [C_mul, C_ofNat]; ring
    rw [this, one_div_mul_cancel h2s, C_1]
  have d : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) ∣ P - Q := hfg ▸ hcop.mul_dvd d1 d2
  have := (modByMonic_eq_zero_iff_dvd mh).mpr d
  rw [sub_modByMonic] at this
  exact sub_eq_zero.mp this
