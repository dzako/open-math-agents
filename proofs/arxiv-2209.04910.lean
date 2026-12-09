import OMAStatements.S_arxiv_2209_04910
import Mathlib

namespace OMA.P_arxiv_2209_04910

theorem card_mod_of_cast_zero (F : Type) [Field F] [Fintype F] (p : ℕ) (hp : p.Prime)
    (h : (p : F) = 0) : Fintype.card F % p = 0 := by
  have hd : ringChar F ∣ p := ringChar.dvd h
  have hc : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have he : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hc hp).mp hd
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  rw [hn, he]
  have : (n : ℕ) ≠ 0 := n.ne_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
  rw [hk, pow_succ]
  simp

theorem two_ne (F : Type) [Field F] [Fintype F] (h : Fintype.card F % 2 = 1) :
    (2 : F) ≠ 0 := by
  intro h2
  have := card_mod_of_cast_zero F 2 Nat.prime_two (by exact_mod_cast h2)
  omega

theorem three_ne (F : Type) [Field F] [Fintype F] (h : Fintype.card F % 3 ≠ 0) :
    (3 : F) ≠ 0 := by
  intro h3
  have := card_mod_of_cast_zero F 3 Nat.prime_three (by exact_mod_cast h3)
  omega

theorem solution_main : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have h2 : (2 : F) ≠ 0 := two_ne F hodd
  constructor
  · intro hq x hx
    have h3 : (3 : F) ≠ 0 := three_ne F (by omega)
    set z : F := (3 * x - 1) / 2 with hz
    have hz2 : 2 * z = 3 * x - 1 := by rw [hz]; field_simp
    have hzz : z ^ 2 + z + 1 = 0 := by
      have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have : 4 * (z ^ 2 + z + 1) = 0 := by
        linear_combination (2 * z + 3 * x + 1) * hz2 + 3 * hx
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h4
      · exact h
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0] at hzz; norm_num at hzz
    have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hzz
    have hpow := FiniteField.pow_card_sub_one_eq_one z hz0
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card F - 1 = 3 * m + 1 := ⟨Fintype.card F / 3, by omega⟩
    rw [hm, pow_succ, pow_mul, hz3, one_pow, one_mul] at hpow
    rw [hpow] at hzz
    apply h3
    linear_combination hzz
  · intro hq
    have h3 : (3 : F) ≠ 0 := three_ne F (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hdvd : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
    have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    have hu1 : u ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at hu; norm_num at hu
    set z : F := (u : F) with hzdef
    have hz3 : z ^ 3 = 1 := by
      rw [hzdef, ← Units.val_pow_eq_pow_val, hu3, Units.val_one]
    have hz1 : z ≠ 1 := by
      intro h; apply hu1; ext; rw [← hzdef, h]; rfl
    have hzz : z ^ 2 + z + 1 = 0 := by
      have : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hz1
      · exact h
    set x0 : F := (2 * z + 1) / 3 with hx0
    have hx03 : 3 * x0 = 2 * z + 1 := by rw [hx0]; field_simp
    have hroot : 3 * x0 ^ 2 + 1 = 0 := by
      have : 3 * (3 * x0 ^ 2 + 1) = 0 := by
        linear_combination (3 * x0 + 2 * z + 1) * hx03 + 4 * hzz
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact h
    have hx0ne : x0 ≠ -x0 := by
      intro h
      have : 2 * x0 = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h2 h'
      · rw [h'] at hroot; norm_num at hroot
    have hset : Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0) = {x0, -x0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have : 3 * (x ^ 2 - x0 ^ 2) = 0 := by linear_combination hx - hroot
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h3
        · exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h)
      · rintro (h | h)
        · rw [h]; exact hroot
        · rw [h, neg_sq]; exact hroot
    rw [hset, Finset.card_pair hx0ne]

end OMA.P_arxiv_2209_04910

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main :=
  OMA.P_arxiv_2209_04910.solution_main
