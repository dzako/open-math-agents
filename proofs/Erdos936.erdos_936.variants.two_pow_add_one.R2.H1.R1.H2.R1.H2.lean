import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.Aux_H2

lemma fac (p : ℕ) (hp : 1 ≤ p) :
    2 ^ (3 * p) + 1 = (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) := by
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hx : 2 ^ p ≤ (2 ^ p) ^ 2 := by nlinarith
  have e2 : (2 ^ p) ^ 2 = 2 ^ (2 * p) := by rw [← pow_mul, mul_comm]
  have e3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← pow_mul, mul_comm]
  rw [← e2, ← e3]
  zify [hx]
  ring

lemma key (p t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ht : t.Prime) (ht3 : 3 < t)
    (h : t ∣ 2 ^ (2 * p) - 2 ^ p + 1) : p < t := by
  haveI := Fact.mk ht
  have h3p : t ∣ 2 ^ (3 * p) + 1 := by
    rw [fac p (by omega)]; exact dvd_mul_of_dvd_right h _
  have hz : ((2 : ZMod t)) ^ (3 * p) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ t).2 h3p
    push_cast at this; exact this
  have hx : (2 : ZMod t) ^ (3 * p) = -1 := eq_neg_of_add_eq_zero_left hz
  have hx0 : (2 : ZMod t) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hx
    have : (1 : ZMod t) = 0 := by
      have := congrArg Neg.neg hx; simpa using this.symm
    exact one_ne_zero this
  by_contra hle
  push_neg at hle
  have h6p : (2 : ZMod t) ^ (6 * p) = 1 := by
    have : (2 : ZMod t) ^ (6 * p) = ((2 : ZMod t) ^ (3 * p)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [this, hx]; norm_num
  have hd6 : orderOf (2 : ZMod t) ∣ 6 * p := orderOf_dvd_of_pow_eq_one h6p
  have hdt : orderOf (2 : ZMod t) ∣ t - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hpos : 0 < orderOf (2 : ZMod t) := Nat.pos_of_dvd_of_pos hd6 (by omega) |> fun _ => by
    exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨6 * p, by omega, h6p⟩)
  have hlt : orderOf (2 : ZMod t) < p := by
    have := Nat.le_of_dvd (by omega) hdt; omega
  have hcop : Nat.Coprime (orderOf (2 : ZMod t)) p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hh; have := Nat.le_of_dvd hpos hh; omega
  have hd : orderOf (2 : ZMod t) ∣ 6 := hcop.dvd_of_dvd_mul_right hd6
  have h6 : (2 : ZMod t) ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases hp.eq_two_or_odd' with h2 | ⟨k, hk⟩
    · omega
    · exact ⟨k, hk⟩
  have h3 : (2 : ZMod t) ^ 3 = -1 := by
    rw [← hx, hk]
    have : (2 : ZMod t) ^ (3 * (2 * k + 1)) = ((2 : ZMod t) ^ 6) ^ k * 2 ^ 3 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [this, h6]; simp
  have h9 : ((9 : ℕ) : ZMod t) = 0 := by
    have : (2 : ZMod t) ^ 3 + 1 = 0 := by rw [h3]; ring
    push_cast
    linear_combination this
  have hd9 := (ZMod.natCast_eq_zero_iff _ t).1 h9
  have : t ∣ 3 := ht.dvd_of_dvd_pow (n := 2) (by norm_num; exact hd9)
  have := Nat.le_of_dvd (by norm_num) this
  omega

end OMA.Aux_H2

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1.H2 := by
  intro p t hp hp5 ht ht3 h
  exact OMA.Aux_H2.key p t hp hp5 ht ht3 h
