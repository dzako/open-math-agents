import OMAReductions.R_mo_243771_R1_H2_R1
-- Step mo-243771.R1.H2.R1.H3: hypothesis H3 of reduction mo-243771.R1.H2.R1
-- Credit: @lennyRug

namespace OMA.P_mo_243771_R1_H2_R1_H3

open Finset

lemma half_fact (p h : ℕ) [Fact p.Prime] (hp : p = 2 * h + 1) :
    ((h.factorial : ℕ) : ZMod p) * ((-1) ^ h * ((h.factorial : ℕ) : ZMod p)) = -1 := by
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have h1 : (p - 1).factorial = ∏ x ∈ Ico 1 p, x := by
    have := Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [show p - 1 + 1 = p by omega] at this
    exact this.symm
  have h2 : h.factorial = ∏ x ∈ Ico 1 (h + 1), x := (Finset.prod_Ico_id_eq_factorial h).symm
  have hsplit : (∏ x ∈ Ico 1 (h + 1), (x : ZMod p)) * (∏ x ∈ Ico (h + 1) p, (x : ZMod p))
      = ∏ x ∈ Ico 1 p, (x : ZMod p) :=
    Finset.prod_Ico_consecutive (fun x : ℕ => (x : ZMod p)) (by omega) (by omega)
  have hrefl : ∏ j ∈ Ico 1 (h + 1), (((p - j : ℕ)) : ZMod p)
      = ∏ j ∈ Ico (h + 1) p, (j : ZMod p) := by
    have := Finset.prod_Ico_reflect (fun x : ℕ => (x : ZMod p)) 1 (m := h + 1) (n := p)
      (by omega)
    rw [show p + 1 - (h + 1) = h + 1 by omega, show p + 1 - 1 = p by omega] at this
    exact this
  have hneg : ∏ j ∈ Ico 1 (h + 1), (((p - j : ℕ)) : ZMod p)
      = (-1) ^ h * ∏ j ∈ Ico 1 (h + 1), (j : ZMod p) := by
    have hc : (Ico 1 (h + 1)).card = h := by simp
    have hpn := Finset.prod_neg (s := Ico 1 (h + 1)) (f := fun j : ℕ => (j : ZMod p))
    rw [hc] at hpn
    rw [← hpn]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjp : j ≤ p := by
      have := (Finset.mem_Ico.mp hj).2
      omega
    rw [Nat.cast_sub hjp, ZMod.natCast_self, zero_sub]
  rw [h1, Nat.cast_prod, ← hsplit, ← hrefl, hneg] at hw
  rw [h2, Nat.cast_prod]
  exact hw

lemma cast_pm_one (p q : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp2 : p % 2 = 1) (hq : q.Prime)
    (hqp : q < p) : (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1 := by
  constructor
  · intro h
    have h1 : (q : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt (by omega)] at h1
    exact hq.one_lt.ne' h1
  · intro h
    have h1 : ((q + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : q = p - 1 := by omega
    have h4 : q = 2 := by
      rcases hq.eq_one_or_self_of_dvd 2 (by omega) with h5 | h5
      · omega
      · exact h5.symm
    omega

end OMA.P_mo_243771_R1_H2_R1_H3

open OMA.P_mo_243771_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_mo_243771_R1_H2_R1.H3 := by
  intro p q k hp hp5 hp4 hq hqp hk hdisj
  haveI := Fact.mk hp
  by_contra hnot
  have hkh : k = (p - 1) / 2 := by omega
  have hpk : p = 2 * k + 1 := by omega
  have hkodd : k % 2 = 1 := by omega
  have hF := half_fact p k hpk
  have hneg1 : ((-1 : ZMod p)) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hkodd)
  have hpos1 : ((-1 : ZMod p)) ^ (k + 1) = 1 :=
    Even.neg_one_pow (by rw [Nat.even_iff]; omega)
  rw [hneg1] at hF
  have hFF : ((k.factorial : ℕ) : ZMod p) * ((k.factorial : ℕ) : ZMod p) = 1 := by
    linear_combination -hF
  obtain ⟨hne1, hne2⟩ := cast_pm_one p q hp5 (by omega) hq hqp
  rcases mul_self_eq_one_iff.mp hFF with hF1 | hF1
  · rcases hdisj with ⟨_, hmod⟩ | hmul
    · have := (ZMod.natCast_eq_natCast_iff q k.factorial p).mpr hmod
      rw [hF1] at this
      exact hne1 this
    · rw [hpos1, hF1, mul_one] at hmul
      exact hne1 hmul
  · rcases hdisj with ⟨_, hmod⟩ | hmul
    · have := (ZMod.natCast_eq_natCast_iff q k.factorial p).mpr hmod
      rw [hF1] at this
      exact hne2 this
    · rw [hpos1, hF1] at hmul
      exact hne2 (by linear_combination -hmul)
