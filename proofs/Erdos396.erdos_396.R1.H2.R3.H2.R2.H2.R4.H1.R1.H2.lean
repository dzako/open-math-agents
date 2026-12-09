import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1.H2 := by
  intro m p hm hp hpd hnd u
  have hp1 : 1 < p := hp.one_lt
  set e := padicValNat p m with he
  have hpe : p ^ e * u = m := by
    have := Nat.ordProj_mul_ordCompl_eq_self m p
    simpa [he, u, Nat.factorization_def m hp] using this
  have hcb0 : Nat.centralBinom m ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hA : e ≤ (Nat.centralBinom m).factorization p := by
    have hg0 : Nat.gcd m (Nat.centralBinom m) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
    have h0 := Nat.factorization_eq_zero_of_not_dvd hnd
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _)] at h0
    simp only [Finsupp.coe_tsub, Pi.sub_apply] at h0
    have h1 : (Nat.gcd m (Nat.centralBinom m)).factorization p ≤ (Nat.centralBinom m).factorization p :=
      (Nat.factorization_le_iff_dvd hg0 hcb0).2 (Nat.gcd_dvd_right _ _) p
    have h2 : e = m.factorization p := by rw [he, Nat.factorization_def m hp]
    omega
  have hB : (Nat.centralBinom m).factorization p =
      ((Ico 1 (Nat.log p (2 * m) + 1)).filter fun i => p ^ i ≤ 2 * (m % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [show 2 * m - m = m by omega]
    omega
  have hbig : ∀ i, p ^ i ≤ 2 * (m % p ^ i) → e < i := by
    intro i hi3
    by_contra hle
    push_neg at hle
    have hdv : p ^ i ∣ m := by
      rw [← hpe]
      exact (pow_dvd_pow p hle).trans (dvd_mul_right _ _)
    rw [Nat.mod_eq_zero_of_dvd hdv] at hi3
    have : 0 < p ^ i := by positivity
    omega
  refine hA.trans (hB ▸ ?_)
  apply Finset.card_le_card_of_injOn (fun i => i - e)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hi ⊢
    obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hi
    have hie : e < i := hbig i hi3
    have hpi : p ^ i = p ^ e * p ^ (i - e) := by rw [← pow_add]; congr 1; omega
    have hmod : m % p ^ i = p ^ e * (u % p ^ (i - e)) := by
      rw [hpi, ← hpe]
      exact Nat.mul_mod_mul_left _ _ _
    have hle : p ^ (i - e) ≤ 2 * (u % p ^ (i - e)) := by
      rw [hmod, hpi] at hi3
      have hpos : 0 < p ^ e := by positivity
      nlinarith
    have hlt : u % p ^ (i - e) ≤ u := Nat.mod_le _ _
    have hj : i - e < p ^ (i - e) := Nat.lt_pow_self hp1
    exact ⟨⟨by omega, by omega⟩, hle⟩
  · intro a ha b hb h
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at ha hb
    have hae := hbig a ha.2
    have hbe := hbig b hb.2
    simp only at h
    omega
