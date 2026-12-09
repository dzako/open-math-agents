import OMAReductions.R_mo_314392_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_mo_314392_R1.H1 := by
  classical
  intro k a ha
  let p (i : Fin (k+1)) : ℕ := Nat.nth Nat.Prime (k+1+i.val)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp (i : Fin (k+1)) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hbig (i j : Fin (k+1)) : j.val < p i := by
    have hb : k+1+i.val ≤ p i := hmono.id_le (k+1+i.val)
    omega
  have hpne {i j : Fin (k+1)} (hne : i ≠ j) : p i ≠ p j := by
    intro eq
    have h := hmono.injective eq
    exact hne (Fin.ext (Nat.add_left_cancel h))
  let d (i : Fin (k+1)) : ℕ := p i ^ (a i - 1)
  let q (i : Fin (k+1)) : ℕ := if 1 < a i then p i * d i else 1
  have dp (i : Fin (k+1)) : 0 < d i := pow_pos (hp i).pos _
  have qp (i : Fin (k+1)) : 0 < q i := by
    unfold q
    split <;> first | exact Nat.mul_pos (hp i).pos (dp i) | decide
  have qpow (i : Fin (k+1)) (h : 1 < a i) : q i = p i ^ a i := by
    simp only [q, if_pos h, d]
    conv_rhs => rw [show a i = a i - 1 + 1 by omega, pow_succ']
  have cop : Set.Pairwise (↑(univ : Finset (Fin (k+1)))) (fun i j => (q i).Coprime (q j)) := by
    intro i _ j _ hij
    by_cases hi : 1 < a i
    · by_cases hj : 1 < a j
      · rw [qpow i hi, qpow j hj]
        exact (((hp i).coprime_iff_not_dvd.mpr fun h => hpne hij
          ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h)).pow_left _).pow_right _
      · simp [q, hj]
    · simp [q, hi]
  let r (i : Fin (k+1)) := d i + q i - i.val
  let x := Nat.chineseRemainderOfFinset r q univ (fun i _ => (qp i).ne') cop
  let s : ℕ := x
  have hmod (i : Fin (k+1)) (hi : 1 < a i) : s+i.val ≡ d i [MOD q i] := by
    have hle : i.val ≤ d i + q i := by
      have hh : p i ≤ q i := by
        simp only [q, if_pos hi]
        exact Nat.le_mul_of_pos_right _ (dp i)
      exact (le_of_lt (hbig i i)).trans (hh.trans (Nat.le_add_left _ _))
    have h := (x.property i (mem_univ i)).add_right i.val
    change s+i.val ≡ (d i+q i-i.val)+i.val [MOD q i] at h
    rw [Nat.sub_add_cancel hle] at h
    exact h.trans Nat.add_modEq_right
  have dq (i : Fin (k+1)) : d i ∣ q i := by
    by_cases hi : 1 < a i
    · simp only [q, if_pos hi, dvd_mul_left]
    · have hzero : a i - 1 = 0 := by omega
      simp [d, q, hi, hzero]
  have ds (i : Fin (k+1)) : d i ∣ s+i.val := by
    by_cases hi : 1 < a i
    · exact ((hmod i hi).dvd_iff (dq i)).mpr (dvd_refl _)
    · have hzero : a i - 1 = 0 := by omega
      simp [d, hzero]
  let M := ∏ i : Fin (k+1), q i
  have MP : 0 < M := prod_pos fun i _ => qp i
  have dM (i : Fin (k+1)) : d i ∣ M := (dq i).trans (dvd_prod_of_mem q (mem_univ i))
  let c (i : Fin (k+1)) := (s+i.val)/d i
  let m (i : Fin (k+1)) := M/d i
  have hc (i : Fin (k+1)) : d i * c i = s+i.val := Nat.mul_div_cancel' (ds i)
  have hm (i : Fin (k+1)) : d i * m i = M := Nat.mul_div_cancel' (dM i)
  refine ⟨s,M,p,c,m,fun i => ⟨hp i, ?_, hc i, hm i⟩, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    have he := hm i
    rw [hz, mul_zero] at he
    exact MP.ne' he.symm
  · intro j
    apply Nat.Coprime.prod_right
    intro i _
    by_cases hi : 1 < a i
    · rw [qpow i hi]
      apply (hp i).coprime_pow_of_not_dvd
      by_cases eq : j = i
      · subst j
        have hs := hmod i hi
        rw [← hc i] at hs
        have hq : q i = d i * p i := by simp [q, hi, mul_comm]
        rw [hq] at hs
        have ht : d i * c i ≡ d i * 1 [MOD d i * p i] := by simpa only [mul_one] using hs
        have hz : c i ≡ 1 [MOD p i] := Nat.ModEq.mul_left_cancel' (dp i).ne' ht
        exact fun hd => (hp i).not_dvd_one ((hz.dvd_iff (dvd_refl _)).mp hd)
      · intro hd
        have hsj : p i ∣ s+j.val := by rw [← hc j]; exact hd.trans (dvd_mul_left _ _)
        have pd : p i ∣ d i := by
          have he : a i - 1 = (a i - 2) + 1 := by omega
          simp [d, he, pow_succ']
        have pq : p i ∣ q i := by simp [q, hi]
        have hsi := ((hmod i hi).dvd_iff pq).mpr pd
        have ha' := (Nat.modEq_zero_iff_dvd.mpr hsj).trans (Nat.modEq_zero_iff_dvd.mpr hsi).symm
        have hj' := Nat.ModEq.add_left_cancel' s ha'
        unfold Nat.ModEq at hj'
        rw [Nat.mod_eq_of_lt (hbig i j), Nat.mod_eq_of_lt (hbig i i)] at hj'
        exact eq (Fin.ext hj')
    · simp [q, hi]
