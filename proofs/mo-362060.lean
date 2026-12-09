import OMAStatements.S_mo_362060
import Mathlib


open Polynomial in
theorem Y362060_Fmonic (m : ℕ) (v : Fin m → ℂ) : (OMA.S_mo_362060.factors m v).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))

open Polynomial in
theorem Y362060_Fdeg (m : ℕ) (v : Fin m → ℂ) : (OMA.S_mo_362060.factors m v).natDegree = m := by
  unfold OMA.S_mo_362060.factors
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
  simp [natDegree_X_sub_C]

open Polynomial in
theorem Y362060_cpdeg (n m : ℕ) (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (OMA.S_mo_362060.criticalPart n m v).natDegree = m := by
  have hF := Y362060_Fmonic m v
  have hFd := Y362060_Fdeg m v
  have hle : (OMA.S_mo_362060.criticalPart n m v).natDegree ≤ m := by
    unfold OMA.S_mo_362060.criticalPart
    apply natDegree_add_le_of_degree_le
    · exact natDegree_C_mul_le _ _ |>.trans hFd.le
    · apply (natDegree_mul_le).trans
      have h1 := natDegree_derivative_le (OMA.S_mo_362060.factors m v)
      rw [natDegree_X]
      rw [hFd] at h1
      omega
  apply natDegree_eq_of_le_of_coeff_ne_zero hle
  unfold OMA.S_mo_362060.criticalPart
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
  have hc : (OMA.S_mo_362060.factors (j + 1) v).coeff (j + 1) = 1 := by
    have := hF.coeff_natDegree; rw [hFd] at this; exact this
  rw [hc]
  have : ((n - (j + 1) : ℕ) : ℂ) * 1 + 1 * ((j : ℂ) + 1) = (n : ℂ) := by
    rw [Nat.cast_sub hmn.le]; push_cast; ring
  rw [this]
  exact_mod_cast (by omega : n ≠ 0)

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hcpd := Y362060_cpdeg n m v hm hmn
  have hcp0 : OMA.S_mo_362060.criticalPart n m v ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hcpd; omega
  refine ⟨?_, ?_, ?_⟩
  · exact monic_multiset_prod_of_monic _ _ (fun w _ => monic_X_sub_C _)
  · unfold OMA.S_mo_362060.criticalValues
    rw [natDegree_multiset_prod_of_monic _ (by
      intro f hf
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hf
      exact monic_X_sub_C _)]
    rw [Multiset.map_map]
    simp only [Function.comp_def, natDegree_X_sub_C, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one]
    rw [IsAlgClosed.card_roots_eq_natDegree, hcpd]
  · intro z hz
    obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    set F := OMA.S_mo_362060.factors m v
    set P := OMA.S_mo_362060.basePoly n m v
    set cp := OMA.S_mo_362060.criticalPart n m v
    have hP : P = X ^ (k + 1) * F := by
      simp only [P, OMA.S_mo_362060.basePoly, hk]; rfl
    have hcp : cp = C (((k + 1 : ℕ)) : ℂ) * F + X * derivative F := by
      simp only [cp, OMA.S_mo_362060.criticalPart, hk]; rfl
    have hdP : derivative P = X ^ k * cp := by
      rw [hP, hcp, derivative_mul, derivative_X_pow]
      simp only [Nat.add_sub_cancel]
      rw [C_eq_natCast]
      ring
    have hzn : z ^ n ≠ 0 := pow_ne_zero _ hz
    have hroot : ∀ w, (OMA.S_mo_362060.shiftedPoly n m v z).IsRoot w ↔ P.eval w = z ^ n := by
      intro w
      simp only [OMA.S_mo_362060.shiftedPoly, IsRoot, eval_sub, eval_C, sub_eq_zero, P]
    have hder : ∀ w, (OMA.S_mo_362060.shiftedPoly n m v z).derivative.IsRoot w ↔
        (derivative P).IsRoot w := by
      intro w
      simp only [OMA.S_mo_362060.shiftedPoly, derivative_sub, derivative_C, sub_zero, P]
    have hval : (OMA.S_mo_362060.criticalValues n m v).eval (z ^ n) =
        ((cp.roots.map fun w => z ^ n - P.eval w)).prod := by
      unfold OMA.S_mo_362060.criticalValues
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro w _
      simp [P, cp]
    rw [hval]
    constructor
    · intro H h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨w, hw, hw0⟩ := h0
      rw [mem_roots hcp0] at hw
      apply H w ((hroot w).2 (by linear_combination -hw0))
      rw [hder w, IsRoot, hdP, eval_mul]
      rw [IsRoot] at hw
      rw [hw, mul_zero]
    · intro H w hw hd
      rw [hroot w] at hw
      rw [hder w, IsRoot, hdP, eval_mul] at hd
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [hP] at hw
        simp at hw
        exact hzn hw.symm
      have hcpw : cp.eval w = 0 := by
        rcases mul_eq_zero.1 hd with h | h
        · exact absurd (pow_eq_zero_iff'.1 (by simpa using h)).1 hw0
        · exact h
      apply H
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
      exact ⟨w, (mem_roots hcp0).2 hcpw, by rw [hw, sub_self]⟩
