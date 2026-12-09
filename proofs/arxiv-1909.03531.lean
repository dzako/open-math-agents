import OMAStatements.S_arxiv_1909_03531
import Mathlib

namespace A190903531P

open Polynomial Matrix OMA.S_arxiv_1909_03531

theorem jacobi {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R[X]) :
    derivative M.det = ∑ j, (M.updateCol j (fun i => derivative (M i j))).det := by
  simp only [Matrix.det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  rw [derivative_prod_finset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [Matrix.updateCol_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

theorem exp_le (a j : ℕ) : exponent a j ≤ j := by
  unfold exponent; split_ifs <;> omega

theorem term_eval {R : Type*} [CommRing R] [CharZero R] {n : ℕ} (a : ℕ) (x θ : Fin n → R)
    (j : Fin n) :
    ((hookMatrix x θ a).updateCol j (fun i =>
        if j.val = 0 then 0 else ((exponent a j.val : ℕ) : R) * x i ^ (exponent a j.val - 1))).det =
      if j.val = a + 1 then ((a + 1 : ℕ) : R) * (hookMatrix x θ (a + 1)).det else 0 := by
  by_cases hj0 : j.val = 0
  · have : j.val ≠ a + 1 := by omega
    rw [if_neg this]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.updateCol_self, if_pos hj0]
  · simp only [if_neg hj0]
    set e := exponent a j.val with he
    by_cases hja : j.val = a + 1
    · rw [if_pos hja]
      have he' : e = a + 1 := by rw [he]; unfold exponent; split_ifs <;> omega
      have hcol : (fun i => ((e : ℕ) : R) * x i ^ (e - 1)) =
          ((a + 1 : ℕ) : R) • (fun i => x i ^ a) := by
        funext i
        rw [he']
        simp
      rw [hcol, det_updateCol_smul]
      congr 2
      ext i k
      by_cases hk : k = j
      · subst hk
        rw [Matrix.updateCol_self]
        simp only [hookMatrix, exponent, hja]
        simp
      · rw [Matrix.updateCol_ne hk]
        simp only [hookMatrix]
        split_ifs with h0
        · rfl
        · congr 1
          have hk' : k.val ≠ a + 1 := fun h => hk (Fin.ext (by omega))
          unfold exponent
          split_ifs <;> omega
    · rw [if_neg hja]
      by_cases he0 : e = 0
      · apply Matrix.det_eq_zero_of_column_eq_zero j
        intro i
        rw [Matrix.updateCol_self, he0]
        simp
      · -- find another column with exponent e - 1
        have hjn : j.val < n := j.isLt
        have hele : e ≤ j.val := exp_le a j.val
        obtain ⟨j', hj'0, hj'e, hj'ne⟩ : ∃ j' : Fin n, j'.val ≠ 0 ∧ exponent a j'.val = e - 1 ∧ j' ≠ j := by
          by_cases hlt : e - 1 < a
          · refine ⟨⟨e, by omega⟩, by simp; omega, ?_, ?_⟩
            · show exponent a e = e - 1
              unfold exponent; split_ifs <;> omega
            · intro h
              have hv : e = j.val := congrArg Fin.val h
              have he2 : e = exponent a j.val := he
              unfold exponent at he2
              split_ifs at he2 <;> omega
          · have hgt : a < e - 1 := by
              rcases Nat.lt_or_ge a (e - 1) with h | h
              · exact h
              · exfalso
                have : e = a + 1 := by omega
                apply hja
                rw [he] at this
                unfold exponent at this
                split_ifs at this <;> omega
            refine ⟨⟨e - 1, by omega⟩, by simp; omega, ?_, ?_⟩
            · show exponent a (e - 1) = e - 1
              unfold exponent; split_ifs <;> omega
            · intro h
              have hv : e - 1 = j.val := congrArg Fin.val h
              omega
        have hcol : (fun i => ((e : ℕ) : R) * x i ^ (e - 1)) =
            ((e : ℕ) : R) • (fun i => hookMatrix x θ a i j') := by
          funext i
          simp only [hookMatrix, if_neg hj'0, hj'e, Pi.smul_apply, smul_eq_mul]
        rw [hcol, det_updateCol_smul]
        rw [Matrix.det_zero_of_column_eq (Ne.symm hj'ne) (fun k => ?_), mul_zero]
        rw [Matrix.updateCol_self, Matrix.updateCol_ne hj'ne]

end A190903531P

open Polynomial Matrix OMA.S_arxiv_1909_03531 A190903531P in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ M
  have hmap : M.map (Polynomial.eval 0) = hookMatrix x θ a.val := by
    ext i j
    simp only [M, Matrix.map_apply, hookMatrix]
    split_ifs <;> simp
  rw [jacobi, Polynomial.eval_finsetSum]
  have hterm : ∀ j : Fin n,
      Polynomial.eval 0 (M.updateCol j (fun i => derivative (M i j))).det =
        ((hookMatrix x θ a.val).updateCol j (fun i =>
          if j.val = 0 then 0 else
            ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
              x i ^ (exponent a.val j.val - 1))).det := by
    intro j
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateCol_self, Matrix.updateCol_self]
      simp only [M, hookMatrix]
      split_ifs with h0
      · simp
      · rw [derivative_pow]
        simp
    · rw [Matrix.updateCol_ne hk, Matrix.updateCol_ne hk]
      rw [← hmap]
      rfl
  simp_rw [hterm, term_eval]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.val + 1, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Fin.ext hb')
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    have := j.isLt
    omega
