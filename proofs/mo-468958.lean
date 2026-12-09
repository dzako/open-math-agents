import OMAStatements.S_mo_468958
import Mathlib

open MvPolynomial

namespace OMA.S_mo_468958

section Proof

private lemma fin2_finsupp_eq {m₁ m₂ : Fin 2 →₀ ℕ}
    (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) : m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma coeff_f1_g_pow (a b d b0 : ℕ) (ha : a ≤ d) :
    coeff (Finsupp.single 0 (2 * b0) + Finsupp.single 1 (2 * d))
      ((X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ^ a * X 0 ^ (2 * b)) =
    if a = d ∧ b = b0 then 1 else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      coeff (Finsupp.single 0 (2 * b0) + Finsupp.single 1 (2 * d))
        ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ k * (X 1 ^ 2) ^ (a - k) *
          ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) * X 0 ^ (2 * b)) =
      if k = 0 ∧ a = d ∧ b = b0 then 1 else 0 := by
    intro k hk
    have hkle : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow2 : (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ k * (X 1 ^ 2) ^ (a - k) *
        ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) * X 0 ^ (2 * b) =
        C (a.choose k : ZMod 2) *
          monomial (Finsupp.single 0 (k + 2 * b) + Finsupp.single 1 (2 * (a - k))) 1 := by
      rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial]
      have h1 : (monomial (Finsupp.single 0 k) (1 : ZMod 2)) *
          monomial (Finsupp.single 1 (2 * (a - k))) 1 *
          ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) *
          monomial (Finsupp.single 0 (2 * b)) 1 =
          C (a.choose k : ZMod 2) *
            ((monomial (Finsupp.single 0 k) 1 * monomial (Finsupp.single 0 (2 * b)) 1) *
              monomial (Finsupp.single 1 (2 * (a - k))) 1) := by
        rw [map_natCast]; ring
      rw [h1, monomial_mul, monomial_mul, ← Finsupp.single_add]
      simp
    rw [hpow2, coeff_C_mul, coeff_monomial]
    by_cases hcond : k = 0 ∧ a = d ∧ b = b0
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp
    · rw [if_neg hcond]
      have hne : Finsupp.single (0 : Fin 2) (k + 2 * b) + Finsupp.single 1 (2 * (a - k)) ≠
          Finsupp.single 0 (2 * b0) + Finsupp.single 1 (2 * d) := by
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
        apply hcond
        refine ⟨by omega, by omega, by omega⟩
      rw [if_neg hne, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : a = d ∧ b = b0
  · rcases hcond with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro k _
    have hnot : ¬ (k = 0 ∧ a = d ∧ b = b0) := fun ⟨_, ha', hb'⟩ => hcond ⟨ha', hb'⟩
    rw [if_neg hnot]

private lemma coeff_f1_h_pow (a b d b0 : ℕ) (ha : a ≤ d) :
    coeff (Finsupp.single 0 d + Finsupp.single 1 (4 * b0))
      ((X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ^ a * X 1 ^ (4 * b)) =
    if a = d ∧ b = b0 then 1 else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      coeff (Finsupp.single 0 d + Finsupp.single 1 (4 * b0))
        ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ k * (X 1 ^ 2) ^ (a - k) *
          ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) * X 1 ^ (4 * b)) =
      if k = a ∧ a = d ∧ b = b0 then 1 else 0 := by
    intro k hk
    have hkle : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow2 : (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ k * (X 1 ^ 2) ^ (a - k) *
        ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) * X 1 ^ (4 * b) =
        C (a.choose k : ZMod 2) *
          monomial (Finsupp.single 0 k + Finsupp.single 1 (2 * (a - k) + 4 * b)) 1 := by
      rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial]
      have h1 : (monomial (Finsupp.single 0 k) (1 : ZMod 2)) *
          monomial (Finsupp.single 1 (2 * (a - k))) 1 *
          ((a.choose k : ℕ) : MvPolynomial (Fin 2) (ZMod 2)) *
          monomial (Finsupp.single 1 (4 * b)) 1 =
          C (a.choose k : ZMod 2) *
            (monomial (Finsupp.single 0 k) 1 *
              (monomial (Finsupp.single 1 (2 * (a - k))) 1 *
                monomial (Finsupp.single 1 (4 * b)) 1)) := by
        rw [map_natCast]; ring
      rw [h1, monomial_mul, monomial_mul, ← Finsupp.single_add]
      simp
    rw [hpow2, coeff_C_mul, coeff_monomial]
    by_cases hcond : k = a ∧ a = d ∧ b = b0
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp
    · rw [if_neg hcond]
      have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (2 * (a - k) + 4 * b) ≠
          Finsupp.single 0 d + Finsupp.single 1 (4 * b0) := by
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
        apply hcond
        refine ⟨by omega, by omega, by omega⟩
      rw [if_neg hne, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : a = d ∧ b = b0
  · rcases hcond with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka]
    · intro ha'; exfalso; exact ha' (Finset.mem_range.mpr (Nat.lt_succ_self _))
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro k _
    have hnot : ¬ (k = a ∧ a = d ∧ b = b0) := fun ⟨_, ha', hb'⟩ => hcond ⟨ha', hb'⟩
    rw [if_neg hnot]

private lemma aeval_expand (v : Fin 2 → MvPolynomial (Fin 2) (ZMod 2))
    (p : MvPolynomial (Fin 2) (ZMod 2)) :
    aeval v p = ∑ m ∈ p.support, C (p.coeff m) * (v 0 ^ m 0 * v 1 ^ m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_two]

private theorem solution_aux :
    AlgebraicIndependent (ZMod 2) ![f1, g] ∧ AlgebraicIndependent (ZMod 2) ![f1, h] ∧
      ¬ AlgebraicIndependent (ZMod 2) ![f1, f2] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
    obtain ⟨m0, hm0, hmax⟩ := p.support.exists_max_image (fun m => m 0) hne
    have hc := congrArg (coeff (Finsupp.single 0 (2 * m0 1) + Finsupp.single 1 (2 * m0 0))) hp
    rw [aeval_expand, coeff_sum, coeff_zero] at hc
    have hsum : (∑ m ∈ p.support,
        coeff (Finsupp.single 0 (2 * m0 1) + Finsupp.single 1 (2 * m0 0))
          (C (p.coeff m) * (![f1, g] 0 ^ m 0 * ![f1, g] 1 ^ m 1))) = p.coeff m0 := by
      rw [Finset.sum_eq_single m0]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f1, g, ← pow_mul, coeff_C_mul]
        rw [coeff_f1_g_pow (m0 0) (m0 1) (m0 0) (m0 1) le_rfl]
        simp
      · intro m hm hmne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f1, g, ← pow_mul, coeff_C_mul]
        rw [coeff_f1_g_pow (m 0) (m 1) (m0 0) (m0 1) (hmax m hm)]
        have hnot : ¬ (m 0 = m0 0 ∧ m 1 = m0 1) := fun ⟨h0, h1⟩ => hmne (fin2_finsupp_eq h0 h1)
        rw [if_neg hnot, mul_zero]
      · intro hnot; exact absurd hm0 hnot
    rw [hsum] at hc
    exact (MvPolynomial.mem_support_iff.mp hm0) hc
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
    obtain ⟨m0, hm0, hmax⟩ := p.support.exists_max_image (fun m => m 0) hne
    have hc := congrArg (coeff (Finsupp.single 0 (m0 0) + Finsupp.single 1 (4 * m0 1))) hp
    rw [aeval_expand, coeff_sum, coeff_zero] at hc
    have hsum : (∑ m ∈ p.support,
        coeff (Finsupp.single 0 (m0 0) + Finsupp.single 1 (4 * m0 1))
          (C (p.coeff m) * (![f1, h] 0 ^ m 0 * ![f1, h] 1 ^ m 1))) = p.coeff m0 := by
      rw [Finset.sum_eq_single m0]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f1, h, ← pow_mul, coeff_C_mul]
        rw [coeff_f1_h_pow (m0 0) (m0 1) (m0 0) (m0 1) le_rfl]
        simp
      · intro m hm hmne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f1, h, ← pow_mul, coeff_C_mul]
        rw [coeff_f1_h_pow (m 0) (m 1) (m0 0) (m0 1) (hmax m hm)]
        have hnot : ¬ (m 0 = m0 0 ∧ m 1 = m0 1) := fun ⟨h0, h1⟩ => hmne (fin2_finsupp_eq h0 h1)
        rw [if_neg hnot, mul_zero]
      · intro hnot; exact absurd hm0 hnot
    rw [hsum] at hc
    exact (MvPolynomial.mem_support_iff.mp hm0) hc
  · intro hind
    let p : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 + X 1
    have hp0 : aeval ![f1, f2] p = 0 := by
      simp only [p, f1, f2, g, h, map_add, map_pow, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        rw [← map_ofNat C 2]
        have hz : (2 : ZMod 2) = 0 := rfl
        rw [hz, map_zero]
      linear_combination (X 0 ^ 2 + X 0 * X 1 ^ 2 + X 1 ^ 4) * h2
    have hpz : p = 0 := algebraicIndependent_iff.mp hind p hp0
    have hcoeff := congrArg (coeff (Finsupp.single (1 : Fin 2) 1)) hpz
    have h1 : coeff (Finsupp.single (1 : Fin 2) 1) p = 1 := by
      simp only [p, coeff_add, coeff_X, X_pow_eq_monomial, coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp at h0
      simp [hne]
    rw [h1, coeff_zero] at hcoeff
    exact one_ne_zero hcoeff

end Proof

end OMA.S_mo_468958

theorem OMA.solution : type_of% @OMA.S_mo_468958.main := OMA.S_mo_468958.solution_aux
