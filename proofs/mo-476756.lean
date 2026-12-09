import OMAStatements.S_mo_476756

namespace OMA.S_mo_476756

open Polynomial
open scoped BigOperators

private lemma polynomial_natDegree {K : Type*} [Field K] (S : Finset K) :
    (polynomial S).natDegree = S.card := by
  dsimp only [polynomial]
  rw [Polynomial.natDegree_prod _ _ fun a _ => Polynomial.X_sub_C_ne_zero a]
  simp [Polynomial.natDegree_X_sub_C]

private lemma polynomial_eval_eq_zero_iff {K : Type*} [Field K] (S : Finset K) (x : K) :
    (polynomial S).eval x = 0 ↔ x ∈ S := by
  dsimp only [polynomial]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma polynomial_ne_zero {K : Type*} [Field K] (S : Finset K) :
    polynomial S ≠ 0 := by
  dsimp only [polynomial]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero a

private lemma w_main :
    ∀ (K : Type) [Field K] (n : ℕ) (S : Fin (n+1) → Finset K),
      (∀ j, (S j).card = n) →
      (∀ j : Fin (n+1), j ≠ 0 → ∃ a : K, a ∉ S j ∧ ∀ i < j, a ∈ S i) →
      (Matrix.of (fun i j : Fin (n+1) => (polynomial (S j)).coeff i)).det ≠ 0 := by
  intro K _ n S hcard hcond
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => (polynomial (S j)).coeff i
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpoly_zero : ∑ j : Fin (n + 1), C (v j) * polynomial (S j) = 0 := by
    ext k
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul]
    by_cases hk : k < n + 1
    · have hk' := congrFun hv_mul ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hk'
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hdeg : (polynomial (S j)).natDegree < k := by
        rw [polynomial_natDegree, hcard j]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  have hv_zero : ∀ j : Fin (n + 1), v j = 0 := by
    intro j
    have hdown : ∀ m : ℕ, m ≤ n + 1 → ∀ j : Fin (n + 1), n + 1 - m ≤ j.val → v j = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ j hj; omega
      | succ m ih =>
        intro hm j hj
        by_cases hgt : n + 1 - m ≤ j.val
        · exact ih (by omega) j hgt
        · have hjeq : j.val = n - m := by omega
          by_cases hj0 : j = 0
          · have hrest : ∑ i : Fin (n + 1), C (v i) * polynomial (S i) = C (v j) * polynomial (S j) := by
              rw [Finset.sum_eq_single j]
              · intro i _ hij
                have hival : n + 1 - m ≤ i.val := by
                  have h0 : j.val = 0 := by rw [hj0]; rfl
                  have : i.val ≠ 0 := fun h => hij (Fin.ext (by omega))
                  omega
                rw [ih (by omega) i hival, map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [hrest] at hpoly_zero
            rcases mul_eq_zero.mp hpoly_zero with hc | hp
            · exact Polynomial.C_eq_zero.mp hc
            · exact absurd hp (polynomial_ne_zero (S j))
          · obtain ⟨a, ha_not, ha_in⟩ := hcond j hj0
            have heval := congrArg (Polynomial.eval a) hpoly_zero
            rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at heval
            have hsingle : ∑ i : Fin (n + 1), (C (v i) * polynomial (S i)).eval a =
                v j * (polynomial (S j)).eval a := by
              rw [Finset.sum_eq_single j]
              · simp [Polynomial.eval_mul, Polynomial.eval_C]
              · intro i _ hij
                simp only [Polynomial.eval_mul, Polynomial.eval_C]
                rcases lt_or_gt_of_ne hij with hlt | hgt'
                · rw [(polynomial_eval_eq_zero_iff (S i) a).mpr (ha_in i hlt), mul_zero]
                · have hival : n + 1 - m ≤ i.val := by
                    have : j.val < i.val := hgt'
                    omega
                  rw [ih (by omega) i hival, zero_mul]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [hsingle] at heval
            rcases mul_eq_zero.mp heval with hvj | hpj
            · exact hvj
            · exact absurd ((polynomial_eval_eq_zero_iff (S j) a).mp hpj) ha_not
    exact hdown (n + 1) le_rfl j (by omega)
  exact hv_ne (funext hv_zero)

end OMA.S_mo_476756

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := OMA.S_mo_476756.w_main
