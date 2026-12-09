import OMAStatements.S_mo_208017

open OMA.S_mo_208017
open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP heq
  have hLHS : ((DirectSum.of Level11Form 4 C) ^ 2) 8 = C.pow 2 := by
    rw [ModularForm.directSum_of_pow]
    have h8 : ((2 : ℕ) : ℤ) * 4 = 8 := by norm_num
    simpa [h8] using DirectSum.of_eq_same (β := Level11Form) (8 : ℤ) (C.pow 2)
  have hLHS_ne : ((DirectSum.of Level11Form 4 C) ^ 2) 8 ≠ 0 := by
    rw [hLHS]
    intro h0
    apply hC
    ext τ
    have hτ : (C.pow 2) τ = 0 := congrArg (fun f : Level11Form 8 => f τ) h0
    have hsq : C τ ^ 2 = 0 := by
      have h1 : (C.pow 2) τ = C τ ^ 2 := congrFun (ModularForm.coe_pow C 2) τ
      rw [← h1]
      exact hτ
    exact sq_eq_zero_iff.mp hsq
  have hRHS : (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) 8 = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    change (DirectSum.component ℤ ℤ Level11Form 8)
      (∑ d ∈ P.support,
        (algebraMap ℂ (⨁ (i : ℤ), Level11Form i)) (MvPolynomial.coeff d P) *
          ∏ i, (DirectSum.of Level11Form 2) (φ i) ^ d i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg : d 0 + d 1 ≤ 2 := by
      have hsum : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      rw [hP, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
      exact hsum
    have hprod : (∏ i : Fin 2, (DirectSum.of Level11Form 2 (φ i)) ^ d i) =
        DirectSum.of Level11Form ((d 0 : ℤ) * 2 + (d 1 : ℤ) * 2)
          ((φ 0).pow (d 0) |>.mul ((φ 1).pow (d 1))) := by
      rw [Fin.prod_univ_two, ModularForm.directSum_of_pow, ModularForm.directSum_of_pow,
        DirectSum.of_mul_of]
      rfl
    have hne : ((d 0 : ℤ) * 2 + (d 1 : ℤ) * 2) ≠ 8 := by omega
    have hcomp :
        (algebraMap ℂ (⨁ k : ℤ, Level11Form k) (MvPolynomial.coeff d P) *
          ∏ i : Fin 2, (DirectSum.of Level11Form 2 (φ i)) ^ d i) 8 = 0 := by
      rw [hprod, ← Algebra.smul_def, DirectSum.smul_apply,
        DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
    exact hcomp
  have h8eq := congrArg (fun x : ⨁ k : ℤ, Level11Form k => x 8) heq
  rw [hRHS] at h8eq
  exact hLHS_ne h8eq
