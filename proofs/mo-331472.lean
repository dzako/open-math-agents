import OMAStatements.S_mo_331472

/-!
# Proof of OMA.S_mo_331472.main

We prove that the divisor polynomial `∏ i, (X - C (z i))` is monic, invariant under
permutations of `Fin n`, and vanishes at `t : ℂ` if and only if `t = z i` for some `i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (z i)
  · intro σ
    simpa [OMA.S_mo_331472.divisorPolynomial] using
      Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    simp only [OMA.S_mo_331472.divisorPolynomial, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
