import OMAStatements.S_mo_405292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p hp
  let f : ℕ → (MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) :=
    fun n => MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 0 ^ n]
  let g : ℕ → (MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) :=
    fun n => MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0 ^ n]
  let φ : ℕ → (MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) :=
    fun n => AlgEquiv.ofAlgHom (f n) (g n)
      (by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [f, g])
      (by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [f, g])
  refine Infinite.of_injective φ ?_
  intro m n hmn
  have hx1 : φ m (MvPolynomial.X 1) = φ n (MvPolynomial.X 1) := by rw [hmn]
  simp only [φ, AlgEquiv.ofAlgHom_apply, f, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
  have hpow : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ m =
      MvPolynomial.X 0 ^ n := add_left_cancel hx1
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial] at hpow
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) m)) hpow
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
  by_contra hne
  have hne_s : Finsupp.single (0 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) m := by
    intro hs
    have := DFunLike.congr_fun hs 0
    simp at this
    exact hne this.symm
  rw [if_neg hne_s] at hcoeff
  exact one_ne_zero hcoeff
