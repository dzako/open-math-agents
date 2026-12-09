import OMAStatements.S_mo_339061
import Mathlib

namespace OMA.Aux339061

open OMA.S_mo_339061

lemma φ_X (k : ℕ) : (MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ)))
    (MvPolynomial.X k : MvPolynomial ℕ ℤ) = Polynomial.X := by
  simp

lemma D_X (k : ℕ) : D (MvPolynomial.X k) = MvPolynomial.X (k + 1) := by
  unfold D
  rw [MvPolynomial.mkDerivation_X]

lemma φ_D (P : MvPolynomial ℕ ℤ) :
    (MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) (D P) = Polynomial.X * Polynomial.derivative ((MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : D (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact D.map_algebraMap a
    rw [h1, map_zero]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    have h1 : D (p * MvPolynomial.X k) = p * MvPolynomial.X (k + 1) + MvPolynomial.X k * D p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_X]
    rw [h1, map_add, map_mul, map_mul, map_mul, φ_X, φ_X, hp, Polynomial.derivative_mul,
      Polynomial.derivative_X]
    ring

lemma φ_T (P : MvPolynomial ℕ ℤ) :
    (MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) (T P) = Polynomial.X ^ 2 * Polynomial.derivative ((MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) P) := by
  unfold T
  rw [map_mul, φ_X, φ_D]
  ring

lemma φ_iter (n : ℕ) : (MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) (T^[n] (MvPolynomial.X 0)) =
    Polynomial.C (n.factorial : ℤ) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero => simp [φ_X]
  | succ n ih =>
    rw [Function.iterate_succ_apply', φ_T, ih, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, Nat.factorial_succ]
    simp only [Nat.cast_mul, Nat.cast_succ, map_mul, map_add, map_one]
    ring

lemma eval_eq (P : MvPolynomial ℕ ℤ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) P = Polynomial.eval 1 ((MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, φ_X]
    simp

end OMA.Aux339061

theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  rw [OMA.Aux339061.eval_eq, OMA.Aux339061.φ_iter]
  simp
