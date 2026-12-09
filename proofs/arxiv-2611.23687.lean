import OMAStatements.S_arxiv_2611_23687
import Mathlib

open OMA.S_arxiv_2611_23687 in
theorem P2611.polyshift {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (r : CentralField) (a : A)
    (ha : a * coeff RatFunc.X = (coeff RatFunc.X + algebraMap CentralField A r) * a)
    (p : Polynomial CentralField) :
    a * coeff (algebraMap (Polynomial CentralField) Coeff p) =
      coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r p)) * a := by
  have hmul : ∀ p q : Polynomial CentralField,
      a * coeff (algebraMap (Polynomial CentralField) Coeff p) = coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r p)) * a →
      a * coeff (algebraMap (Polynomial CentralField) Coeff q) = coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q)) * a →
      a * coeff (algebraMap (Polynomial CentralField) Coeff (p * q)) =
        coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r (p * q))) * a := by
    intro p q hp hq
    rw [map_mul, map_mul, Polynomial.taylor_mul, map_mul, map_mul, ← mul_assoc, hp, mul_assoc,
      hq, mul_assoc]
  have hC : ∀ c : CentralField, a * coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.C c)) =
      coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r (Polynomial.C c))) * a := by
    intro c
    rw [Polynomial.taylor_C, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    exact (Algebra.commutes c a).symm
  have hX : a * coeff (algebraMap (Polynomial CentralField) Coeff Polynomial.X) =
      coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r Polynomial.X)) * a := by
    rw [Polynomial.taylor_X, map_add, map_add, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    exact ha
  induction p using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, hp, hq, map_add, map_add, map_add, add_mul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ ih hX

open OMA.S_arxiv_2611_23687 in
theorem P2611.ratshift {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (r : CentralField) (a : A)
    (ha : a * coeff RatFunc.X = (coeff RatFunc.X + algebraMap CentralField A r) * a)
    (f : Coeff) : a * coeff f = coeff (shiftCoeff r f) * a := by
  refine RatFunc.induction_on (P := fun f => a * coeff f = coeff (shiftCoeff r f) * a) f
    (fun p q hq => ?_)
  have hsh : shiftCoeff r (algebraMap (Polynomial CentralField) Coeff p / algebraMap (Polynomial CentralField) Coeff q) =
      algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r p) / algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q) := by
    unfold shiftCoeff
    rw [RatFunc.liftAlgHom_apply_div]
    simp
  have hq' : algebraMap (Polynomial CentralField) Coeff q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hq'' : algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hq (Polynomial.taylor_injective r
      (h.trans (map_zero _).symm)))
  have hu : coeff (algebraMap (Polynomial CentralField) Coeff q) * coeff (algebraMap (Polynomial CentralField) Coeff q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq', map_one]
  have hu' : coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q))⁻¹ *
      coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hq'', map_one]
  have hQ := P2611.polyshift coeff r a ha q
  have hP := P2611.polyshift coeff r a ha p
  have hv : a * coeff (algebraMap (Polynomial CentralField) Coeff q)⁻¹ =
      coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q))⁻¹ * a := by
    calc a * coeff (algebraMap (Polynomial CentralField) Coeff q)⁻¹
        = coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q))⁻¹ *
            coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q)) * a *
              coeff (algebraMap (Polynomial CentralField) Coeff q)⁻¹ := by rw [hu', one_mul]
      _ = coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q))⁻¹ *
            (a * coeff (algebraMap (Polynomial CentralField) Coeff q)) * coeff (algebraMap (Polynomial CentralField) Coeff q)⁻¹ := by
          rw [hQ, mul_assoc _ _ a]
      _ = coeff (algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r q))⁻¹ * a := by
          rw [mul_assoc, mul_assoc, hu, mul_one]
  rw [hsh, div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, ← mul_assoc, hP, mul_assoc, hv,
    mul_assoc]

open OMA.S_arxiv_2611_23687 in
theorem P2611.prodshift {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (Lneg : ℕ → A)
    (bracket : ∀ m : ℕ, coeff RatFunc.X * Lneg m - Lneg m * coeff RatFunc.X =
      algebraMap CentralField A (m : CentralField) * Lneg m) (l : List ℕ) :
    (l.map Lneg).prod * coeff RatFunc.X =
      (coeff RatFunc.X - algebraMap CentralField A (l.sum : CentralField)) * (l.map Lneg).prod := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add, map_add]
    have hb : Lneg m * coeff RatFunc.X = coeff RatFunc.X * Lneg m -
        algebraMap CentralField A (m : CentralField) * Lneg m := by
      rw [← bracket m]; abel
    have hc : Lneg m * algebraMap CentralField A (l.sum : CentralField) =
        algebraMap CentralField A (l.sum : CentralField) * Lneg m := (Algebra.commutes _ _).symm
    rw [mul_assoc, ih, ← mul_assoc, mul_sub, hb, hc]
    noncomm_ring

open OMA.S_arxiv_2611_23687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts _ _ hw f
  have hP := P2611.prodshift coeff Lneg bracket parts.reverse
  rw [List.sum_reverse, hw] at hP
  apply P2611.ratshift
  rw [hP, map_neg, sub_eq_add_neg]
