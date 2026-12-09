import OMAStatements.S_arxiv_2611_06509
import Mathlib

namespace OMA.P_arxiv_2611_06509

open scoped Polynomial
open Finset
open OMA.S_arxiv_2611_06509

theorem pairFactor_inv {F : Type*} [Field F] (u r : F) :
    pairFactor u⁻¹ r = pairFactor u r := by
  unfold pairFactor
  rw [inv_inv, mul_comm]

theorem regularPair_eval_zero {K : Type*} [Field K] (r : K) :
    (regularPair r).eval 0 = 1 := by
  simp [regularPair]

theorem regularPair_ne_zero {K : Type*} [Field K] (r : K) :
    regularPair r ≠ 0 := by
  intro h
  have := regularPair_eval_zero r
  rw [h] at this
  simp at this

theorem pair_eq {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r) =
      (RatFunc.X)⁻¹ * RatFunc.C r * algebraMap K[X] (RatFunc K) (regularPair r) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hC : (RatFunc.C r : RatFunc K) ≠ 0 := by
    simpa using hr
  unfold pairFactor regularPair
  simp only [map_mul, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_inv₀]
  field_simp
  ring

theorem term_eq {K : Type*} [Field K] (ra rb : K) (ha : ra ≠ 0) (hb : rb ≠ 0) :
    (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C ra) *
        pairFactor (RatFunc.X : RatFunc K) (RatFunc.C rb))⁻¹ *
      (algebraMap K[X] (RatFunc K) (regularPair ra) *
        algebraMap K[X] (RatFunc K) (regularPair rb)) =
      RatFunc.C (ra * rb)⁻¹ * RatFunc.X ^ 2 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hCa : (RatFunc.C ra : RatFunc K) ≠ 0 := by simpa using ha
  have hCb : (RatFunc.C rb : RatFunc K) ≠ 0 := by simpa using hb
  have hA : algebraMap K[X] (RatFunc K) (regularPair ra) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (regularPair_ne_zero ra)
  have hB : algebraMap K[X] (RatFunc K) (regularPair rb) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (regularPair_ne_zero rb)
  rw [pair_eq ra ha, pair_eq rb hb, map_inv₀, map_mul]
  field_simp

theorem solution_main : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx u q c
  have hab : ∀ i, a / x i ≠ 0 := fun i => div_ne_zero ha (hx i)
  have hbb : ∀ i, b / x i ≠ 0 := fun i => div_ne_zero hb (hx i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coefficient
    simp only [pairFactor_inv]
  · show (regularDenominator a b x).eval 0 = 1
    unfold regularDenominator
    rw [Polynomial.eval_prod]
    simp [Polynomial.eval_mul, regularPair_eval_zero]
  · show (∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4) ≠ 0
    have : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact div_ne_zero (pow_ne_zero _ this) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · show coefficient a b x RatFunc.X * algebraMap K[X] (RatFunc K) (regularDenominator a b x) =
      RatFunc.C ((∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4)) * RatFunc.X ^ 8
    unfold coefficient regularDenominator
    rw [map_prod, ← Finset.prod_mul_distrib]
    simp only [map_mul]
    rw [Finset.prod_congr rfl (fun i _ => term_eq (a / x i) (b / x i) (hab i) (hbb i))]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 2
    simp only [Fin.prod_univ_four]
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    field_simp

end OMA.P_arxiv_2611_06509

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main :=
  OMA.P_arxiv_2611_06509.solution_main
