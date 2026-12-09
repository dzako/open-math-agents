import OMAStatements.S_mo_253149
import Mathlib

open LaurentPolynomial

namespace OMA.Aux253149

lemma unit_form (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (a : ℂ) (k : ℤ), a ≠ 0 ∧ f = C a * T k := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  obtain ⟨m, g', hg'⟩ := exists_T_pow g
  have hprod : f' * g' = (Polynomial.X : Polynomial ℂ) ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow]
    have h0 : f * T n * (g * T m) = (f * g) * (T n * T m) := by ring
    rw [h0, hfg, one_mul, ← T_add, Nat.cast_add]
  have hdvd : f' ∣ (Polynomial.X : Polynomial ℂ) ^ (n + m) := Dvd.intro g' hprod
  obtain ⟨i, _, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp hdvd
  obtain ⟨u, hu⟩ := hassoc
  have hu0 : ((u : Polynomial ℂ)).coeff 0 ≠ 0 := Polynomial.coeff_coe_units_zero_ne_zero u
  have huC : (u : Polynomial ℂ) = Polynomial.C ((u : Polynomial ℂ).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_coe_units u)
  have h1 : f * T n * C ((u : Polynomial ℂ).coeff 0) = T i := by
    have h0 := congrArg Polynomial.toLaurent hu
    rw [map_mul, hf', huC, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow] at h0
    exact h0
  refine ⟨((u : Polynomial ℂ).coeff 0)⁻¹, (i : ℤ) - n, inv_ne_zero hu0, ?_⟩
  have hTT : (T (n : ℤ) : LaurentPolynomial ℂ) * T (-(n : ℤ)) = 1 := by
    rw [← T_add]
    simp
  have hCC : (C ((u : Polynomial ℂ).coeff 0) : LaurentPolynomial ℂ)
      * C (((u : Polynomial ℂ).coeff 0)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  have h2 : f = f * T n * C ((u : Polynomial ℂ).coeff 0) * T (-(n : ℤ))
      * C (((u : Polynomial ℂ).coeff 0)⁻¹) := by
    calc f = f * (T (n : ℤ) * T (-(n : ℤ)))
          * (C ((u : Polynomial ℂ).coeff 0) * C (((u : Polynomial ℂ).coeff 0)⁻¹)) := by
          rw [hTT, hCC, mul_one, mul_one]
      _ = f * T n * C ((u : Polynomial ℂ).coeff 0) * T (-(n : ℤ))
          * C (((u : Polynomial ℂ).coeff 0)⁻¹) := by ring
  rw [h1] at h2
  rw [h2, T_sub]
  ring

end OMA.Aux253149

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T 1, ?_⟩
    intro c h
    have hdeg := congrArg LaurentPolynomial.degree h
    rw [degree_T] at hdeg
    by_cases hc : c = 0
    · rw [hc, map_zero, degree_zero] at hdeg
      exact WithBot.coe_ne_bot hdeg
    · rw [degree_C hc] at hdeg
      have h9 : ((1 : ℤ) : WithBot ℤ) = ((0 : ℤ) : WithBot ℤ) := hdeg
      have h10 := WithBot.coe_injective h9
      norm_num at h10
  · rintro f hf ⟨c, hc, hinv⟩
    obtain ⟨a, k, ha, rfl⟩ := OMA.Aux253149.unit_form f hf
    rw [map_mul, invert_C, invert_T] at hinv
    have e : (C c * (C a * T k) : LaurentPolynomial ℂ) = C (c * a) * T k := by
      rw [map_mul, mul_assoc]
    rw [e] at hinv
    have hdeg := congrArg LaurentPolynomial.degree hinv
    rw [degree_C_mul_T _ _ ha, degree_C_mul_T _ _ (mul_ne_zero hc ha)] at hdeg
    have hk' : (-k : ℤ) = k := WithBot.coe_injective hdeg
    have hk : k = 0 := by omega
    refine ⟨a, ha, ?_⟩
    rw [hk, T_zero, mul_one]
