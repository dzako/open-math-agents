import OMAReductions.R_arxiv_2410_19186_R1

namespace Arxiv2410

def HasPrimitive (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
      f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)

noncomputable def integrand (a b c : ℤ) : RatFunc ℂ :=
  let k : RatFunc ℂ := RatFunc.X
  (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
    (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)

/- Formal differentiation on fractions is independent of their presentation. -/

private noncomputable abbrev polyMap := algebraMap (Polynomial ℂ) (RatFunc ℂ)

private noncomputable def quotientDerivative (p q : Polynomial ℂ) : RatFunc ℂ :=
  polyMap (p.derivative * q - p * q.derivative) / polyMap q ^ 2

private noncomputable def rationalDerivative (x : RatFunc ℂ) : RatFunc ℂ :=
  x.liftOn' quotientDerivative (by
    intro p q a hq ha
    simp only [quotientDerivative, Polynomial.derivative_mul, map_sub, map_add, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero ha]
    ring)

private lemma rationalDerivative_div (p q : Polynomial ℂ) :
    rationalDerivative (polyMap p / polyMap q) = quotientDerivative p q :=
  RatFunc.liftOn'_div p q _ (by simp [quotientDerivative]) _

private lemma rationalDerivative_poly (p : Polynomial ℂ) :
    rationalDerivative (polyMap p) = polyMap p.derivative := by
  simpa [quotientDerivative] using rationalDerivative_div p 1

private lemma rationalDerivative_mul (x y : RatFunc ℂ) :
    rationalDerivative (x * y) = x * rationalDerivative y + y * rationalDerivative x := by
  induction x using RatFunc.induction_on with | _ p q hq =>
  induction y using RatFunc.induction_on with | _ a b hb =>
  rw [div_mul_div_comm, ← map_mul, ← map_mul, rationalDerivative_div,
    rationalDerivative_div, rationalDerivative_div]
  simp only [quotientDerivative, Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hb]
  ring

noncomputable def D : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := rationalDerivative
  map_add' x y := by
    induction x using RatFunc.induction_on with | _ p q hq =>
    induction y using RatFunc.induction_on with | _ a b hb =>
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hb),
      ← map_mul, ← map_mul, ← map_add, ← map_mul, rationalDerivative_div,
      rationalDerivative_div, rationalDerivative_div]
    simp only [quotientDerivative, Polynomial.derivative_mul,
      map_sub, map_add, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hb]
    ring
  map_smul' r x := by
    simp only [Algebra.smul_def, RingHom.id_apply, rationalDerivative_mul,
      RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, rationalDerivative_poly,
      Polynomial.derivative_C, map_zero, mul_zero, add_zero]
  map_one_eq_zero' := by simpa using rationalDerivative_poly 1
  leibniz' := rationalDerivative_mul

lemma DX : D RatFunc.X = 1 := by
  simpa [D] using rationalDerivative_poly Polynomial.X

lemma derivPrimitive {p f : RatFunc ℂ} (h : D p = f) : HasPrimitive f := by
  refine ⟨p.num, p.denom, RatFunc.denom_ne_zero p, ?_⟩
  change rationalDerivative p = f at h
  rw [← RatFunc.num_div_denom p, rationalDerivative_div, quotientDerivative,
    div_eq_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero p)))] at h
  simpa only [map_pow] using h

section
open Polynomial

private lemma primitivePolynomial (p : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, rfl⟩ := hp
    obtain ⟨h, rfl⟩ := hq
    exact ⟨g + h, Polynomial.derivative_add⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

variable (d : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ))

/-- Integrate an odd power of a quotient when the squared quotient is quadratic
in a new variable and the remaining linear factor supplies its derivative. -/
private lemma oddRatio (y s t : RatFunc ℂ) (a b w : ℂ) (m : ℕ)
    (hsq : (s / t) ^ 2 = algebraMap ℂ _ a * y ^ 2 + algebraMap ℂ _ b)
    (hlin : s / t ^ 2 = algebraMap ℂ _ w * d y) :
    ∃ g, d g = s ^ (2 * m + 1) / t ^ (2 * m + 2) := by
  obtain ⟨q, hq⟩ := primitivePolynomial (C w * (C a * X ^ 2 + C b) ^ m)
  refine ⟨aeval y q, ?_⟩
  rw [d.map_aeval, hq]
  simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, smul_eq_mul, ← hsq]
  rw [mul_right_comm, ← hlin, div_pow, div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm]
  congr 1 <;> rw [pow_add] <;> ring

variable {x : RatFunc ℂ} (hx : d x = 1)
include hx

lemma familyX (m : ℕ) :
    ∃ p, d p = (1 - x ^ 2) ^ (2 * m + 1) / x ^ (2 * m + 2) := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / x) _ _ 1 (-4) (-1)
  · simp only [map_ofNat, map_neg, map_one]
    field_simp [h]
    ring
  · simp only [map_neg, map_one]
    simp [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx]
    field_simp [h]
    ring

lemma familyA (m : ℕ) :
    ∃ p, d p = x ^ (2 * m + 1) / (1 - x ^ 2) ^ (2 * m + 2) := by
  by_cases h : 1 - x ^ 2 = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / (1 - x ^ 2)) _ _ (1/4) (-1/4) (1/4)
  · simp only [map_ofNat, map_div₀, map_neg, map_one]
    field_simp [h]
    ring
  · simp only [map_ofNat, map_div₀, map_one]
    norm_num [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx]
    field_simp [h]
    ring

lemma familyB (m : ℕ) :
    ∃ p, d p = (1 - 4 * x - x ^ 2) ^ (2 * m + 1) / (1 + x - x ^ 2) ^ (2 * m + 2) := by
  by_cases h : 1 + x - x ^ 2 = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / (1 + x - x ^ 2)) _ _ 5 (-4) (-1)
  · simp only [map_ofNat, map_neg]
    field_simp [h]
    ring
  · simp only [map_neg, map_one]
    norm_num [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx]
    field_simp [h]
    ring

lemma familyC (m : ℕ) :
    ∃ p, d p = (1 + x - x ^ 2) ^ (2 * m + 1) / (1 - 4 * x - x ^ 2) ^ (2 * m + 2) := by
  by_cases h : 1 - 4 * x - x ^ 2 = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / (1 - 4 * x - x ^ 2)) _ _ (5/4) (-1/4) (1/4)
  · simp only [map_ofNat, map_div₀, map_neg, map_one]
    have e : 4 * (1 + x - x ^ 2) ^ 2 = 5 * (1 + x ^ 2) ^ 2 - (1 - 4 * x - x ^ 2) ^ 2 := by ring
    generalize 1 - 4 * x - x ^ 2 = t at h e ⊢
    field_simp [h]
    linear_combination e
  · have hfour : d 4 = 0 := d.map_natCast 4
    simp only [map_ofNat, map_div₀, map_one]
    norm_num [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx, hfour]
    field_simp [h]
    ring

end

section
open Polynomial

/- The eight exceptional triples have explicit polynomial certificates. -/

private theorem sporadic_nonzero (p : Polynomial ℂ) (y : RatFunc ℂ)
    (hy : algebraMap (Polynomial ℂ) (RatFunc ℂ) p = y) (h : p.eval 2 ≠ 0) : y ≠ 0 :=
  hy ▸ RatFunc.algebraMap_ne_zero (fun e => h (by simp [e]))

private theorem sporadic {a b c : ℤ}
    (h : (a, b, c) ∈ ([(1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ))) :
    HasPrimitive (integrand a b c) := by
  suffices H : HasPrimitive (integrand 1 (-4) 0) ∧
      HasPrimitive (integrand 0 2 1) ∧
      HasPrimitive (integrand (-4) 1 2) ∧
      HasPrimitive (integrand 2 0 (-4)) ∧
      HasPrimitive (integrand 0 (-5) 1) ∧
      HasPrimitive (integrand 1 3 0) ∧
      HasPrimitive (integrand (-5) 0 3) ∧
      HasPrimitive (integrand 3 1 (-5)) by
    rcases H with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hA := sporadic_nonzero (1 - X ^ 2) (1 - RatFunc.X ^ 2) (by simp) (by norm_num)
  have hB := sporadic_nonzero (1 + X - X ^ 2) (1 + RatFunc.X - RatFunc.X ^ 2)
    (by simp) (by norm_num)
  have hC := sporadic_nonzero (1 - 4 * X - X ^ 2) (1 - 4 * RatFunc.X - RatFunc.X ^ 2)
    (by simp [map_ofNat]) (by norm_num)
  refine ⟨⟨2 + 6 * X - 5 * X ^ 3, 15 * (1 + X - X ^ 2) ^ 3, ?_, ?_⟩,
    ⟨-1 + 3 * X + 30 * X ^ 2 + 30 * X ^ 4 - 3 * X ^ 5 - X ^ 6, 3 * X ^ 3, ?_, ?_⟩,
    ⟨-29 + 6 * X + 66 * X ^ 2 - 21 * X ^ 4 - 6 * X ^ 5, 6 * (1 - X ^ 2) ^ 3, ?_, ?_⟩,
    ⟨-1 + 12 * X - 30 * X ^ 2 + 20 * X ^ 3 + 15 * X ^ 4, 30 * (1 - 4 * X - X ^ 2) ^ 3, ?_, ?_⟩,
    ⟨2 + 8 * X + 4 * X ^ 2 - 16 * X ^ 3 - 5 * X ^ 4, 20 * (1 + X - X ^ 2) ^ 4, ?_, ?_⟩,
    ⟨-1 - 4 * X + 2 * X ^ 2 + 32 * X ^ 3 + 32 * X ^ 5 - 2 * X ^ 6 - 4 * X ^ 7 + X ^ 8, 4 * X ^ 4, ?_, ?_⟩,
    ⟨-7 + 29 * X ^ 2 - 8 * X ^ 3 - 21 * X ^ 4 - 8 * X ^ 5 - X ^ 6, 2 * (1 - X ^ 2) ^ 4, ?_, ?_⟩,
    ⟨1 - 6 * X + 37 * X ^ 2 - 98 * X ^ 3 + 35 * X ^ 4 + 110 * X ^ 5 + 55 * X ^ 6 + 10 * X ^ 7, 10 * (1 - 4 * X - X ^ 2) ^ 4, ?_, ?_⟩⟩
  all_goals first
    | (intro hQ; have e := congrArg (Polynomial.eval (2 : ℂ)) hQ; norm_num at e)
    | (norm_num [integrand, Polynomial.derivative_pow, Polynomial.derivative_mul, map_ofNat]
       field_simp [hA, hB, hC, RatFunc.X_ne_zero]
       ring)

end

private theorem families (m : ℕ) :
    HasPrimitive (integrand 0 (-2 * m - 2) (2 * m + 1)) ∧
    HasPrimitive (integrand (2 * m + 1) 0 0) ∧
    HasPrimitive (integrand (-2 * m - 2) 0 0) ∧
    HasPrimitive (integrand 0 (2 * m + 1) (-2 * m - 2)) := by
  let n := 2 * m + 1
  have hp : 2 * (m : ℤ) + 1 = (n : ℤ) := by rfl
  have hn : -2 * (m : ℤ) - 2 = -((n + 1 : ℕ) : ℤ) := by dsimp [n]; omega
  have hb : -((n + 1 : ℕ) : ℤ) + n + 1 = 0 := by omega
  have hc : (n : ℤ) + -((n + 1 : ℕ) : ℤ) + 1 = 0 := by omega
  have ha : -((n + 1 : ℕ) : ℤ) + 1 = -n := by omega
  have hx : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  simp only [integrand, hp, hn, zero_add, add_zero, zpow_zero, one_mul, mul_one,
    hb, hc, ha, hx, div_one, zpow_neg, zpow_natCast, div_inv_eq_mul]
  have primitive {f : RatFunc ℂ} (h : ∃ p, D p = f) : HasPrimitive f := h.elim fun _ => derivPrimitive
  exact ⟨by simpa only [div_eq_mul_inv, mul_comm, n] using primitive (familyB D DX m),
    primitive (familyX D DX m),
    by simpa only [div_eq_mul_inv, mul_comm, n] using primitive (familyA D DX m),
    by simpa only [div_eq_mul_inv, mul_comm, n] using primitive (familyC D DX m)⟩

end Arxiv2410

open Arxiv2410

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1.H1 := by
  intro a b c
  dsimp only
  intro h
  change HasPrimitive (integrand a b c)
  rcases h with h | ⟨m, h⟩
  · rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · exact (families 0).1
    · exact (families 0).2.1
    · exact (families 0).2.2.1
    · exact (families 0).2.2.2
    · exact sporadic h
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (families m).1
    · exact (families m).2.1
    · exact (families m).2.2.1
    · exact (families m).2.2.2
