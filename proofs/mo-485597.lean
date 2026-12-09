import OMAStatements.S_mo_485597
import Mathlib

namespace P11j0M485597
open Complex

open OMA.S_mo_485597

section gen
variable {k : Type} [CommRing k]

noncomputable def mk (f : ZMod 4 → k) : MonoidAlgebra k G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun h : G => f (Multiplicative.toAdd h)))

theorem coeff_mk (f : ZMod 4 → k) (j : ZMod 4) : (mk f).coeff (Multiplicative.ofAdd j) = f j := by
  simp [mk, MonoidAlgebra.coeff_ofCoeff]

theorem ext4 {a b : MonoidAlgebra k G}
    (h : ∀ j : ZMod 4, a.coeff (Multiplicative.ofAdd j) = b.coeff (Multiplicative.ofAdd j)) : a = b := by
  apply MonoidAlgebra.ext
  ext g
  exact h (Multiplicative.toAdd g)

theorem coeff_mul4 (a b : MonoidAlgebra k G) (j : ZMod 4) :
    (a * b).coeff (Multiplicative.ofAdd j) =
      ∑ i : ZMod 4, a.coeff (Multiplicative.ofAdd i) * b.coeff (Multiplicative.ofAdd (j - i)) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by intro; simp)]
  rw [← Equiv.sum_comp (Multiplicative.ofAdd : ZMod 4 ≃ G)]
  apply Finset.sum_congr rfl
  intro i _
  beta_reduce
  rw [show (Multiplicative.ofAdd i)⁻¹ * Multiplicative.ofAdd j = Multiplicative.ofAdd (j - i) by
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]]

theorem sum4 {M : Type} [AddCommMonoid M] (φ : ZMod 4 → M) :
    ∑ i, φ i = φ 0 + φ 1 + φ 2 + φ 3 := Fin.sum_univ_four φ

theorem cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
end gen

noncomputable def χ (i : ZMod 4) : ℂ := I ^ i.val

theorem I_pow_mod (n : ℕ) : I ^ (n % 4) = I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]

theorem χ_add (a b : ZMod 4) : χ (a + b) = χ a * χ b := by
  unfold χ; rw [ZMod.val_add, I_pow_mod, pow_add]

theorem χ_zero : χ 0 = 1 := by simp [χ]
theorem χ_ne (i : ZMod 4) : χ i ≠ 0 := pow_ne_zero _ I_ne_zero
theorem χ_neg (i : ZMod 4) : χ i * χ (-i) = 1 := by rw [← χ_add, add_neg_cancel, χ_zero]
theorem χ_one : χ 1 = I := by
  unfold χ; rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
theorem χ_two : χ 2 = -1 := by
  unfold χ; rw [show (2 : ZMod 4).val = 2 from rfl, I_sq]

theorem conj_χ (i : ZMod 4) : starRingEnd ℂ (χ i) = χ (-i) := by
  have h1 : χ i * starRingEnd ℂ (χ i) = 1 := by
    rw [mul_conj, χ, map_pow, normSq_I, one_pow, ofReal_one]
  have h2 := χ_neg i
  have := mul_left_cancel₀ (χ_ne i) (h1.trans h2.symm)
  exact this

theorem char_sum (ψ : ZMod 4 → ℂ) (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (h1 : ψ 1 ≠ 1) :
    ∑ i, ψ i = 0 := by
  have : ψ 1 * ∑ i, ψ i = ∑ i, ψ i := by
    rw [Finset.mul_sum]
    simp_rw [← hψ]
    exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod 4)) ψ
  have h2 : (ψ 1 - 1) * ∑ i, ψ i = 0 := by rw [sub_mul, this, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

noncomputable def e : MonoidAlgebra ℂ G := mk (fun i => χ i / 4)

theorem card4 : (Finset.univ : Finset (ZMod 4)).card = 4 := by simp

theorem e_mul (a : MonoidAlgebra ℂ G) :
    a * e = (∑ i : ZMod 4, a.coeff (Multiplicative.ofAdd i) * χ (-i)) • e := by
  apply ext4; intro j
  rw [coeff_mul4, MonoidAlgebra.coeff_smul_apply, e, coeff_mk, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [coeff_mk, sub_eq_add_neg, χ_add]; ring

theorem e_idem : IsIdempotentElem e := by
  unfold IsIdempotentElem
  rw [e_mul]
  have : ∑ i : ZMod 4, e.coeff (Multiplicative.ofAdd i) * χ (-i) = 1 := by
    simp only [e, coeff_mk]
    have : ∀ i : ZMod 4, χ i / 4 * χ (-i) = 1 / 4 := fun i => by
      rw [div_mul_eq_mul_div, χ_neg]
    simp only [this, Finset.sum_const, card4, nsmul_eq_mul]; norm_num
  rw [this, one_smul]

theorem e_ne : e ≠ 0 := by
  intro h
  have := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff (Multiplicative.ofAdd 0)) h
  simp only [e, coeff_mk, χ_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  norm_num at this

theorem e_prim : IsPrimitiveIdempotent e := by
  refine ⟨e_idem, e_ne, ?_⟩
  intro a b ha hb hab hba hsum
  have hae : a * e = a := by rw [← hsum, mul_add, ha.eq, hab, add_zero]
  set c := ∑ i : ZMod 4, a.coeff (Multiplicative.ofAdd i) * χ (-i) with hc
  have hac : a = c • e := by rw [← hae, e_mul]
  have hcc : (c * c - c) • e = 0 := by
    have h1 : a * a = (c * c) • e := by
      rw [hac, smul_mul_smul_comm, e_idem.eq]
    rw [sub_smul, ← h1, ha.eq, hac, sub_self]
  have hc2 : c * c - c = 0 := by
    by_contra hne
    exact e_ne ((smul_eq_zero.mp hcc).resolve_left hne)
  have : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases this with h | h
  · left; rw [hac, h, zero_smul]
  · right; rw [hac, h, one_smul] at hsum
    have := congrArg (· - e) hsum
    simpa using this

theorem bar_e : bar e = mk (fun i => χ (-i) / 4) := by
  apply ext4; intro j
  simp only [bar, MonoidAlgebra.coeff_mapRingHom, e, coeff_mk, map_div₀, conj_χ]
  rw [map_ofNat]

theorem sq_char (a b : ZMod 4) : χ (a + b) ^ 2 = χ a ^ 2 * χ b ^ 2 := by rw [χ_add]; ring

theorem f_eq : e + bar e = mk (fun i => χ i / 4 + χ (-i) / 4) := by
  rw [bar_e]; apply ext4; intro j
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, e, coeff_mk, coeff_mk, coeff_mk]

theorem not_idem : ¬ IsIdempotentElem ((1 / 2 : ℂ) • (e + bar e)) := by
  intro h
  rw [f_eq] at h
  have h0 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff (Multiplicative.ofAdd 0)) h.eq
  rw [coeff_mul4] at h0
  simp only [MonoidAlgebra.coeff_smul_apply, coeff_mk, smul_eq_mul, zero_sub, neg_neg, neg_zero,
    χ_zero] at h0
  have key : ∀ i : ZMod 4, 1 / 2 * (χ i / 4 + χ (-i) / 4) * (1 / 2 * (χ (-i) / 4 + χ i / 4)) =
      (χ i ^ 2 + χ (-i) ^ 2 + 2) / 64 := by
    intro i; have := χ_neg i; linear_combination (1 / 32) * this
  simp only [key] at h0
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
  have s1 : ∑ i : ZMod 4, χ i ^ 2 = 0 :=
    char_sum (fun i => χ i ^ 2) sq_char (by simp only [χ_one, I_sq]; norm_num)
  have s2 : ∑ i : ZMod 4, χ (-i) ^ 2 = 0 :=
    (Equiv.sum_comp (Equiv.neg (ZMod 4)) (fun i => χ i ^ 2)).trans s1
  rw [s1, s2, Finset.sum_const, card4] at h0
  norm_num at h0

-- real part
noncomputable def r (i : ZMod 4) : ℝ := (χ i).re
noncomputable def E : MonoidAlgebra ℝ G := mk (fun i => r i / 2)

theorem r_vals : r 0 = 1 ∧ r 1 = 0 ∧ r 2 = -1 ∧ r 3 = 0 := by
  have h3 : χ 3 = -I := by
    rw [show (3 : ZMod 4) = 1 + 2 from rfl, χ_add, χ_one, χ_two]; ring
  refine ⟨by simp [r, χ_zero], by simp [r, χ_one], by simp [r, χ_two], by simp [r, h3]⟩

theorem E_map : MonoidAlgebra.mapRingHom G Complex.ofRealHom E = e + bar e := by
  apply ext4; intro j
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, bar_e]
  simp only [MonoidAlgebra.coeff_mapRingHom, E, e, coeff_mk, r]
  rw [← conj_χ]
  apply Complex.ext <;> simp <;> ring

theorem coeffE (j : ZMod 4) : E.coeff (Multiplicative.ofAdd j) = r j / 2 := coeff_mk _ j

theorem E_vals : E.coeff (Multiplicative.ofAdd 0) = 1 / 2 ∧ E.coeff (Multiplicative.ofAdd 1) = 0 ∧
    E.coeff (Multiplicative.ofAdd 2) = -1 / 2 ∧ E.coeff (Multiplicative.ofAdd 3) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := r_vals
  simp only [coeffE, h0, h1, h2, h3]; norm_num

theorem sub_table : (0 - 1 : ZMod 4) = 3 ∧ (0 - 2 : ZMod 4) = 2 ∧ (0 - 3 : ZMod 4) = 1 ∧
    (1 - 2 : ZMod 4) = 3 ∧ (1 - 3 : ZMod 4) = 2 ∧ (2 - 1 : ZMod 4) = 1 ∧ (2 - 3 : ZMod 4) = 3 ∧
    (3 - 1 : ZMod 4) = 2 ∧ (3 - 2 : ZMod 4) = 1 ∧ (1 - 1 : ZMod 4) = 0 ∧ (2 - 2 : ZMod 4) = 0 ∧
    (3 - 3 : ZMod 4) = 0 ∧ (1 - 0 : ZMod 4) = 1 ∧ (2 - 0 : ZMod 4) = 2 ∧ (3 - 0 : ZMod 4) = 3 ∧
    (0 - 0 : ZMod 4) = 0 := by decide

/-- coefficients of a product in terms of the four coefficients. -/
theorem prod_coeffs (a b : MonoidAlgebra ℝ G) :
    let A := fun j : ZMod 4 => a.coeff (Multiplicative.ofAdd j)
    let B := fun j : ZMod 4 => b.coeff (Multiplicative.ofAdd j)
    (a * b).coeff (Multiplicative.ofAdd 0) = A 0 * B 0 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 ∧
    (a * b).coeff (Multiplicative.ofAdd 1) = A 0 * B 1 + A 1 * B 0 + A 2 * B 3 + A 3 * B 2 ∧
    (a * b).coeff (Multiplicative.ofAdd 2) = A 0 * B 2 + A 1 * B 1 + A 2 * B 0 + A 3 * B 3 ∧
    (a * b).coeff (Multiplicative.ofAdd 3) = A 0 * B 3 + A 1 * B 2 + A 2 * B 1 + A 3 * B 0 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16⟩ := sub_table
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [coeff_mul4, sum4]
    simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]

theorem ext_vals {a b : MonoidAlgebra ℝ G}
    (h0 : a.coeff (Multiplicative.ofAdd 0) = b.coeff (Multiplicative.ofAdd 0))
    (h1 : a.coeff (Multiplicative.ofAdd 1) = b.coeff (Multiplicative.ofAdd 1))
    (h2 : a.coeff (Multiplicative.ofAdd 2) = b.coeff (Multiplicative.ofAdd 2))
    (h3 : a.coeff (Multiplicative.ofAdd 3) = b.coeff (Multiplicative.ofAdd 3)) : a = b := by
  apply ext4; intro j
  rcases cases4 j with rfl | rfl | rfl | rfl <;> assumption

theorem E_prim : IsPrimitiveIdempotent E := by
  obtain ⟨e0, e1, e2, e3⟩ := E_vals
  refine ⟨?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    obtain ⟨p0, p1, p2, p3⟩ := prod_coeffs E E
    simp only at p0 p1 p2 p3
    apply ext_vals
    · rw [p0, e0, e1, e2, e3]; norm_num
    · rw [p1, e0, e1, e2, e3]; norm_num
    · rw [p2, e0, e1, e2, e3]; norm_num
    · rw [p3, e0, e1, e2, e3]; norm_num
  · intro h
    rw [h] at e0
    simp at e0
  · intro a b ha hb hab hba hsum
    have hae : a * E = a := by rw [← hsum, mul_add, ha.eq, hab, add_zero]
    obtain ⟨q0, q1, q2, q3⟩ := prod_coeffs a E
    obtain ⟨s0, s1, s2, s3⟩ := prod_coeffs a a
    simp only at q0 q1 q2 q3 s0 s1 s2 s3
    rw [hae, e0, e1, e2, e3] at q0 q1 q2 q3
    rw [ha.eq] at s0 s1 s2 s3
    set x0 := a.coeff (Multiplicative.ofAdd 0)
    set x1 := a.coeff (Multiplicative.ofAdd 1)
    set x2 := a.coeff (Multiplicative.ofAdd 2)
    set x3 := a.coeff (Multiplicative.ofAdd 3)
    have r2 : x2 = -x0 := by linarith
    have r3 : x3 = -x1 := by linarith
    rw [r2, r3] at s0 s1
    have hA : x1 * (4 * x0 - 1) = 0 := by linear_combination -s1
    rcases mul_eq_zero.mp hA with h | h
    · rw [h] at s0
      have : x0 * (2 * x0 - 1) = 0 := by linear_combination -s0
      rcases mul_eq_zero.mp this with h' | h'
      · left
        apply ext_vals
        · rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]; show x0 = 0; exact h'
        · rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]; show x1 = 0; exact h
        · rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]; show x2 = 0
          rw [r2, h', neg_zero]
        · rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]; show x3 = 0
          rw [r3, h, neg_zero]
      · right
        have haE : a = E := by
          apply ext_vals
          · rw [e0]; show x0 = 1 / 2; linarith
          · rw [e1]; show x1 = 0; exact h
          · rw [e2]; show x2 = -1 / 2; rw [r2]; linarith
          · rw [e3]; show x3 = 0; rw [r3, h, neg_zero]
        rw [haE] at hsum
        simpa using hsum
    · exfalso
      have : x0 = 1 / 4 := by linarith
      rw [this] at s0
      nlinarith [sq_nonneg x1]

theorem main485597 :
    ∃ e : MonoidAlgebra ℂ G, IsPrimitiveIdempotent e ∧
      ¬ IsIdempotentElem ((1 / 2 : ℂ) • (e + bar e)) ∧
      ∃ E : MonoidAlgebra ℝ G, IsPrimitiveIdempotent E ∧
        MonoidAlgebra.mapRingHom G Complex.ofRealHom E = e + bar e :=
  ⟨e, e_prim, not_idem, E, E_prim, E_map⟩
end P11j0M485597

theorem OMA.solution : type_of% @OMA.S_mo_485597.main := P11j0M485597.main485597
