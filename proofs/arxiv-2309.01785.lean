import OMAStatements.S_arxiv_2309_01785
import Mathlib

theorem OMA.quad_commute (K R : Type) [Field K] [Ring R] [Algebra K R]
    (a b : Rˣ) (p q c d : K) (hcd : c * d ≠ 0)
    (ha : (a : R) ^ 2 + p • (a : R) + c • 1 = 0)
    (hb : (b : R) ^ 2 + q • (b : R) + d • 1 = 0) :
    Commute (a : R) ((↑(a*b) : R) + (c * d) • (↑(a*b)⁻¹ : R)) ∧
    Commute (b : R) ((↑(a*b) : R) + (c * d) • (↑(a*b)⁻¹ : R)) := by
  have hc : c ≠ 0 := left_ne_zero_of_mul hcd
  have hd : d ≠ 0 := right_ne_zero_of_mul hcd
  have hai : (↑a⁻¹ : R) = (-c⁻¹) • ((a : R) + p • 1) := by
    symm
    apply Units.eq_inv_of_mul_eq_one_left
    have : (a : R) * ((a:R) + p • 1) = -(c • 1) := by
      rw [mul_add, mul_smul_comm, mul_one, ← pow_two]
      exact eq_neg_of_add_eq_zero_left ha
    rw [mul_smul_comm, this, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hbi : (↑b⁻¹ : R) = (-d⁻¹) • ((b : R) + q • 1) := by
    symm
    apply Units.eq_inv_of_mul_eq_one_left
    have : (b : R) * ((b:R) + q • 1) = -(d • 1) := by
      rw [mul_add, mul_smul_comm, mul_one, ← pow_two]
      exact eq_neg_of_add_eq_zero_left hb
    rw [mul_smul_comm, this, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hz : (↑(a*b) : R) + (c * d) • (↑(a*b)⁻¹ : R)
      = (a:R) * b + ((b : R) + q • 1) * ((a : R) + p • 1) := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, hai, hbi, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul]
    rw [show c * d * -d⁻¹ * -c⁻¹ = 1 by field_simp, one_smul]
  rw [hz]
  have ha2 : (a : R) ^ 2 = -(p • (a:R)) - c • 1 := by
    rw [← sub_eq_zero, ← ha]; abel
  have hb2 : (b : R) ^ 2 = -(q • (b:R)) - d • 1 := by
    rw [← sub_eq_zero, ← hb]; abel
  constructor
  · show (a:R) * _ = _ * (a:R)
    have e1 : (a:R) * ((a:R) * b + ((b : R) + q • 1) * ((a : R) + p • 1))
        = (a:R)^2 * b + a * b * a + p • ((a:R) * b) + q • (a:R)^2 + (p*q) • (a:R) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two,
        mul_assoc, smul_smul, smul_add]
      abel
    have e2 : ((a:R) * b + ((b : R) + q • 1) * ((a : R) + p • 1)) * a
        = (a:R) * b * a + b * (a:R)^2 + p • ((b:R) * a) + q • (a:R)^2 + (p*q) • (a:R) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two,
        mul_assoc, smul_smul, smul_add]
      abel
    rw [e1, e2, ha2]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  · show (b:R) * _ = _ * (b:R)
    have e1 : (b:R) * ((a:R) * b + ((b : R) + q • 1) * ((a : R) + p • 1))
        = (b:R) * a * b + (b:R)^2 * a + p • (b:R)^2 + q • ((b:R) * a) + (p*q) • (b:R) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two,
        mul_assoc, smul_smul, smul_add]
      abel
    have e2 : ((a:R) * b + ((b : R) + q • 1) * ((a : R) + p • 1)) * b
        = (a:R) * (b:R)^2 + (b:R) * a * b + p • (b:R)^2 + q • ((a:R) * b) + (p*q) • (b:R) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two,
        mul_assoc, smul_smul, smul_add]
      abel
    rw [e1, e2, hb2]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d hcd ha hb
  exact OMA.quad_commute K (Module.End K V) a b p q c d hcd ha hb
