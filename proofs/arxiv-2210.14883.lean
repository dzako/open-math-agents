import OMAStatements.S_arxiv_2210_14883
import Mathlib

open OMA.S_arxiv_2210_14883
theorem OMA.e12_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) : e12 a * e12 b = e12 (a*b) := by
  ext ⟨i1,i2,i3⟩ ⟨j1,j2,j3⟩
  simp only [e12, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [mul_ite, ite_mul, Finset.sum_mul, mul_comm, mul_left_comm]

theorem OMA.e12_one {K : Type*} [Field K] {n : ℕ} : e12 (1 : Mat2 K n) = 1 := by
  ext ⟨i1,i2,i3⟩ ⟨j1,j2,j3⟩
  simp [e12, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> tauto

theorem OMA.e23_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) : e23 a * e23 b = e23 (a*b) := by
  ext ⟨i1,i2⟩ ⟨j1,j2⟩
  simp only [e23, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [mul_ite, ite_mul]

theorem OMA.e23_one {K : Type*} [Field K] {n : ℕ} : e23 (1 : Mat2 K n) = 1 := by
  ext ⟨i1,i2⟩ ⟨j1,j2⟩
  simp [e23, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> tauto

theorem OMA.e12_mul_inv {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) :
    e12 (x : Mat2 K n) * e12 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [OMA.e12_mul, Units.mul_inv, OMA.e12_one]
theorem OMA.e12_inv_mul {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) :
    e12 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (x : Mat2 K n) = 1 := by
  rw [OMA.e12_mul, Units.inv_mul, OMA.e12_one]
theorem OMA.e23_mul_inv {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) :
    e23 (x : Mat2 K n) * e23 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [OMA.e23_mul, Units.mul_inv, OMA.e23_one]
theorem OMA.e23_inv_mul {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) :
    e23 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (x : Mat2 K n) = 1 := by
  rw [OMA.e23_mul, Units.inv_mul, OMA.e23_one]

theorem OMA.e12_mul_inv' {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) (X : Mat3 K n) :
    e12 (x : Mat2 K n) * (e12 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X := by
  rw [← mul_assoc, OMA.e12_mul_inv, one_mul]
theorem OMA.e12_inv_mul' {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) (X : Mat3 K n) :
    e12 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e12 (x : Mat2 K n) * X) = X := by
  rw [← mul_assoc, OMA.e12_inv_mul, one_mul]
theorem OMA.e23_mul_inv' {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) (X : Mat3 K n) :
    e23 (x : Mat2 K n) * (e23 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X := by
  rw [← mul_assoc, OMA.e23_mul_inv, one_mul]
theorem OMA.e23_inv_mul' {K : Type*} [Field K] {n : ℕ} (x : (Mat2 K n)ˣ) (X : Mat3 K n) :
    e23 ((x⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e23 (x : Mat2 K n) * X) = X := by
  rw [← mul_assoc, OMA.e23_inv_mul, one_mul]

theorem OMA.idA {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
  simp only [ybc, mul_sub, sub_mul, mul_assoc, OMA.e23_mul_inv, OMA.e12_mul_inv', mul_one]
  abel

theorem OMA.idB {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  simp only [ybc, mul_sub, sub_mul, mul_assoc, OMA.e12_mul_inv, OMA.e23_mul_inv', mul_one]
  abel

theorem OMA.T1 {K : Type*} [Field K] {n : ℕ} (a b c : (Mat2 K n)ˣ) :
    ybc (a : Mat2 K n) b c = 0 ↔ ybc ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) c b = 0 := by
  have h := OMA.idA a c b
  constructor
  · intro h0
    rw [h0, zero_mul, zero_add] at h
    have := congrArg (fun X => e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) h
    simpa only [OMA.e12_inv_mul', mul_zero] using this
  · intro h0
    rw [h0, mul_zero, add_zero] at h
    have := congrArg (fun X => X * e23 (a : Mat2 K n)) h
    simpa only [mul_assoc, OMA.e23_inv_mul, mul_one, zero_mul] using this

theorem OMA.T2 {K : Type*} [Field K] {n : ℕ} (a b c : (Mat2 K n)ˣ) :
    ybc (a : Mat2 K n) b c = 0 ↔ ybc (b : Mat2 K n) a ((c⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  have h := OMA.idB a c b
  constructor
  · intro h0
    rw [h0, zero_mul, zero_add] at h
    have := congrArg (fun X => e23 ((c⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) h
    simpa only [OMA.e23_inv_mul', mul_zero] using this
  · intro h0
    rw [h0, mul_zero, add_zero] at h
    have := congrArg (fun X => X * e12 (c : Mat2 K n)) h
    simpa only [mul_assoc, OMA.e12_inv_mul, mul_one, zero_mul] using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  refine ⟨⟨OMA.idA u v w, OMA.idB u v w⟩, OMA.T2 u w v, OMA.T1 u w v,
    ((OMA.T2 u w v).trans (OMA.T1 w u v⁻¹)).trans (OMA.T2 w⁻¹ v⁻¹ u),
    (OMA.T1 u w v).trans (OMA.T2 u⁻¹ v w),
    (OMA.T2 u w v).trans (OMA.T1 w u v⁻¹), ?_, ?_, ?_, ?_⟩
  · simp only [ybc, OMA.e12_one, OMA.e23_one, one_mul, mul_one, sub_self]
  · simp only [ybc, OMA.e12_one, OMA.e23_one, one_mul, mul_one, sub_self]
  · simp only [ybc, OMA.e23_one, OMA.e12_one, mul_one, OMA.e12_mul_inv, OMA.e23_inv_mul, sub_self]
  · simp only [ybc, OMA.e23_one, OMA.e12_one, mul_one, OMA.e12_inv_mul, OMA.e23_mul_inv, sub_self]
