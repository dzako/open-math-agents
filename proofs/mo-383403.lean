import OMAStatements.S_mo_383403
import Mathlib

open OMA.S_mo_383403

theorem mo383403_mul (C : ℕ → ℕ → Type*) (m n : ℕ) (h : Nat.Coprime m n) :
    cycleCoefficient C (m * n) = cycleCoefficient C m * cycleCoefficient C n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cycleCoefficient]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cycleCoefficient]
  unfold cycleCoefficient
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne', Nat.factorization_mul hm.ne' hn.ne',
    Finsupp.prod_add_index_of_disjoint (by simpa [Nat.support_factorization] using h.disjoint_primeFactors)]

theorem mo383403_pow (C : ℕ → ℕ → Type*) (empty : ∀ p, Nat.card (C p 0) = 1) (p : ℕ)
    (hp : p.Prime) (e : ℕ) : cycleCoefficient C (p ^ e) = Nat.card (C p e) := by
  unfold cycleCoefficient
  rw [if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index (empty p)]

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  intro C _ empty s hsum
  let f : ℕ → ℂ := fun n => (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)
  have hf1 : f 1 = 1 := by simp [f, cycleCoefficient]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [f]
    rw [mo383403_mul C m n h]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]
    ring
  have hf0 : f 0 = 0 := by simp [f, cycleCoefficient]
  have key := EulerProduct.eulerProduct_tprod hf1 hmul hsum hf0
  rw [← key]
  congr 1
  funext p
  congr 1
  funext k
  simp only [f]
  rw [mo383403_pow C empty p p.2 k]
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul]
  ring_nf
