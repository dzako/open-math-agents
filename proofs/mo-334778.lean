import OMAStatements.S_mo_334778
import Mathlib

lemma gen334778 (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ^ k).trace = ∑ j ∈ Finset.range N,
      ((Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly).coeff j * (A ^ j).trace := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  set P := (Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly with hP
  have hmon := Matrix.charpoly_monic A
  have h1 : A ^ k = Polynomial.aeval A P := by
    have e := Polynomial.modByMonic_add_div ((Polynomial.X : Polynomial ℂ) ^ k) A.charpoly
    have := congrArg (Polynomial.aeval A) e
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow,
      Polynomial.aeval_X] at this
    rw [← this]
  have hne : A.charpoly ≠ 1 := by
    intro h
    have := Matrix.charpoly_natDegree_eq_dim A
    rw [h, Polynomial.natDegree_one, Fintype.card_fin] at this
    omega
  have hdeg : P.natDegree < N := by
    have := Polynomial.natDegree_modByMonic_lt ((Polynomial.X : Polynomial ℂ) ^ k) hmon hne
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [h1, Polynomial.aeval_eq_sum_range' hdeg, Matrix.trace_sum]
  simp [Matrix.trace_smul]

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  exact gen334778 N k _
