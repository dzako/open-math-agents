import OMAStatements.S_mo_287928
import Mathlib

namespace MO287928

theorem errorSq_eq (a b c μ ν : ℝ) (w : Fin 3 → ℝ) :
    OMA.S_mo_287928.errorSq ![a, b, c] μ ν w =
      (a - μ - (ν - μ) * w 0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w 1 ^ 2) ^ 2 +
      (c - μ - (ν - μ) * w 2 ^ 2) ^ 2 +
      2 * ((ν - μ) ^ 2 * (w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 2 ^ 2)) := by
  unfold OMA.S_mo_287928.errorSq
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  simp
  ring

theorem bound (a b c μ ν w0 w1 w2 : ℝ) (hab : (a-b)^2 ≤ (a-c)^2) (hbc : (a-b)^2 ≤ (b-c)^2)
    (hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1) :
    (a-b)^2/2 ≤ (a - μ - (ν - μ) * w0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w1 ^ 2) ^ 2 +
      (c - μ - (ν - μ) * w2 ^ 2) ^ 2 +
      2 * ((ν - μ) ^ 2 * (w0 ^ 2 * w1 ^ 2 + w0 ^ 2 * w2 ^ 2 + w1 ^ 2 * w2 ^ 2)) := by
  set p0 := w0 ^ 2 with hp0
  set p1 := w1 ^ 2 with hp1
  set p2 := w2 ^ 2 with hp2
  have q0 : 0 ≤ p0 := sq_nonneg _
  have q1 : 0 ≤ p1 := sq_nonneg _
  have q2 : 0 ≤ p2 := sq_nonneg _
  set e0 := a - μ with he0
  set e1 := b - μ with he1
  set e2 := c - μ with he2
  set s := ν - μ with hs
  set K := (a-b)^2/2 with hK
  set F := e0 * p0 + e1 * p1 + e2 * p2 with hF
  set E := e0^2 + e1^2 + e2^2 with hE
  set P := p0 + p1 + p2 with hP
  have m01 : 0 ≤ e0^2 + e1^2 - K := by
    have : a - b = e0 - e1 := by rw [he0, he1]; ring
    rw [hK, this]; nlinarith [sq_nonneg (e0 + e1)]
  have m02 : 0 ≤ e0^2 + e2^2 - K := by
    have : a - c = e0 - e2 := by rw [he0, he2]; ring
    rw [this] at hab; rw [hK]; nlinarith [sq_nonneg (e0 + e2)]
  have m12 : 0 ≤ e1^2 + e2^2 - K := by
    have : b - c = e1 - e2 := by rw [he1, he2]; ring
    rw [this] at hbc; rw [hK]; nlinarith [sq_nonneg (e1 + e2)]
  have hP1 : P = 1 := hw
  have key : (e0 - s * p0) ^ 2 + (e1 - s * p1) ^ 2 + (e2 - s * p2) ^ 2 +
      2 * (s ^ 2 * (p0 * p1 + p0 * p2 + p1 * p2)) - K =
      (s - F) ^ 2 + (p0 * (e0 - F) ^ 2 + p1 * (e1 - F) ^ 2 + p2 * (e2 - F) ^ 2) +
      (p0 * (e1^2 + e2^2 - K) + p1 * (e0^2 + e2^2 - K) + p2 * (e0^2 + e1^2 - K)) := by
    rw [hF]
    linear_combination (-(E + F ^ 2 - K - s ^ 2 * (1 + P))) * hP1
  have : 0 ≤ (s - F) ^ 2 + (p0 * (e0 - F) ^ 2 + p1 * (e1 - F) ^ 2 + p2 * (e2 - F) ^ 2) +
      (p0 * (e1^2 + e2^2 - K) + p1 * (e0^2 + e2^2 - K) + p2 * (e0^2 + e1^2 - K)) := by
    have := sq_nonneg (s - F)
    have := mul_nonneg q0 (sq_nonneg (e0 - F))
    have := mul_nonneg q1 (sq_nonneg (e1 - F))
    have := mul_nonneg q2 (sq_nonneg (e2 - F))
    have := mul_nonneg q0 m12
    have := mul_nonneg q1 m02
    have := mul_nonneg q2 m01
    linarith
  linarith

end MO287928

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c hab hbc
  clear_value a b c
  refine ⟨?_, ?_⟩
  · rw [MO287928.errorSq_eq]
    simp
    ring
  · intro μ ν w hw
    rw [MO287928.errorSq_eq]
    have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using hw
    exact MO287928.bound a b c μ ν (w 0) (w 1) (w 2) hab hbc hw'
