import OMAStatements.S_mo_392271
import Mathlib

open scoped InnerProductSpace

namespace OMA.Aux392271

theorem norm_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℝ = 0) (α β : ℝ) :
    ‖α • e0 + β • e1‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h01,
    h0, h1]
  simp [Real.norm_eq_abs, sq_abs]

theorem pow20 (s c : ℝ) (h : s ^ 2 = c) : s ^ (20 : ℝ) = c ^ 10 := by
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (20 : ℕ) = 2 * 10 by norm_num, pow_mul, h]

theorem neg_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℝ = 0) :
    ∃ (x : Fin 3 → E) (a : Fin 3 → ℝ), (∀ i, ‖x i‖ = 1) ∧
      ∑ i, ∑ j, a i * a j * Real.exp (-(dist (x i) (x j) ^ (20 : ℝ))) < 0 := by
  obtain ⟨p1, hp1⟩ : ∃ p : E, p = (3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p : E, p = (1 : ℝ) • e0 + (0 : ℝ) • e1 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p : E, p = (3 / 5 : ℝ) • e0 + (-4 / 5 : ℝ) • e1 := ⟨_, rfl⟩
  have n1 : ‖p1‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hp1, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have n2 : ‖p2‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hp2, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have n3 : ‖p3‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hp3, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have d12 : dist p1 p2 ^ 2 = 4 / 5 := by
    have e : p1 - p2 = (-2 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1 := by
      rw [hp1, hp2]
      module
    rw [dist_eq_norm, e, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have d13 : dist p1 p3 ^ 2 = 64 / 25 := by
    have e : p1 - p3 = (0 : ℝ) • e0 + (8 / 5 : ℝ) • e1 := by
      rw [hp1, hp3]
      module
    rw [dist_eq_norm, e, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have d23 : dist p2 p3 ^ 2 = 4 / 5 := by
    have e : p2 - p3 = (2 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1 := by
      rw [hp2, hp3]
      module
    rw [dist_eq_norm, e, norm_comb e0 e1 h0 h1 h01]
    norm_num
  have k12 := pow20 _ _ d12
  have k13 := pow20 _ _ d13
  have k23 := pow20 _ _ d23
  have hK : 1 - (4 / 5 : ℝ) ^ 10 ≤ Real.exp (-(4 / 5 : ℝ) ^ 10) := by
    have h := Real.add_one_le_exp (-(4 / 5 : ℝ) ^ 10)
    linarith
  have hK13 : Real.exp (-(64 / 25 : ℝ) ^ 10) ≤ 1 / 2 := by
    have hu : 0 < Real.exp (-(64 / 25 : ℝ) ^ 10) := Real.exp_pos _
    have hv : (2 : ℝ) ≤ Real.exp ((64 / 25 : ℝ) ^ 10) := by
      have h := Real.add_one_le_exp ((64 / 25 : ℝ) ^ 10)
      have h' : (1 : ℝ) ≤ (64 / 25 : ℝ) ^ 10 := by norm_num
      linarith
    have huv : Real.exp (-(64 / 25 : ℝ) ^ 10) * Real.exp ((64 / 25 : ℝ) ^ 10) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [mul_le_mul_of_nonneg_left hv hu.le]
  obtain ⟨x, hx0, hx1, hx2⟩ : ∃ x : Fin 3 → E, x 0 = p1 ∧ x 1 = p2 ∧ x 2 = p3 :=
    ⟨fun i => if i = 0 then p1 else if i = 1 then p2 else p3,
      by first | rfl | simp, by first | rfl | simp, by first | rfl | simp⟩
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : Fin 3 → ℝ, a 0 = 1 ∧ a 1 = -9 / 5 ∧ a 2 = 1 :=
    ⟨fun i => if i = 1 then (-9 / 5 : ℝ) else 1,
      by first | rfl | simp, by first | rfl | simp, by first | rfl | simp⟩
  refine ⟨x, a, ?_, ?_⟩
  · intro i
    have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hi i with rfl | rfl | rfl
    · rw [hx0]
      exact n1
    · rw [hx1]
      exact n2
    · rw [hx2]
      exact n3
  · simp only [Fin.sum_univ_three, hx0, hx1, hx2, ha0, ha1, ha2]
    rw [dist_comm p2 p1, dist_comm p3 p1, dist_comm p3 p2, dist_self, dist_self, dist_self,
      k12, k13, k23, Real.zero_rpow (by norm_num), neg_zero, Real.exp_zero]
    linarith

end OMA.Aux392271

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392271.main) := by
  rintro ⟨D, hD⟩
  have hb := (EuclideanSpace.basisFun (Fin (D + 2)) ℝ).orthonormal
  obtain ⟨x, a, hx, hneg⟩ := OMA.Aux392271.neg_form
    (EuclideanSpace.basisFun (Fin (D + 2)) ℝ 0) (EuclideanSpace.basisFun (Fin (D + 2)) ℝ 1)
    (hb.1 0) (hb.1 1) (hb.2 Fin.zero_ne_one)
  have h := hD (D + 2) (by omega) 20 (by norm_num) 3 x hx a
  linarith
