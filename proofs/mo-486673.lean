import OMAStatements.S_mo_486673

/-!
# Proof for MathOverflow 486673

Let `A` be an `n × n` real symmetric Laplacian matrix. Since
`2 * ((x : Fin n → ℝ) ⬝ᵥ (A *ᵥ x)) = ∑ i, ∑ j, (-A i j) * (x i - x j)^2 ≥ 0`,
`A` is positive semidefinite, hence admits a spectral factorization `Hᵀ * H = A`
via `H = diagonal (Real.sqrt ∘ eigenvalues) * (eigenvectorUnitary)ᵀ`.

For any `B = Xᵀ * X`:
- Both `1 + X * A * Xᵀ` and `K := 1 + H * B * Hᵀ` are positive definite, hence invertible, and
  `(1 + B * A)` is explicitly invertible with inverse `1 - B * Hᵀ * K⁻¹ * H`.
- Thus `M := (1 + B * A)⁻¹ * B = Xᵀ * (1 + X * A * Xᵀ)⁻¹ * X` is positive semidefinite,
  satisfies `1 - H * M * Hᵀ = K⁻¹` (which is positive definite), and `generate H M = B`.
- Conversely, any `Y` with `(1 - H * Y * Hᵀ).PosDef` and `generate H Y = B` satisfies
  `(1 + B * A) * Y = Y + B * Hᵀ * H * Y = B` via the identity
  `B * Hᵀ * H * Y = Y * Hᵀ * (1 - H * Y * Hᵀ)⁻¹ * H * Y`, so `Y = (1 + B * A)⁻¹ * B`.
-/

namespace OMA.S_mo_486673_Proof

open Matrix
open OMA.S_mo_486673 (Mat Laplacian diagonalMax generate)

private lemma finsupp_quad_eq {n : ℕ} (M : Mat n) (x : Fin n →₀ ℝ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      (fun i => x i) ⬝ᵥ (M *ᵥ (fun i => x i)) := by
  have h1 : ∀ i : Fin n,
      (x.sum fun j xj => star (x i) * M i j * xj) = ∑ j : Fin n, star (x i) * M i j * x j :=
    fun i => Finsupp.sum_fintype x (fun j xj => star (x i) * M i j * xj) (fun _ => mul_zero _)
  have h0 : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      ∑ i : Fin n, x.sum fun j xj => star (x i) * M i j * xj := by
    refine Finsupp.sum_fintype x _ fun i => ?_
    simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero]
  rw [h0]
  simp_rw [h1]
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma laplacian_posSemidef {n : ℕ} {A : Mat n} (hA : Laplacian A) :
    A.PosSemidef := by
  rcases hA with ⟨hsymm, _, h_off, h_row⟩
  refine ⟨by simpa [Matrix.IsHermitian] using hsymm.eq, fun x => ?_⟩
  rw [finsupp_quad_eq A x]
  set v : Fin n → ℝ := fun i => x i
  have h2 : 2 * (v ⬝ᵥ (A *ᵥ v)) = ∑ i : Fin n, ∑ j : Fin n, (-A i j) * (v i - v j) ^ 2 := by
    have hsplit : ∀ i j : Fin n,
        (-A i j) * (v i - v j) ^ 2 =
          (-A i j) * v i ^ 2 + (-A i j) * v j ^ 2 + 2 * (v i * (A i j * v j)) := by
      intro i j
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (-A i j) * v i ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, h_row i, neg_zero, zero_mul]
    have h2' : (∑ i : Fin n, ∑ j : Fin n, (-A i j) * v j ^ 2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      have hcol : (∑ i : Fin n, A i j) = 0 := by
        simpa only [← hsymm.apply] using h_row j
      rw [hcol, neg_zero, zero_mul]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * (v i * (A i j * v j))) = 2 * (v ⬝ᵥ (A *ᵥ v)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [h1, h2', h3, zero_add, zero_add]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (-A i j) * (v i - v j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · exact mul_nonneg (neg_nonneg.mpr (h_off i j hij)) (sq_nonneg _)
  linarith

private lemma real_gram_posSemidef {k n : ℕ} (S : Mat k) (hS : S.PosDef) (X : Matrix (Fin k) (Fin n) ℝ) :
    (X.transpose * S * X).PosSemidef := by
  have hS_symm : S.transpose = S := by
    simpa [Matrix.IsHermitian] using hS.1
  have hsymm : (X.transpose * S * X).IsHermitian := by
    change (X.transpose * S * X)ᴴ = X.transpose * S * X
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
  refine ⟨hsymm, fun x => ?_⟩
  rw [finsupp_quad_eq _ x]
  set v : Fin n → ℝ := fun i => x i
  have hq : v ⬝ᵥ ((X.transpose * S * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (S *ᵥ (X *ᵥ v)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hq]
  set w : Fin k →₀ ℝ := Finsupp.onFinset Finset.univ (X *ᵥ v) (fun _ _ => Finset.mem_univ _)
  have hw : (X *ᵥ v) ⬝ᵥ (S *ᵥ (X *ᵥ v)) =
      w.sum fun i wi => w.sum fun j wj => star wi * S i j * wj := by
    rw [finsupp_quad_eq S w]
    rfl
  rw [hw]
  by_cases hw0 : w = 0
  · simp [hw0]
  · exact (hS.2 hw0).le

private lemma one_add_gram_posDef {k n : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ) :
    (1 + Z.transpose * Z).PosDef := by
  have hsymm : (1 + Z.transpose * Z).IsHermitian := by
    change (1 + Z.transpose * Z)ᴴ = 1 + Z.transpose * Z
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_add, Matrix.transpose_mul]
  refine ⟨hsymm, fun x hx => ?_⟩
  rw [finsupp_quad_eq _ x]
  set v : Fin n → ℝ := fun i => x i
  have hv : v ≠ 0 := by
    intro h
    apply hx
    ext i
    exact congrFun h i
  have hx_pos : 0 < v ⬝ᵥ v := by
    rcases Function.ne_iff.mp hv with ⟨i, hi⟩
    change 0 < ∑ j : Fin n, v j * v j
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (v j)) ?_
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hZ_nonneg : 0 ≤ (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((Z *ᵥ v) i)
  have hquad : v ⬝ᵥ ((1 + Z.transpose * Z) *ᵥ v) = v ⬝ᵥ v + (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  linarith

private lemma posDef_isUnit {n : ℕ} {S : Mat n} (hS : S.PosDef) : IsUnit S.det :=
  hS.det_pos.ne'.isUnit

private lemma one_add_BA_invertible {n m : ℕ} (H : Mat n) (X : Matrix (Fin m) (Fin n) ℝ) :
    let A := H.transpose * H
    let B := X.transpose * X
    let K := 1 + H * B * H.transpose
    K.PosDef ∧
      (1 + B * A) * (1 - B * H.transpose * K⁻¹ * H) = 1 ∧
      (1 - B * H.transpose * K⁻¹ * H) * (1 + B * A) = 1 := by
  intro A B K
  have hK_eq : K = 1 + (X * H.transpose).transpose * (X * H.transpose) := by
    dsimp [K, B]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hK : K.PosDef := by
    rw [hK_eq]
    exact one_add_gram_posDef (X * H.transpose)
  have hK_unit : IsUnit K.det := posDef_isUnit hK
  have hKK : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK_unit
  have hK'K : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK_unit
  refine ⟨hK, ?_, ?_⟩
  · calc
      (1 + B * A) * (1 - B * H.transpose * K⁻¹ * H)
          = (1 + B * A) - (1 + B * H.transpose * H) * B * H.transpose * K⁻¹ * H := by
            simp [mul_sub, A, Matrix.mul_assoc]
      _ = (1 + B * A) - (B * H.transpose * K) * K⁻¹ * H := by
            have hcomm : (1 + B * H.transpose * H) * B * H.transpose = B * H.transpose * K := by
              dsimp [K]
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]
            rw [hcomm]
      _ = (1 + B * A) - B * H.transpose * (K * K⁻¹) * H := by
            simp only [Matrix.mul_assoc]
      _ = (1 + B * A) - B * A := by
            rw [hKK, Matrix.mul_one]
            simp [A, Matrix.mul_assoc]
      _ = 1 := add_sub_cancel_right 1 (B * A)
  · calc
      (1 - B * H.transpose * K⁻¹ * H) * (1 + B * A)
          = (1 + B * A) - B * H.transpose * K⁻¹ * (H * (1 + B * H.transpose * H)) := by
            simp [sub_mul, mul_add, A, Matrix.mul_assoc]
            abel
      _ = (1 + B * A) - B * H.transpose * K⁻¹ * (K * H) := by
            have hcomm : H * (1 + B * H.transpose * H) = K * H := by
              dsimp [K]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
                Matrix.mul_assoc]
            rw [hcomm]
      _ = (1 + B * A) - B * H.transpose * (K⁻¹ * K) * H := by
            simp only [Matrix.mul_assoc]
      _ = (1 + B * A) - B * A := by
            rw [hK'K, Matrix.mul_one]
            simp [A, Matrix.mul_assoc]
      _ = 1 := add_sub_cancel_right 1 (B * A)

private lemma one_sub_H_M_Ht {n : ℕ} {H B M : Mat n}
    (hK : (1 + H * B * H.transpose).PosDef)
    (hM_exp : M = B - B * H.transpose * (1 + H * B * H.transpose)⁻¹ * H * B) :
    1 - H * M * H.transpose = (1 + H * B * H.transpose)⁻¹ := by
  set K := 1 + H * B * H.transpose
  have hK_unit : IsUnit K.det := posDef_isUnit hK
  have hKK : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK_unit
  have hprod : K * (1 - H * M * H.transpose) = 1 := by
    calc
      K * (1 - H * M * H.transpose)
          = K - K * (H * B * H.transpose) +
              K * (H * B * H.transpose) * K⁻¹ * (H * B * H.transpose) := by
            rw [hM_exp]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
      _ = K - K * (K - 1) + (K * (K - 1) * K⁻¹) * (K - 1) := by
            have hHBH : H * B * H.transpose = K - 1 :=
              (add_sub_cancel_left 1 (H * B * H.transpose)).symm
            rw [hHBH]
      _ = 1 := by
            have hK1 : K * (K - 1) * K⁻¹ = K - 1 := by
              calc
                K * (K - 1) * K⁻¹ = (K - 1) * (K * K⁻¹) := by
                      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
                        Matrix.one_mul, Matrix.mul_assoc]
                _ = K - 1 := by rw [hKK, Matrix.mul_one]
            rw [hK1]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
            abel
  calc
    1 - H * M * H.transpose = (K⁻¹ * K) * (1 - H * M * H.transpose) := by
          rw [Matrix.nonsing_inv_mul K hK_unit, Matrix.one_mul]
    _ = K⁻¹ * (K * (1 - H * M * H.transpose)) := by simp only [Matrix.mul_assoc]
    _ = K⁻¹ := by rw [hprod, Matrix.mul_one]

end OMA.S_mo_486673_Proof

theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  have hA_psd : A.PosSemidef := OMA.S_mo_486673_Proof.laplacian_posSemidef hA
  have hA_herm : A.IsHermitian := hA_psd.1
  set U : OMA.S_mo_486673.Mat n := (hA_herm.eigenvectorUnitary : OMA.S_mo_486673.Mat n)
  set D : Fin n → ℝ := fun i => Real.sqrt (hA_herm.eigenvalues i)
  set H : OMA.S_mo_486673.Mat n := Matrix.diagonal D * star U
  have hHH : H.transpose * H = A := by
    have hD_symm : (Matrix.diagonal D).transpose = Matrix.diagonal D := Matrix.diagonal_transpose D
    have hstarU : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
    have hH_t : H.transpose = U * Matrix.diagonal D := by
      dsimp [H]
      rw [Matrix.transpose_mul, hD_symm, hstarU, Matrix.transpose_transpose]
    have hD_mul : Matrix.diagonal D * Matrix.diagonal D = Matrix.diagonal hA_herm.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hA_psd.eigenvalues_nonneg i)
    calc
      H.transpose * H = U * (Matrix.diagonal D * Matrix.diagonal D) * star U := by
            rw [hH_t]
            dsimp [H]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hA_herm.eigenvalues * star U := by rw [hD_mul]
      _ = ((Unitary.conjStarAlgAut ℝ (OMA.S_mo_486673.Mat n) hA_herm.eigenvectorUnitary)
            (Matrix.diagonal (RCLike.ofReal ∘ hA_herm.eigenvalues))) := by
            simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, U]
      _ = A := hA_herm.spectral_theorem.symm
  refine ⟨H, hHH, ?_⟩
  intro m X
  set B : OMA.S_mo_486673.Mat n := X.transpose * X
  set K : OMA.S_mo_486673.Mat n := 1 + H * B * H.transpose
  obtain ⟨hK, h12_r, h12_l⟩ := OMA.S_mo_486673_Proof.one_add_BA_invertible H X
  rw [hHH] at h12_r h12_l
  have hinv_eq : (1 + B * A)⁻¹ = 1 - B * H.transpose * K⁻¹ * H :=
    Matrix.inv_eq_right_inv h12_r
  set M : OMA.S_mo_486673.Mat n := (1 + B * A)⁻¹ * B
  have hM_exp : M = B - B * H.transpose * K⁻¹ * H * B := by
    dsimp [M]
    rw [hinv_eq, Matrix.sub_mul, Matrix.one_mul]
  have hHMH : 1 - H * M * H.transpose = K⁻¹ :=
    OMA.S_mo_486673_Proof.one_sub_H_M_Ht hK hM_exp
  constructor
  · intro hdiag
    refine ⟨M, ?_, ?_, hdiag, ?_⟩
    · -- M is positive semidefinite via M = Xᵀ * (1 + X * A * Xᵀ)⁻¹ * X
      set S : OMA.S_mo_486673.Mat m := 1 + X * A * X.transpose
      have hS_eq : S = 1 + (H * X.transpose).transpose * (H * X.transpose) := by
        dsimp [S]
        have h_rhs : (H * X.transpose).transpose = X * H.transpose := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [h_rhs, ← hHH]
        simp only [Matrix.mul_assoc]
      have hS : S.PosDef := by
        rw [hS_eq]
        exact OMA.S_mo_486673_Proof.one_add_gram_posDef (H * X.transpose)
      have hSS : S * S⁻¹ = 1 :=
        Matrix.mul_nonsing_inv S (OMA.S_mo_486673_Proof.posDef_isUnit hS)
      have hM_eq : M = X.transpose * S⁻¹ * X := by
        have hcalc : (1 + B * A) * (X.transpose * S⁻¹ * X) = B := by
          calc
            (1 + B * A) * (X.transpose * S⁻¹ * X)
                = X.transpose * (1 + X * A * X.transpose) * S⁻¹ * X := by
                  dsimp [B]
                  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
                  rw [← Matrix.mul_add]
            _ = X.transpose * (S * S⁻¹) * X := by
                  simp only [S, Matrix.mul_assoc]
            _ = B := by rw [hSS, Matrix.mul_one]
        calc
          M = (1 + B * A)⁻¹ * ((1 + B * A) * (X.transpose * S⁻¹ * X)) := by rw [hcalc]
          _ = ((1 + B * A)⁻¹ * (1 + B * A)) * (X.transpose * S⁻¹ * X) := by
                simp only [Matrix.mul_assoc]
          _ = X.transpose * S⁻¹ * X := by rw [hinv_eq, h12_l, Matrix.one_mul]
      rw [hM_eq]
      exact OMA.S_mo_486673_Proof.real_gram_posSemidef S⁻¹ hS.inv X
    · -- 1 - H * M * Hᵀ = K⁻¹ is positive definite
      rw [hHMH]
      exact hK.inv
    · -- generate H M = B
      have hB_symm : B.transpose = B := by
        dsimp [B]
        simp [Matrix.transpose_mul]
      have hM_symm : M.transpose = M := by
        have hKinv_symm : K⁻¹.transpose = K⁻¹ := by
          simpa [Matrix.IsHermitian] using hK.inv.1
        rw [hM_exp, Matrix.transpose_sub]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB_symm, hKinv_symm,
          Matrix.mul_assoc]
      have hK_unit : IsUnit K.det := OMA.S_mo_486673_Proof.posDef_isUnit hK
      have h_1BA_M : (1 + B * A) * M = B := by
        dsimp [M]
        rw [← Matrix.mul_assoc, hinv_eq, h12_r, Matrix.one_mul]
      have h_M_1AB : M * (1 + A * B) = B := by
        have := congrArg Matrix.transpose h_1BA_M
        have hA_symm : A.transpose = A := hA.1
        simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
          hM_symm, hB_symm, hA_symm, Matrix.mul_assoc] using this
      have h_MHt_K : M * H.transpose * K = B * H.transpose := by
        calc
          M * H.transpose * K = M * (1 + A * B) * H.transpose := by
                dsimp [K]
                rw [← hHH]
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = B * H.transpose := by rw [h_M_1AB]
      have hKinv_inv : (K⁻¹)⁻¹ = K := by
        refine Matrix.inv_eq_right_inv ?_
        exact Matrix.nonsing_inv_mul K hK_unit
      dsimp [OMA.S_mo_486673.generate]
      rw [hHMH, hKinv_inv, h_MHt_K]
      calc
        M + B * H.transpose * H * M = M + B * A * M := by
              rw [← hHH]
              simp only [Matrix.mul_assoc]
        _ = (1 + B * A) * M := by simp only [Matrix.add_mul, Matrix.one_mul]
        _ = B := h_1BA_M
  · rintro ⟨Y, _, hY_pd, hY_diag, hgen⟩
    set Q : OMA.S_mo_486673.Mat n := 1 - H * Y * H.transpose
    have hQ_unit : IsUnit Q.det := OMA.S_mo_486673_Proof.posDef_isUnit hY_pd
    have hQQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
    have hgen' : Y + Y * H.transpose * Q⁻¹ * H * Y = B := hgen
    have hBA_Y : (1 + B * A) * Y = B := by
      have hB_eq : B * A * Y = Y * H.transpose * Q⁻¹ * H * Y := by
        calc
          B * A * Y = (Y + Y * H.transpose * Q⁻¹ * H * Y) * (H.transpose * H) * Y := by
                rw [hgen', hHH]
          _ = Y * H.transpose * (1 + Q⁻¹ * (H * Y * H.transpose)) * H * Y := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
          _ = Y * H.transpose * (Q⁻¹ * (Q + H * Y * H.transpose)) * H * Y := by
                rw [Matrix.mul_add, ← hQQ]
                simp only [Matrix.mul_assoc, ← Matrix.mul_add]
          _ = Y * H.transpose * Q⁻¹ * H * Y := by
                have hQ1 : Q + H * Y * H.transpose = 1 := sub_add_cancel 1 (H * Y * H.transpose)
                rw [hQ1, Matrix.mul_one]
      calc
        (1 + B * A) * Y = Y + B * A * Y := by simp only [Matrix.add_mul, Matrix.one_mul]
        _ = Y + Y * H.transpose * Q⁻¹ * H * Y := by rw [hB_eq]
        _ = B := hgen'
    have hY_eq : Y = M := by
      calc
        Y = ((1 + B * A)⁻¹ * (1 + B * A)) * Y := by rw [hinv_eq, h12_l, Matrix.one_mul]
        _ = M := by rw [Matrix.mul_assoc, hBA_Y]
    simpa only [M, hY_eq] using hY_diag
