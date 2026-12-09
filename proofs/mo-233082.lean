import OMAStatements.S_mo_233082
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-233082`: Optimal positive definite approximation for the algebraic Riccati residual

Given real symmetric positive definite `A` and `C`, we construct a symmetric positive definite
square root `S` of `A` from `Matrix.IsHermitian.spectral_theorem` and orthogonally diagonalize
`M = S * C * S = V * diagonal d * Vᵀ` with `d i > 0`. Setting `T = S * V` gives `IsUnit T`,
`A = T * Tᵀ`, and `Tᵀ * C * T = diagonal d`.

For any positive definite `X`, substituting `Y = Tᵀ * X * T` transforms the similarity residual
to `T⁻¹ * (A * X + X⁻¹ * C - 1) * T = Y + Y⁻¹ * diagonal d - 1`. At
`B = Tᵀ⁻¹ * diagonal (best ∘ d) * T⁻¹`, `Y = diagonal (best ∘ d)` makes the residual diagonal with
entries `max 0 (2 * √(d i) - 1)`. For arbitrary `X.PosDef`, `Y.PosDef` admits a symmetric square
root `R` whose Cauchy–Schwarz inequality gives `1 ≤ Y i i * Y⁻¹ i i`, so AM–GM yields
`Y i i + Y⁻¹ i i * d i - 1 ≥ 2 * √(d i) - 1`, and summing squared diagonal entries bounds
`loss A X C T` below by `loss A B C T`.
-/

namespace OMA.Mo233082Proof

open scoped BigOperators Matrix
open OMA.S_mo_233082

private lemma star_eq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma exists_posDef_sqrt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ Sᵀ = S ∧ S * S = M := by
  let u := hM.1.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℝ := (u : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hM.1.eigenvalues
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self u
    rwa [Unitary.coe_star, star_eq_transpose] at h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self u
    rwa [star_eq_transpose] at h
  have hUunit : IsUnit U := ⟨⟨U, Uᵀ, hUUt, hUtU⟩, rfl⟩
  have hM_eq : M = U * Matrix.diagonal lam * Uᵀ := by
    have hspec := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp, star_eq_transpose] at hspec
    exact hspec
  let s : Fin n → ℝ := fun i => Real.sqrt (lam i)
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal s * Uᵀ
  refine ⟨S, ?_, ?_, ?_⟩
  · have hS_eq : S = U * Matrix.diagonal s * star U := by
      dsimp only [S]
      rw [star_eq_transpose]
    rw [hS_eq]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hUunit).mpr
      (Matrix.posDef_diagonal_iff.mpr fun i => Real.sqrt_pos.mpr (hM.eigenvalues_pos i))
  · dsimp only [S]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · calc S * S
        = U * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s * Uᵀ := by
            simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᵀ := by
            rw [hUtU, mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => s i * s i) = lam :=
              funext fun i => Real.mul_self_sqrt (le_of_lt (hM.eigenvalues_pos i))
            rw [hdiag]
      _ = M := hM_eq.symm

private lemma diag_mul_inv_diag_ge_one {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) (i : Fin n) :
    0 < Y i i ∧ 0 < Y⁻¹ i i ∧ 1 ≤ Y i i * Y⁻¹ i i := by
  obtain ⟨R, hRpos, hRsymm, hRsq⟩ := exists_posDef_sqrt hY
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRpos.isUnit
  have hRinv_symm : R⁻¹ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hRsymm]
  have hYinv_sq : R⁻¹ * R⁻¹ = Y⁻¹ := by
    rw [← Matrix.mul_inv_rev, hRsq]
  have hR_ent : ∀ k : Fin n, R i k = R k i := fun k => by
    have h := congr_fun (congr_fun hRsymm k) i
    simpa [Matrix.transpose_apply] using h
  have hRinv_ent : ∀ k : Fin n, R⁻¹ i k = R⁻¹ k i := fun k => by
    have h := congr_fun (congr_fun hRinv_symm k) i
    simpa [Matrix.transpose_apply] using h
  have hYii : Y i i = ∑ k : Fin n, (R k i) ^ 2 := by
    rw [← hRsq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR_ent k, sq]
  have hYinvii : Y⁻¹ i i = ∑ k : Fin n, (R⁻¹ k i) ^ 2 := by
    rw [← hYinv_sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hRinv_ent k, sq]
  have hone : (1 : ℝ) = ∑ k : Fin n, R k i * R⁻¹ k i := by
    calc (1 : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) i i := by simp
      _ = (R * R⁻¹) i i := by rw [Matrix.mul_nonsing_inv R hRdet]
      _ = ∑ k : Fin n, R i k * R⁻¹ k i := by rw [Matrix.mul_apply]
      _ = ∑ k : Fin n, R k i * R⁻¹ k i :=
            Finset.sum_congr rfl fun k _ => by rw [hR_ent k]
  have hcs : 1 ≤ Y i i * Y⁻¹ i i := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => R k i) (fun k => R⁻¹ k i)
    rw [← hone, ← hYii, ← hYinvii, one_pow] at h1
    exact h1
  have hYnn : 0 ≤ Y i i := by
    rw [hYii]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hYinvnn : 0 ≤ Y⁻¹ i i := by
    rw [hYinvii]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨?_, ?_, hcs⟩
  · by_contra hle
    have h0 : Y i i = 0 := le_antisymm (not_lt.mp hle) hYnn
    rw [h0, zero_mul] at hcs
    linarith
  · by_contra hle
    have h0 : Y⁻¹ i i = 0 := le_antisymm (not_lt.mp hle) hYinvnn
    rw [h0, mul_zero] at hcs
    linarith

private lemma best_pos {δ : ℝ} (hδ : 0 < δ) : 0 < best δ := by
  unfold best
  split_ifs
  · have hnn : 0 ≤ Real.sqrt (1 - 4 * δ) := Real.sqrt_nonneg _
    linarith
  · exact Real.sqrt_pos.mpr hδ

private lemma best_residual {δ : ℝ} (hδ : 0 < δ) :
    best δ + (best δ)⁻¹ * δ - 1 = max 0 (2 * Real.sqrt δ - 1) := by
  unfold best
  split_ifs with h
  · have hle : 2 * Real.sqrt δ ≤ 1 := by
      nlinarith [Real.sq_sqrt (le_of_lt hδ), Real.sqrt_nonneg δ]
    rw [max_eq_left (by linarith)]
    set s := Real.sqrt (1 - 4 * δ)
    have hsq : s ^ 2 = 1 - 4 * δ := Real.sq_sqrt (by linarith)
    set b := (1 + s) / 2
    have hb_pos : 0 < b := by
      have : 0 ≤ s := Real.sqrt_nonneg _
      dsimp only [b]
      linarith
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have hquad : b * b - b + δ = 0 := by
      have h1 : b * b - b + δ = (s ^ 2 - (1 - 4 * δ)) / 4 := by
        dsimp only [b]
        ring
      rw [h1, hsq]
      ring
    calc b + b⁻¹ * δ - 1
        = b⁻¹ * (b * b - b + δ) := by
            rw [mul_add, mul_sub, inv_mul_cancel_left₀ hb_ne, inv_mul_cancel₀ hb_ne]
            ring
      _ = 0 := by rw [hquad, mul_zero]
  · have hgt : 1 < 2 * Real.sqrt δ := by
      nlinarith [Real.sq_sqrt (le_of_lt hδ), Real.sqrt_nonneg δ]
    rw [max_eq_right (by linarith)]
    have hs_ne : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hδ)
    calc Real.sqrt δ + (Real.sqrt δ)⁻¹ * δ - 1
        = Real.sqrt δ + (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) - 1 := by
            rw [Real.mul_self_sqrt (le_of_lt hδ)]
      _ = Real.sqrt δ + Real.sqrt δ - 1 := by rw [inv_mul_cancel_left₀ hs_ne]
      _ = 2 * Real.sqrt δ - 1 := by ring

private lemma residual_transform {n : ℕ} {A C T X : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hTunit : IsUnit T) (hAeq : A = T * Tᵀ)
    (hCeq : Tᵀ * C * T = Matrix.diagonal d) :
    let Y := Tᵀ * X * T
    T⁻¹ * (A * X + X⁻¹ * C - 1) * T = Y + Y⁻¹ * Matrix.diagonal d - 1 := by
  intro Y
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hTtdet : IsUnit Tᵀ.det := by
    rw [Matrix.det_transpose]
    exact hTdet
  have hTtinvTt : Tᵀ⁻¹ * Tᵀ = 1 := Matrix.nonsing_inv_mul Tᵀ hTtdet
  have hYinv : Y⁻¹ = T⁻¹ * X⁻¹ * Tᵀ⁻¹ := by
    dsimp only [Y]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h1 : T⁻¹ * (A * X) * T = Y := by
    rw [hAeq]
    calc T⁻¹ * (T * Tᵀ * X) * T
        = (T⁻¹ * T) * (Tᵀ * X * T) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hTinvT, one_mul]
  have h2 : T⁻¹ * (X⁻¹ * C) * T = Y⁻¹ * Matrix.diagonal d := by
    rw [hYinv, ← hCeq]
    calc T⁻¹ * (X⁻¹ * C) * T
        = T⁻¹ * X⁻¹ * (1 * (C * T)) := by simp only [Matrix.mul_assoc, one_mul]
      _ = T⁻¹ * X⁻¹ * ((Tᵀ⁻¹ * Tᵀ) * (C * T)) := by rw [hTtinvTt]
      _ = T⁻¹ * X⁻¹ * Tᵀ⁻¹ * (Tᵀ * C * T) := by simp only [Matrix.mul_assoc]
  have h3 : T⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) * T = 1 := by
    rw [mul_one, hTinvT]
  rw [mul_sub, mul_add, sub_mul, add_mul, h1, h2, h3]

end OMA.Mo233082Proof

open scoped BigOperators Matrix
open OMA.S_mo_233082 OMA.Mo233082Proof

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  intro n A C hA hC
  obtain ⟨S, hSpos, hSsymm, hSsq⟩ := exists_posDef_sqrt hA
  let M : Matrix (Fin n) (Fin n) ℝ := S * C * S
  have hMpos : M.PosDef := by
    have hMeq : M = star S * C * S := by
      dsimp only [M]
      rw [star_eq_transpose, hSsymm]
    rw [hMeq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSpos.isUnit).mpr hC
  let v := hMpos.1.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := (v : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hMpos.1.eigenvalues
  have hVVt : V * Vᵀ = 1 := by
    have h := Unitary.coe_mul_star_self v
    rwa [Unitary.coe_star, star_eq_transpose] at h
  have hVtV : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self v
    rwa [star_eq_transpose] at h
  have hVunit : IsUnit V := ⟨⟨V, Vᵀ, hVVt, hVtV⟩, rfl⟩
  have hM_eq : M = V * Matrix.diagonal d * Vᵀ := by
    have hspec := hMpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp, star_eq_transpose] at hspec
    exact hspec
  let T : Matrix (Fin n) (Fin n) ℝ := S * V
  have hTunit : IsUnit T := hSpos.isUnit.mul hVunit
  have hAeq : A = T * Tᵀ := by
    calc A = S * S := hSsq.symm
      _ = S * 1 * S := by rw [mul_one]
      _ = S * (V * Vᵀ) * Sᵀ := by rw [hVVt, hSsymm]
      _ = (S * V) * (S * V)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hCeq : Tᵀ * C * T = Matrix.diagonal d := by
    calc Tᵀ * C * T
        = Vᵀ * (Sᵀ * C * S) * V := by
            dsimp only [T]
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = Vᵀ * M * V := by rw [hSsymm]
      _ = (Vᵀ * V) * Matrix.diagonal d * (Vᵀ * V) := by
            rw [hM_eq]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hVtV, one_mul, mul_one]
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i => hMpos.eigenvalues_pos i
  let b : Fin n → ℝ := best ∘ d
  let B : Matrix (Fin n) (Fin n) ℝ := Tᵀ⁻¹ * Matrix.diagonal b * T⁻¹
  have hb_pos : ∀ i : Fin n, 0 < b i := fun i => best_pos (hd_pos i)
  have hTinv_unit : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hTunit
  have hBpos : B.PosDef := by
    have hBeq : B = star T⁻¹ * Matrix.diagonal b * T⁻¹ := by
      dsimp only [B]
      rw [star_eq_transpose, Matrix.transpose_nonsing_inv]
    rw [hBeq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hTinv_unit).mpr (Matrix.posDef_diagonal_iff.mpr hb_pos)
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hTtdet : IsUnit Tᵀ.det := by
    rw [Matrix.det_transpose]
    exact hTdet
  have hYB : Tᵀ * B * T = Matrix.diagonal b := by
    calc Tᵀ * B * T
        = (Tᵀ * Tᵀ⁻¹) * Matrix.diagonal b * (T⁻¹ * T) := by
            dsimp only [B]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal b := by
            rw [Matrix.mul_nonsing_inv Tᵀ hTtdet, Matrix.nonsing_inv_mul T hTdet, one_mul, mul_one]
  have hdiag_inv : (Matrix.diagonal b)⁻¹ = Matrix.diagonal (fun i => (b i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (ne_of_gt (hb_pos i))]
    · simp [hij]
  have hEB : T⁻¹ * (A * B + B⁻¹ * C - 1) * T =
      Matrix.diagonal (fun i => max 0 (2 * Real.sqrt (d i) - 1)) := by
    rw [residual_transform hTunit hAeq hCeq, hYB, hdiag_inv, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact best_residual (hd_pos i)
    · simp [hij]
  have hlossB : loss A B C T = ∑ i : Fin n, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    unfold loss
    dsimp only
    rw [hEB]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  refine ⟨T, d, hTunit, hAeq, hCeq, hd_pos, hBpos, hlossB, ?_⟩
  intro X hX
  rw [hlossB]
  unfold loss
  dsimp only
  rw [residual_transform hTunit hAeq hCeq]
  let Y : Matrix (Fin n) (Fin n) ℝ := Tᵀ * X * T
  have hYpos : Y.PosDef := by
    have hYeq : Y = star T * X * T := by
      dsimp only [Y]
      rw [star_eq_transpose]
    rw [hYeq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hTunit).mpr hX
  let E : Matrix (Fin n) (Fin n) ℝ := Y + Y⁻¹ * Matrix.diagonal d - 1
  calc ∑ i : Fin n, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2
      ≤ ∑ i : Fin n, (E i i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨hYii_pos, hYinvii_pos, hprod_ge⟩ := diag_mul_inv_diag_ge_one hYpos i
        have hEii : E i i = Y i i + Y⁻¹ i i * d i - 1 := by
          simp [E, Matrix.mul_diagonal]
        have hamgm : 2 * Real.sqrt (d i) ≤ Y i i + Y⁻¹ i i * d i := by
          have h1 : 2 * Real.sqrt (Y i i * (Y⁻¹ i i * d i)) ≤ Y i i + Y⁻¹ i i * d i := by
            have hsq := sq_nonneg (Real.sqrt (Y i i) - Real.sqrt (Y⁻¹ i i * d i))
            have hmul := Real.sqrt_mul (le_of_lt hYii_pos) (Y⁻¹ i i * d i)
            nlinarith [Real.sq_sqrt (le_of_lt hYii_pos),
              Real.sq_sqrt (le_of_lt (mul_pos hYinvii_pos (hd_pos i)))]
          have h2 : d i ≤ Y i i * (Y⁻¹ i i * d i) := by
            have := mul_le_mul_of_nonneg_right hprod_ge (le_of_lt (hd_pos i))
            linarith
          have h3 : Real.sqrt (d i) ≤ Real.sqrt (Y i i * (Y⁻¹ i i * d i)) :=
            Real.sqrt_le_sqrt h2
          linarith
        have hmax_le : max 0 (2 * Real.sqrt (d i) - 1) ≤ |E i i| := by
          refine max_le (abs_nonneg _) ?_
          exact le_trans (by linarith) (le_abs_self (E i i))
        have hsq_le : (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ≤ |E i i| ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
        simpa only [sq_abs] using hsq_le
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun j => (E i j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
