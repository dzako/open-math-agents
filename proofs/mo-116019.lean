import OMAStatements.S_mo_116019

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.Proof_mo_116019

private lemma l2_opNorm_sq_le_sum_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  let S : ℝ := √(∑ i, ∑ j, M i j ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hM : ‖M‖ ≤ S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    calc
      ∑ i : ι, (∑ j : ι, M i j * x j) ^ 2
          ≤ ∑ i : ι, (∑ j : ι, M i j ^ 2) * (∑ j : ι, x j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x
      _ = (∑ i : ι, ∑ j : ι, M i j ^ 2) * (∑ j : ι, x j ^ 2) := by
        rw [← Finset.sum_mul]
      _ = (S * ‖x‖) ^ 2 := by
        rw [mul_pow, hS_sq, EuclideanSpace.real_norm_sq_eq]
  calc
    ‖M‖ ^ 2 ≤ S ^ 2 := sq_le_sq' (by linarith [norm_nonneg M]) hM
    _ = ∑ i, ∑ j, M i j ^ 2 := hS_sq

private lemma isometry_mulVec_of_transpose_mul_self {m k : ℕ}
    (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (hQ : Qᵀ * Q = 1) (y : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (Q *ᵥ y)‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ i, (Q *ᵥ y) i ^ 2 = (Q *ᵥ y) i * (Q *ᵥ y) i := fun i => sq _
  calc
    ∑ i : Fin m ⊕ Fin k, (WithLp.toLp 2 (Q *ᵥ y) i) ^ 2
        = ∑ i : Fin m ⊕ Fin k, (Q *ᵥ y) i * (Q *ᵥ y) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    _ = ∑ i : Fin m ⊕ Fin k, (∑ j : Fin m, Q i j * y j) * (∑ l : Fin m, Q i l * y l) := rfl
    _ = ∑ j : Fin m, ∑ l : Fin m, (∑ i : Fin m ⊕ Fin k, Q i j * Q i l) * (y j * y l) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin m, ∑ l : Fin m, ((Qᵀ * Q) j l) * (y j * y l) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      simp [Matrix.mul_apply]
    _ = ∑ j : Fin m, y j ^ 2 := by
      rw [hQ]
      simp [Matrix.one_apply, sq]

private lemma l2_opNorm_fromBlocks_one {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ max ‖M‖ 1 := by
  have hmax_nonneg : 0 ≤ max ‖M‖ 1 := le_trans zero_le_one (le_max_right _ _)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hmax_nonneg fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax_nonneg (norm_nonneg _))).mp ?_
  let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x (Sum.inl i))
  let x₂ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j => x (Sum.inr j))
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hMx₁ : ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M x₁‖ ≤ ‖M‖ * ‖x₁‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).le_opNorm x₁
  have hMx₁_sq : ∑ i : Fin m, (M *ᵥ x₁) i ^ 2 ≤ (‖M‖ * ‖x₁‖) ^ 2 := by
    have := sq_le_sq' (by linarith [norm_nonneg (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M x₁)]) hMx₁
    rw [EuclideanSpace.real_norm_sq_eq] at this
    simpa [Matrix.ofLp_toEuclideanCLM] using this
  have h_apply : ‖toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ)
      (fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)) x‖ ^ 2 =
      ∑ i : Fin m, (M *ᵥ x₁) i ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁]
    · rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₂,
        Matrix.one_apply]
  rw [h_apply, mul_pow, hx]
  have hM_sq : ‖M‖ ^ 2 ≤ (max ‖M‖ 1) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg M]) (le_max_left _ _)
  have h1_sq : (1 : ℝ) ^ 2 ≤ (max ‖M‖ 1) ^ 2 :=
    sq_le_sq' (by linarith) (le_max_right _ _)
  calc
    ∑ i : Fin m, (M *ᵥ x₁) i ^ 2 + ‖x₂‖ ^ 2
        ≤ (‖M‖ * ‖x₁‖) ^ 2 + 1 ^ 2 * ‖x₂‖ ^ 2 := by
      linarith
    _ = ‖M‖ ^ 2 * ‖x₁‖ ^ 2 + 1 ^ 2 * ‖x₂‖ ^ 2 := by ring
    _ ≤ (max ‖M‖ 1) ^ 2 * ‖x₁‖ ^ 2 + (max ‖M‖ 1) ^ 2 * ‖x₂‖ ^ 2 := by
      have h1 : ‖M‖ ^ 2 * ‖x₁‖ ^ 2 ≤ (max ‖M‖ 1) ^ 2 * ‖x₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)
      have h2 : 1 ^ 2 * ‖x₂‖ ^ 2 ≤ (max ‖M‖ 1) ^ 2 * ‖x₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1_sq (sq_nonneg _)
      linarith
    _ = (max ‖M‖ 1) ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by ring

private lemma part1 :
    ∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
      (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      OMA.S_mo_116019.Setup A₀ A₁ Q R ∧
        OMA.S_mo_116019.cond (fromCols A₀ A₁) < OMA.S_mo_116019.cond (fromCols Q A₁) := by
  let Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.of fun i j => match i, j with
      | Sum.inl 0, 0 => 1
      | Sum.inl 1, 1 => 1
      | _, _ => 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 0, 4 / 5]
  let A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := Q * R
  let A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i _ => match i with
      | Sum.inl 0 => 4
      | Sum.inl 1 => 2
      | Sum.inr 0 => 1
  let A := fromCols A₀ A₁
  let Ap := fromCols Q A₁
  let Ainv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.of fun i j => match i, j with
      | Sum.inl 0, Sum.inl 0 => 1
      | Sum.inl 0, Sum.inl 1 => -3 / 4
      | Sum.inl 0, Sum.inr 0 => -5 / 2
      | Sum.inl 1, Sum.inl 1 => 5 / 4
      | Sum.inl 1, Sum.inr 0 => -5 / 2
      | Sum.inr 0, Sum.inr 0 => 1
      | _, _ => 0
  let Apinv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.of fun i j => match i, j with
      | Sum.inl 0, Sum.inl 0 => 1
      | Sum.inl 0, Sum.inr 0 => -4
      | Sum.inl 1, Sum.inl 1 => 1
      | Sum.inl 1, Sum.inr 0 => -2
      | Sum.inr 0, Sum.inr 0 => 1
      | _, _ => 0
  have hA_mul : A * Ainv = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [A, A₀, A₁, Q, R, Ainv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [A, A₀, A₁, Q, R, Ainv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [A, A₀, A₁, Q, R, Ainv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [A, A₀, A₁, Q, R, Ainv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
  have hAp_mul : Ap * Apinv = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [Ap, A₁, Q, Apinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [Ap, A₁, Q, Apinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [Ap, A₁, Q, Apinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [Ap, A₁, Q, Apinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.one_apply] <;> norm_num
  have hA_det : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨Ainv.det, by rw [← Matrix.det_mul, hA_mul, Matrix.det_one]⟩
  have hA_inv : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hA_mul
  have hAp_inv : Ap⁻¹ = Apinv := Matrix.inv_eq_right_inv hAp_mul
  refine ⟨A₀, A₁, Q, R, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, rfl, hA_det⟩
    · intro j
      fin_cases j <;>
        simp [A₀, Q, R, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Fintype.sum_sum_type, Matrix.mul_apply, Matrix.one_apply]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [R]
  · have hA_frob : ∑ i, ∑ j, A i j ^ 2 = 23 := by
      simp [A, A₀, A₁, Q, R, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mul_apply]
      norm_num
    have hAinv_frob : ∑ i, ∑ j, Ainv i j ^ 2 = 133 / 8 := by
      simp [Ainv, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
    have hA_sq : ‖A‖ ^ 2 ≤ 23 := (l2_opNorm_sq_le_sum_sq A).trans_eq hA_frob
    have hAinv_sq : ‖A⁻¹‖ ^ 2 ≤ 133 / 8 := by
      rw [hA_inv]
      exact (l2_opNorm_sq_le_sum_sq Ainv).trans_eq hAinv_frob
    have hcondA_sq : OMA.S_mo_116019.cond A ^ 2 ≤ 23 * (133 / 8) := by
      rw [OMA.S_mo_116019.cond, mul_pow]
      exact mul_le_mul hA_sq hAinv_sq (sq_nonneg _) (by positivity)
    let u : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := WithLp.toLp 2 (Pi.single (Sum.inr 0) 1)
    have hu : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [u, Pi.single_apply]
    have hAp_lb : 21 ≤ ‖Ap‖ ^ 2 := by
      have h1 : ‖toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Ap u‖ ≤ ‖Ap‖ * ‖u‖ := by
        simpa [Matrix.l2_opNorm_toEuclideanCLM] using
          (toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Ap).le_opNorm u
      rw [hu, mul_one] at h1
      have h2 := sq_le_sq' (by linarith [norm_nonneg (toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Ap u)]) h1
      have hval : ‖toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Ap u‖ ^ 2 = 21 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, u, Pi.single_apply, Ap, A₁, Q]
        norm_num
      linarith
    have hApinv_lb : 21 ≤ ‖Ap⁻¹‖ ^ 2 := by
      rw [hAp_inv]
      have h1 : ‖toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Apinv u‖ ≤ ‖Apinv‖ * ‖u‖ := by
        simpa [Matrix.l2_opNorm_toEuclideanCLM] using
          (toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Apinv).le_opNorm u
      rw [hu, mul_one] at h1
      have h2 := sq_le_sq' (by linarith [norm_nonneg (toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Apinv u)]) h1
      have hval : ‖toEuclideanCLM (n := Fin 2 ⊕ Fin 1) (𝕜 := ℝ) Apinv u‖ ^ 2 = 21 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, u, Pi.single_apply, Apinv]
        norm_num
      linarith
    have hcondAp_sq : 441 ≤ OMA.S_mo_116019.cond Ap ^ 2 := by
      rw [OMA.S_mo_116019.cond, mul_pow]
      calc
        (441 : ℝ) = 21 * 21 := by norm_num
        _ ≤ ‖Ap‖ ^ 2 * ‖Ap⁻¹‖ ^ 2 := mul_le_mul hAp_lb hApinv_lb (by positivity) (sq_nonneg _)
    have hsq_lt : OMA.S_mo_116019.cond A ^ 2 < OMA.S_mo_116019.cond Ap ^ 2 := by
      linarith
    have hA_nonneg : 0 ≤ OMA.S_mo_116019.cond A := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hAp_nonneg : 0 ≤ OMA.S_mo_116019.cond Ap := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith

private lemma part2 (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hm : 0 < m) (hsetup : OMA.S_mo_116019.Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧
      OMA.S_mo_116019.cond (fromCols Q A₁) ≤ OMA.S_mo_116019.cond (fromCols A₀ A₁) ^ 2 := by
  rcases hsetup with ⟨hA₀, hQ, _, hQR, hAdet⟩
  let A := fromCols A₀ A₁
  let Ap := fromCols Q A₁
  let D : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks R 0 0 1
  have hAD : A = Ap * D := by
    ext i j
    rcases j with j | j
    · simp [A, Ap, D, hQR, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [A, Ap, D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hdet_D : D.det = R.det := by
    simp [D, Matrix.det_fromBlocks_zero₂₁]
  have hdet_eq : A.det = Ap.det * R.det := by
    rw [hAD, Matrix.det_mul, hdet_D]
  have hAp_det : IsUnit Ap.det := by
    rw [hdet_eq] at hAdet
    exact isUnit_of_mul_isUnit_left hAdet
  have hR_det : IsUnit R.det := by
    rw [hdet_eq] at hAdet
    exact isUnit_of_mul_isUnit_right hAdet
  refine ⟨hAp_det, ?_⟩
  let Dinv : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks R⁻¹ 0 0 1
  have hR_mul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hD_mul : D * Dinv = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, Dinv, Matrix.mul_apply, Fintype.sum_sum_type, hR_mul, Matrix.one_apply]
    · have := congr_fun (congr_fun hR_mul i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hD_inv_mul : Dinv * D = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, Dinv, Matrix.mul_apply, Fintype.sum_sum_type, hR_inv_mul, Matrix.one_apply]
    · have := congr_fun (congr_fun hR_inv_mul i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hAp_eq : Ap = A * Dinv := by
    rw [hAD, Matrix.mul_assoc, hD_mul, Matrix.mul_one]
  have hAp_inv_eq : Ap⁻¹ = D * A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAp_eq, Matrix.mul_assoc, ← Matrix.mul_assoc Dinv D A⁻¹, hD_inv_mul, Matrix.one_mul, hA_mul]
  have h1_le_A : 1 ≤ ‖A‖ := by
    let j₀ : Fin m := ⟨0, hm⟩
    let e₀ : EuclideanSpace ℝ (Fin m ⊕ Fin k) := WithLp.toLp 2 (Pi.single (Sum.inl j₀) 1)
    have he₀ : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [e₀, Pi.single_apply]
    have hAe₀ : ‖toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcol : ∀ i, (A *ᵥ e₀) i = A₀ i j₀ := by
        intro i
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e₀, Pi.single_apply, A]
      simp_rw [Matrix.ofLp_toEuclideanCLM, hcol]
      simpa using hA₀ j₀
    have hle := (toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A).le_opNorm e₀
    rw [Matrix.l2_opNorm_toEuclideanCLM, hAe₀, he₀, mul_one] at hle
    exact hle
  have h1_le_Ainv : 1 ≤ ‖A⁻¹‖ := by
    let j₀ : Fin m := ⟨0, hm⟩
    let e₀ : EuclideanSpace ℝ (Fin m ⊕ Fin k) := WithLp.toLp 2 (Pi.single (Sum.inl j₀) 1)
    have he₀ : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [e₀, Pi.single_apply]
    let y₀ := toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A e₀
    have hy₀ : ‖y₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcol : ∀ i, (A *ᵥ e₀) i = A₀ i j₀ := by
        intro i
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e₀, Pi.single_apply, A]
      simp_rw [y₀, Matrix.ofLp_toEuclideanCLM, hcol]
      simpa using hA₀ j₀
    have hAinv_y₀ : toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A⁻¹ y₀ = e₀ := by
      ext i
      have hmv : A⁻¹ *ᵥ (A *ᵥ e₀) = e₀ := by
        rw [Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec]
      simpa [y₀, Matrix.ofLp_toEuclideanCLM] using congr_fun hmv i
    have hle := (toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A⁻¹).le_opNorm y₀
    rw [Matrix.l2_opNorm_toEuclideanCLM, hAinv_y₀, he₀, hy₀, mul_one] at hle
    exact hle
  have hR_le_A : ‖R‖ ≤ ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    let x' : EuclideanSpace ℝ (Fin m ⊕ Fin k) := WithLp.toLp 2 (Sum.elim x 0)
    have hx' : ‖x'‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq]
      simp [x']
    have hAx' : A *ᵥ x' = Q *ᵥ (R *ᵥ x) := by
      have h1 : A *ᵥ x' = A₀ *ᵥ x := by
        ext i
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x', A]
      rw [h1, hQR, Matrix.mulVec_mulVec]
    have hnorm_eq : ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ) R x‖ =
        ‖toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A x'‖ := by
      have h1 := isometry_mulVec_of_transpose_mul_self Q hQ (WithLp.toLp 2 (R *ᵥ x))
      have h2 : WithLp.toLp 2 (Q *ᵥ (R *ᵥ x)) =
          toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A x' := by
        ext i
        simpa [Matrix.ofLp_toEuclideanCLM] using congr_fun hAx'.symm i
      rw [← h2, h1]
      rfl
    rw [hnorm_eq, ← hx']
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A).le_opNorm x'
  have hRinv_le_Ainv : ‖R⁻¹‖ ≤ ‖A⁻¹‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A⁻¹) fun y => ?_
    let x : Fin m → ℝ := R⁻¹ *ᵥ y
    let x' : EuclideanSpace ℝ (Fin m ⊕ Fin k) := WithLp.toLp 2 (Sum.elim x 0)
    let qy : EuclideanSpace ℝ (Fin m ⊕ Fin k) := WithLp.toLp 2 (Q *ᵥ y)
    have hqy : ‖qy‖ = ‖y‖ := isometry_mulVec_of_transpose_mul_self Q hQ y
    have hAx' : A *ᵥ x' = Q *ᵥ y := by
      have hmul : A₀ *ᵥ x = Q *ᵥ y := by
        dsimp only [x]
        rw [hQR, Matrix.mulVec_mulVec, Matrix.mul_assoc Q R R⁻¹, hR_mul, Matrix.mul_one]
      ext i
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x', A] using congr_fun hmul i
    have hAinv_qy : toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A⁻¹ qy = x' := by
      ext i
      have hmv : A⁻¹ *ᵥ (Q *ᵥ y) = x' := by
        rw [← hAx', Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec]
      simpa [qy, Matrix.ofLp_toEuclideanCLM] using congr_fun hmv i
    have hnorm_eq : ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ) R⁻¹ y‖ = ‖x'‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [Matrix.ofLp_toEuclideanCLM, x, x']
    rw [hnorm_eq, ← hAinv_qy, ← hqy]
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := Fin m ⊕ Fin k) (𝕜 := ℝ) A⁻¹).le_opNorm qy
  have hD_le_A : ‖D‖ ≤ ‖A‖ :=
    (l2_opNorm_fromBlocks_one R).trans (max_le hR_le_A h1_le_A)
  have hDinv_le_Ainv : ‖Dinv‖ ≤ ‖A⁻¹‖ :=
    (l2_opNorm_fromBlocks_one R⁻¹).trans (max_le hRinv_le_Ainv h1_le_Ainv)
  have hAp_le : ‖Ap‖ ≤ ‖A‖ * ‖A⁻¹‖ := by
    calc
      ‖Ap‖ = ‖A * Dinv‖ := by rw [hAp_eq]
      _ ≤ ‖A‖ * ‖Dinv‖ := Matrix.l2_opNorm_mul A Dinv
      _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul_of_nonneg_left hDinv_le_Ainv (norm_nonneg A)
  have hApinv_le : ‖Ap⁻¹‖ ≤ ‖A‖ * ‖A⁻¹‖ := by
    calc
      ‖Ap⁻¹‖ = ‖D * A⁻¹‖ := by rw [hAp_inv_eq]
      _ ≤ ‖D‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul D A⁻¹
      _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul_of_nonneg_right hD_le_A (norm_nonneg A⁻¹)
  calc
    OMA.S_mo_116019.cond Ap = ‖Ap‖ * ‖Ap⁻¹‖ := rfl
    _ ≤ (‖A‖ * ‖A⁻¹‖) * (‖A‖ * ‖A⁻¹‖) :=
      mul_le_mul hAp_le hApinv_le (norm_nonneg Ap⁻¹) (mul_nonneg (norm_nonneg A) (norm_nonneg A⁻¹))
    _ = OMA.S_mo_116019.cond A ^ 2 := by
      rw [OMA.S_mo_116019.cond, sq]

end OMA.Proof_mo_116019

theorem OMA.solution : type_of% @OMA.S_mo_116019.main :=
  ⟨OMA.Proof_mo_116019.part1, OMA.Proof_mo_116019.part2⟩
