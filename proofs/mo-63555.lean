import OMAStatements.S_mo_63555

open Matrix Finset

namespace OMA.S_mo_63555_Proof

open OMA.S_mo_63555

private noncomputable def mkC {n : ℕ} (d z : Fin n → ℝ) (i : Fin n) : ℝ :=
  z i * (1 - ∑ k ∈ (Finset.Iio i).attach, mkC d z k.1 ^ 2) / d i
termination_by i.1
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp k.2)

private lemma mkC_eq {n : ℕ} (d z : Fin n → ℝ) (i : Fin n) :
    mkC d z i = z i * (1 - ∑ k ∈ Finset.Iio i, mkC d z k ^ 2) / d i := by
  rw [mkC, Finset.sum_attach (Finset.Iio i) (fun k => mkC d z k ^ 2)]

private lemma lower_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    lower M ↔ ∀ i j : Fin n, i < j → M i j = 0 := by
  simp [lower, Matrix.BlockTriangular]

private lemma det_of_lower {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : lower M) :
    M.det = ∏ i : Fin n, M i i :=
  Matrix.det_of_lowerTriangular M (fun i j hij => (lower_iff M).mp hM i j hij)

private lemma isUnit_of_lower {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : lower M) (hpos : ∀ i, 0 < M i i) : IsUnit M.det := by
  rw [det_of_lower hM]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hpos i))

private lemma lower_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : lower M) (hpos : ∀ i, 0 < M i i) : lower M⁻¹ := by
  have hu : IsUnit M.det := isUnit_of_lower hM hpos
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hM0 : ∀ i j : Fin n, i < j → M i j = 0 := (lower_iff M).mp hM
  rw [lower_iff]
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ j' : Fin n, n - j'.1 = d → i < j' → M⁻¹ i j' = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j' hd hij'
      have h0 : (M⁻¹ * M) i j' = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_lt hij')]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ k : Fin n, M⁻¹ i k * M k j' = M⁻¹ i j' * M j' j' := by
        rw [Finset.sum_eq_single j']
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · rw [hM0 k j' hlt, mul_zero]
          · have hk_lt : j'.1 < k.1 := Fin.lt_def.mp hgt
            have hk_n : k.1 < n := k.2
            have hdn : n - k.1 < d := by omega
            have hk0 : M⁻¹ i k = 0 := ih (n - k.1) hdn k rfl (lt_trans hij' hgt)
            rw [hk0, zero_mul]
        · intro hjmem
          exact False.elim (hjmem (Finset.mem_univ j'))
      rw [hsum] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hpos j'))
  exact hstep (n - j.1) j rfl hij

private lemma inv_diag_of_lower {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : lower M) (hpos : ∀ i, 0 < M i i) (i : Fin n) :
    M⁻¹ i i = (M i i)⁻¹ := by
  have hu : IsUnit M.det := isUnit_of_lower hM hpos
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hM0 : ∀ a b : Fin n, a < b → M a b = 0 := (lower_iff M).mp hM
  have hMinv0 : ∀ a b : Fin n, a < b → M⁻¹ a b = 0 := (lower_iff M⁻¹).mp (lower_inv hM hpos)
  have h1 : (M⁻¹ * M) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsum : ∑ k : Fin n, M⁻¹ i k * M k i = M⁻¹ i i * M i i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hM0 k i hlt, mul_zero]
      · rw [hMinv0 i k hgt, zero_mul]
    · intro himem
      exact False.elim (himem (Finset.mem_univ i))
  rw [hsum] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma lower_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : lower A) (hB : lower B) : lower (A * B) := by
  have hA0 := (lower_iff A).mp hA
  have hB0 := (lower_iff B).mp hB
  rw [lower_iff]
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge i k with hik | hki
  · rw [hA0 i k hik, zero_mul]
  · rw [hB0 k j (lt_of_le_of_lt hki hij), mul_zero]

private lemma mul_diag_of_lower {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : lower A) (hB : lower B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  have hA0 := (lower_iff A).mp hA
  have hB0 := (lower_iff B).mp hB
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hB0 k i hlt, mul_zero]
    · rw [hA0 i k hgt, zero_mul]
  · intro himem
    exact False.elim (himem (Finset.mem_univ i))

private lemma mul_vecMulVec_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    M * vecMulVec v v * Mᵀ = vecMulVec (M *ᵥ v) (M *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma applyUpdate_eq_mul {n : ℕ} (d z c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    applyUpdate d z c M =
      (Matrix.of fun i k : Fin n => if i = k then d i else if k < i then z i * c k else 0) * M := by
  ext i j
  simp only [applyUpdate, Matrix.mul_apply, Matrix.of_apply]
  have hsplit : ∑ k : Fin n, (if i = k then d i else if k < i then z i * c k else 0) * M k j =
      d i * M i j + ∑ k ∈ Finset.Iio i, z i * c k * M k j := by
    have hdisj : Disjoint ({i} : Finset (Fin n)) (Finset.Iio i) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Iio]
      exact lt_irrefl i
    have hsub : ({i} ∪ Finset.Iio i : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < i := Finset.mem_Iio.mp hk
      have hne : i ≠ k := ne_of_gt hlt
      simp only [hne, ite_false, hlt, ite_true]
    · intro k _ hk
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Iio, not_or] at hk
      have hne : i ≠ k := Ne.symm hk.1
      have hnlt : ¬ k < i := hk.2
      simp only [hne, ite_false, hnlt, zero_mul]
  rw [hsplit, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

theorem main_proof : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL_low hJ_low hL_pos hJ_pos hLLt
  dsimp only
  set z : Fin n → ℝ := J⁻¹ *ᵥ v
  set d : Fin n → ℝ := fun i => L i i / J i i
  set S : Matrix (Fin n) (Fin n) ℝ := L⁻¹ * D * (L⁻¹)ᵀ
  let c : Fin n → ℝ := mkC d z
  refine ⟨c, fun i => mkC_eq d z i, ?_⟩
  set A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k : Fin n => if i = k then d i else if k < i then z i * c k else 0
  have hS_upd : (applyUpdate d z c (applyUpdate d z c S)ᵀ)ᵀ = A * S * Aᵀ := by
    rw [applyUpdate_eq_mul d z c S, applyUpdate_eq_mul d z c _]
    change (A * (A * S)ᵀ)ᵀ = A * S * Aᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hS_upd]
  have hS_eq : A * S * Aᵀ = (A * L⁻¹) * D * (A * L⁻¹)ᵀ := by
    simp only [S, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hS_eq]
  suffices hAL : A * L⁻¹ = J⁻¹ by
    rw [hAL]
  have huL : IsUnit L.det := isUnit_of_lower hL_low hL_pos
  have huJ : IsUnit J.det := isUnit_of_lower hJ_low hJ_pos
  have hJinv_low : lower J⁻¹ := lower_inv hJ_low hJ_pos
  set R : Matrix (Fin n) (Fin n) ℝ := J⁻¹ * L
  have hR_low : lower R := lower_mul hJinv_low hL_low
  have hR_diag : ∀ i : Fin n, R i i = d i := by
    intro i
    simp only [R, mul_diag_of_lower hJinv_low hL_low, inv_diag_of_lower hJ_low hJ_pos, d]
    ring
  have hRRt : R * Rᵀ = 1 + vecMulVec z z := by
    have h1 : R * Rᵀ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by
      simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hLLt, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec_mul_transpose]
    have hJJ : J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ = 1 := by
      have hJJ1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J huJ
      have hJJ2 : Jᵀ * (J⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hJJ1, Matrix.transpose_one]
      calc J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ
          = (J⁻¹ * J) * (Jᵀ * (J⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hJJ1, hJJ2]
        _ = 1 := Matrix.mul_one 1
    rw [hJJ]
  have hR_sub : ∀ k i : Fin n, k < i → R i k = z i * c k := by
    intro k
    have hstrong : ∀ m : ℕ, ∀ k' : Fin n, k'.1 = m → ∀ i : Fin n, k' < i → R i k' = z i * c k' := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro k' hk' i hki
        have hRR_entry : (R * Rᵀ) i k' = z i * z k' := by
          rw [hRRt, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hki), zero_add, vecMulVec_apply]
        rw [Matrix.mul_apply] at hRR_entry
        have hR_zero : ∀ a b : Fin n, a < b → R a b = 0 := (lower_iff R).mp hR_low
        have hsum_split : ∑ j : Fin n, R i j * (Rᵀ) j k' =
            (∑ j ∈ Finset.Iio k', R i j * R k' j) + R i k' * R k' k' := by
          have hsub : (Finset.Iio k' ∪ {k'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hdisj : Disjoint (Finset.Iio k') ({k'} : Finset (Fin n)) := by
            rw [Finset.disjoint_singleton_right, Finset.mem_Iio]
            exact lt_irrefl k'
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_union hdisj, Finset.sum_singleton, Matrix.transpose_apply]
            congr 1
          · intro j _ hj
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, not_or] at hj
            have hlt : k' < j := lt_of_le_of_ne (not_lt.mp hj.1) (Ne.symm hj.2)
            rw [Matrix.transpose_apply, hR_zero k' j hlt, mul_zero]
        rw [hsum_split, hR_diag k'] at hRR_entry
        have hsum_ih : ∑ j ∈ Finset.Iio k', R i j * R k' j =
            z i * z k' * ∑ j ∈ Finset.Iio k', c j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k' := Finset.mem_Iio.mp hj
          have hji : j < i := lt_trans hjk hki
          have hj_lt : j.1 < m := hk' ▸ hjk
          rw [ih j.1 hj_lt j rfl i hji, ih j.1 hj_lt j rfl k' hjk]
          ring
        rw [hsum_ih] at hRR_entry
        have hd_pos : 0 < d k' := div_pos (hL_pos k') (hJ_pos k')
        have hmul_eq : R i k' * d k' = z i * (z k' * (1 - ∑ j ∈ Finset.Iio k', c j ^ 2)) := by
          linarith
        have hdiv := congrArg (· / d k') hmul_eq
        simp only [mul_div_cancel_right₀ _ (ne_of_gt hd_pos)] at hdiv
        have hc_eq : c k' = z k' * (1 - ∑ j ∈ Finset.Iio k', c j ^ 2) / d k' := mkC_eq d z k'
        rw [hdiv, hc_eq]
        ring
    exact hstrong k.1 k rfl
  have hAR : A = R := by
    ext i k
    simp only [A, Matrix.of_apply]
    split_ifs with hik hki
    · subst hik
      exact (hR_diag i).symm
    · exact (hR_sub k i hki).symm
    · have hlt : i < k := lt_of_le_of_ne (not_lt.mp hki) hik
      exact ((lower_iff R).mp hR_low i k hlt).symm
  calc A * L⁻¹ = R * L⁻¹ := by rw [hAR]
    _ = J⁻¹ * (L * L⁻¹) := by simp only [R, Matrix.mul_assoc]
    _ = J⁻¹ * 1 := by rw [Matrix.mul_nonsing_inv L huL]
    _ = J⁻¹ := Matrix.mul_one J⁻¹

end OMA.S_mo_63555_Proof

theorem OMA.solution : type_of% @OMA.S_mo_63555.main :=
  OMA.S_mo_63555_Proof.main_proof
