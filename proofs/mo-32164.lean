import OMAStatements.S_mo_32164

-- Credit: @faddat

open Matrix in
theorem OMA.refl_orth {ι : Type} [Fintype ι] [DecidableEq ι] (s v : ι → ℝ)
    (hq : (∑ k, v k * (s k * v k)) ≠ 0) :
    (1 - (2 / ∑ k, v k * (s k * v k)) • vecMulVec v (fun k => s k * v k))ᵀ * diagonal s *
      (1 - (2 / ∑ k, v k * (s k * v k)) • vecMulVec v (fun k => s k * v k)) = diagonal s := by
  set q : ℝ := ∑ k, v k * (s k * v k) with hqdef
  set w : ι → ℝ := fun k => s k * v k with hw
  set c : ℝ := 2 / q with hc
  have hJP : diagonal s * vecMulVec v w = vecMulVec w w := by
    rw [mul_vecMulVec]
    congr 1
    funext x
    rw [mulVec_diagonal]
  have hPJ : vecMulVec w v * diagonal s = vecMulVec w w := by
    rw [vecMulVec_mul]
    congr 1
    funext x
    rw [vecMul_diagonal, hw]
    ring
  have hPW : vecMulVec w v * vecMulVec w w = q • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rfl
  have hT : (1 - c • vecMulVec v w)ᵀ = 1 - c • vecMulVec w v := by
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [hT]
  have e1 : (1 - c • vecMulVec w v) * diagonal s * (1 - c • vecMulVec v w)
      = diagonal s - c • (diagonal s * vecMulVec v w) - c • (vecMulVec w v * diagonal s)
        + (c * c) • (vecMulVec w v * (diagonal s * vecMulVec v w)) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, Matrix.mul_assoc]
    abel
  rw [e1, hJP, hPJ, hPW, smul_smul]
  have hcq : c * c * q = c + c := by
    rw [hc]; field_simp; ring
  rw [hcq, add_smul]
  abel

open Matrix in
theorem OMA.key {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (A : Matrix ι ι ℝ)
    (hA : Aᵀ * diagonal s * A = diagonal s)
    (hcomm : ∀ B : Matrix ι ι ℝ, Bᵀ * diagonal s * B = diagonal s → A * B = B * A) :
    A = 1 ∨ A = -1 := by
  have hs0 : ∀ k, s k ≠ 0 := by
    intro k; rcases hs k with h | h <;> rw [h] <;> norm_num
  -- A is diagonal
  have hdiag : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    have hD : (diagonal (fun k => if k = i then (-1 : ℝ) else 1))ᵀ * diagonal s *
        diagonal (fun k => if k = i then (-1 : ℝ) else 1) = diagonal s := by
      rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext k
      split_ifs <;> ring
    have h := congrFun (congrFun (hcomm _ hD) i) j
    rw [mul_diagonal, diagonal_mul] at h
    have hji : ¬ (j = i) := fun h => hij h.symm
    simp only [hji, if_true, if_false] at h
    linarith
  have hAd : A = diagonal (fun k => A k k) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab]; exact hdiag a b hab
  -- diagonal entries are ±1
  have hsq : ∀ i, A i i = 1 ∨ A i i = -1 := by
    intro i
    have h := congrFun (congrFun hA i) i
    rw [hAd, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_apply_eq, diagonal_apply_eq] at h
    have h2 : (A i i - 1) * (A i i + 1) = 0 := by
      have : s i * ((A i i - 1) * (A i i + 1)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (hs0 i)
      · exact h0
    rcases mul_eq_zero.mp h2 with h0 | h0
    · left; linarith
    · right; linarith
  -- all diagonal entries agree
  have heq : ∀ i j, A i i = A j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    set v : ι → ℝ := fun k => if k = i then 1 else if k = j then 2 else 0 with hv
    have hji : ¬ (j = i) := fun h => hij h.symm
    have hq : (∑ k, v k * (s k * v k)) = s i + 4 * s j := by
      have : ∀ k, v k * (s k * v k)
          = (if k = i then s i else 0) + (if k = j then 4 * s j else 0) := by
        intro k
        rw [hv]
        by_cases h1 : k = i
        · subst h1; simp [hij]
        · by_cases h2 : k = j
          · subst h2; simp [h1]; ring
          · simp [h1, h2]
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib]
      simp
    have hq0 : (∑ k, v k * (s k * v k)) ≠ 0 := by
      rw [hq]
      rcases hs i with h | h <;> rcases hs j with h' | h' <;> rw [h, h'] <;> norm_num
    have hB := OMA.refl_orth s v hq0
    have h := congrFun (congrFun (hcomm _ hB) i) j
    rw [hAd, diagonal_mul, mul_diagonal] at h
    have hBij : (1 - (2 / ∑ k, v k * (s k * v k)) • vecMulVec v (fun k => s k * v k)) i j ≠ 0 := by
      rw [hq]
      have hq0' : s i + 4 * s j ≠ 0 := by rw [← hq]; exact hq0
      have := hs0 j
      simp [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, vecMulVec_apply, hv,
        hji, hq0', this]
    exact mul_right_cancel₀ hBij (by linarith)
  by_cases hne : Nonempty ι
  · obtain ⟨i0⟩ := hne
    rcases hsq i0 with h | h
    · left
      rw [hAd]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [heq a i0, h]
      · simp [hab]
    · right
      rw [hAd]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [heq a i0, h]
      · simp [hab]
  · left
    ext a b
    exact absurd ⟨a⟩ hne

theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  have hsgn : ∀ k : Fin m ⊕ Fin n,
      (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) : Fin m ⊕ Fin n → ℝ) k = 1 ∨
      (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) : Fin m ⊕ Fin n → ℝ) k = -1 := by
    intro k
    cases k <;> simp
  constructor
  · ext A
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      OMA.S_mo_32164.IsOrth, OMA.S_mo_32164.J]
    constructor
    · rintro ⟨hA, hc⟩
      exact OMA.key _ hsgn A hA hc
    · rintro (h | h)
      · subst h
        refine ⟨by simp, fun B _ => by simp⟩
      · subst h
        refine ⟨by simp, fun B _ => by simp⟩
  · intro h
    have hne : Nonempty (Fin m ⊕ Fin n) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
      · exact ⟨Sum.inl ⟨0, hm⟩⟩
    obtain ⟨i⟩ := hne
    have h1 := congrFun (congrFun h i) i
    simp at h1
    norm_num at h1
