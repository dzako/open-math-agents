import OMAReductions.R_mo_348211_R1
import Mathlib

open Matrix

theorem mo348211_det_fin : ∀ (n : ℕ) (d : ℚ) (M : Matrix (Fin n) (Fin n) ℚ),
    (∀ i j, i ≠ j → M i j ≤ 0) → (∀ i, 0 ≤ ∑ j, M i j) → (∀ i, M i i ≤ d) →
    0 ≤ M.det ∧ M.det ≤ d ^ n := by
  intro n
  induction n with
  | zero =>
    intro d M _ _ _
    rw [Matrix.det_isEmpty]
    simp
  | succ n ih =>
    intro d M h1 h2 h3
    have hoff : ∀ j : Fin n, M 0 j.succ ≤ 0 := fun j => h1 0 j.succ (Fin.succ_ne_zero j).symm
    have hrow0 : ∑ j, M 0 j = M 0 0 + ∑ j : Fin n, M 0 j.succ := Fin.sum_univ_succ _
    have hR0 : ∑ j : Fin n, M 0 j.succ ≤ 0 := Finset.sum_nonpos (fun j _ => hoff j)
    have hR0' : -M 0 0 ≤ ∑ j : Fin n, M 0 j.succ := by linarith [h2 0]
    have hδ : 0 ≤ M 0 0 := by linarith
    have hδd : M 0 0 ≤ d := h3 0
    rcases eq_or_lt_of_le hδ with hδ0 | hδpos
    · -- the first row vanishes
      have hz : ∀ j, M 0 j = 0 := by
        have hsum0 : ∑ j : Fin n, M 0 j.succ = 0 := le_antisymm hR0 (by linarith)
        have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hoff j)).1 hsum0
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hδ0.symm
        · exact hall j (Finset.mem_univ _)
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hz]
      exact ⟨le_refl _, pow_nonneg (by linarith) _⟩
    · set δ := M 0 0 with hδdef
      let c : Fin (n + 1) → ℚ := fun i => if i = 0 then 0 else -(M i 0 / δ)
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => M i j + c i * M 0 j
      have hdet : M'.det = M.det :=
        Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun i j => rfl)
      have hcol : ∀ i : Fin n, M' i.succ 0 = 0 := by
        intro i
        simp only [M', c, Matrix.of_apply, Fin.succ_ne_zero, if_false]
        field_simp
        ring
      have h00 : M' 0 0 = δ := by simp [M', c, hδdef]
      have hexp : M'.det = δ * (M'.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h00,
          Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      set N := M'.submatrix Fin.succ Fin.succ with hN
      have hNij : ∀ i j : Fin n, N i j = M i.succ j.succ - (M i.succ 0 / δ) * M 0 j.succ := by
        intro i j
        simp [hN, M', c, Fin.succ_ne_zero]
        ring
      have hcoef : ∀ i : Fin n, M i.succ 0 / δ ≤ 0 := fun i =>
        div_nonpos_of_nonpos_of_nonneg (h1 _ _ (Fin.succ_ne_zero i)) hδ
      have hN1 : ∀ i j, i ≠ j → N i j ≤ 0 := by
        intro i j hij
        rw [hNij]
        have := h1 i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
        have := mul_nonneg_of_nonpos_of_nonpos (hcoef i) (hoff j)
        linarith
      have hN2 : ∀ i, 0 ≤ ∑ j, N i j := by
        intro i
        simp only [hNij]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hrow := h2 i.succ
        rw [Fin.sum_univ_succ] at hrow
        have hk : (M i.succ 0 / δ) * (∑ j : Fin n, M 0 j.succ) ≤ (M i.succ 0 / δ) * (-δ) :=
          mul_le_mul_of_nonpos_left hR0' (hcoef i)
        have he : (M i.succ 0 / δ) * (-δ) = - M i.succ 0 := by field_simp
        linarith
      have hN3 : ∀ i, N i i ≤ d := by
        intro i
        rw [hNij]
        have := mul_nonneg_of_nonpos_of_nonpos (hcoef i) (hoff i)
        linarith [h3 i.succ]
      obtain ⟨hA, hB⟩ := ih d N hN1 hN2 hN3
      rw [← hdet, hexp]
      refine ⟨mul_nonneg hδ hA, ?_⟩
      rw [pow_succ, mul_comm (d ^ n) d]
      exact mul_le_mul hδd hB hA (by linarith)

theorem mo348211_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℚ) (M : Matrix ι ι ℚ)
    (h1 : ∀ i j, i ≠ j → M i j ≤ 0) (h2 : ∀ i, 0 ≤ ∑ j, M i j) (h3 : ∀ i, M i i ≤ d) :
    0 ≤ M.det ∧ M.det ≤ d ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  have := mo348211_det_fin (Fintype.card ι) d (M.submatrix e.symm e.symm)
    (fun i j hij => h1 _ _ (fun h => hij (e.symm.injective h)))
    (fun i => by
      simp only [Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm (fun j => M (e.symm i) j)]
      exact h2 _)
    (fun i => h3 _)
  rwa [Matrix.det_submatrix_equiv_self] at this

theorem mo348211_sum_ind (T : Finset ℤ) (f : T → ℤ) (a : ℤ) :
    ∑ j : T, (if a = (j : ℤ) then f j else 0) = if h : a ∈ T then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hab
      exact hb (Subtype.ext hab.symm)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hab
    exact h (hab ▸ j.2)

theorem mo348211_lower (p q : ℤ) (A : Finset ℤ) (hA : OMA.S_mo_348211.Mediated p A)
    (hqA : q ∈ A) (hq0 : 0 < q) (hqp : q < p) (hcop : IsCoprime q p) :
    p ≤ 2 ^ (A.card - 2) := by
  classical
  obtain ⟨h0A, hpA, hbd, hmed⟩ := hA
  set T := (A.erase 0).erase p with hT
  have hp0 : p ≠ 0 := by omega
  have hmemT : ∀ x, x ∈ T ↔ x ∈ A ∧ x ≠ 0 ∧ x ≠ p := by
    intro x
    simp only [hT, Finset.mem_erase]
    tauto
  have hcardT : T.card = A.card - 2 := by
    have h1 : (A.erase 0).card = A.card - 1 := Finset.card_erase_of_mem h0A
    have h2 : p ∈ A.erase 0 := Finset.mem_erase.2 ⟨hp0, hpA⟩
    rw [hT, Finset.card_erase_of_mem h2, h1]
    omega
  have hw : ∀ i : T, ∃ yz : ℤ × ℤ, yz.1 ∈ A ∧ yz.2 ∈ A ∧ yz.1 ≠ yz.2 ∧ yz.1 + yz.2 = 2 * (i : ℤ) := by
    intro i
    obtain ⟨hiA, hi0, hip⟩ := (hmemT i).1 i.2
    obtain ⟨y, hy, z, hz, hyz, hsum⟩ := hmed i hiA hi0 hip
    exact ⟨(y, z), hy, hz, hyz, hsum⟩
  choose w hwA hwA' hwne hwsum using hw
  set y : T → ℤ := fun i => (w i).1 with hy
  set z : T → ℤ := fun i => (w i).2 with hz
  let ext : (T → ℤ) → ℤ → ℤ := fun v x => if h : x ∈ T then v ⟨x, h⟩ else 0
  let B : Matrix T T ℤ := fun i j => (if y i = (j : ℤ) then 1 else 0) + (if z i = (j : ℤ) then 1 else 0)
  let C : Matrix T T ℤ := fun i j => (if i = j then 2 else 0) - B i j
  have hB : ∀ i (v : T → ℤ), ∑ j, B i j * v j = ext v (y i) + ext v (z i) := by
    intro i v
    simp only [B, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [mo348211_sum_ind, mo348211_sum_ind]
  have hC : ∀ i (v : T → ℤ), (C *ᵥ v) i = 2 * v i - (ext v (y i) + ext v (z i)) := by
    intro i v
    rw [← hB]
    simp only [Matrix.mulVec, dotProduct, C, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- the integer vector of interior elements
  let xv : T → ℤ := fun j => (j : ℤ)
  let u : T → ℤ := fun i => (if y i = p then 1 else 0) + (if z i = p then 1 else 0)
  have hextx : ∀ x ∈ A, ext xv x + (if x = p then p else 0) = x := by
    intro x hx
    by_cases hxp : x = p
    · have : x ∉ T := fun h => ((hmemT x).1 h).2.2 hxp
      subst hxp
      simp [ext, this]
    · by_cases hx0 : x = 0
      · have : x ∉ T := fun h => ((hmemT x).1 h).2.1 hx0
        subst hx0
        simp [ext, this, Ne.symm hp0]
      · have : x ∈ T := (hmemT x).2 ⟨hx, hx0, hxp⟩
        simp [ext, this, hxp, xv]
  have hCx : C *ᵥ xv = p • u := by
    funext i
    rw [hC]
    have h1 := hextx (y i) (hwA i)
    have h2 := hextx (z i) (hwA' i)
    have h3 := hwsum i
    simp only [Pi.smul_apply, smul_eq_mul, u, xv]
    simp only [hy, hz] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  -- nonsingularity
  have hext_le : ∀ (v : T → ℤ) (M : ℤ), 0 < M → (∀ i, v i ≤ M) → ∀ x, ext v x ≤ M := by
    intro v M hM hv x
    simp only [ext]
    split_ifs
    · exact hv _
    · exact hM.le
  have key : ∀ v : T → ℤ, C *ᵥ v = 0 → ∀ i, v i ≤ 0 := by
    intro v hCv
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ v ⟨i0, Finset.mem_univ _⟩
    have hMpos : 0 < v imax := lt_of_lt_of_le hi0 (himax i0 (Finset.mem_univ _))
    have hle : ∀ i, v i ≤ v imax := fun i => himax i (Finset.mem_univ _)
    let S := Finset.univ.filter (fun i => v i = v imax)
    have hSne : S.Nonempty := ⟨imax, by simp [S]⟩
    obtain ⟨i1, hi1S, hi1max⟩ := Finset.exists_max_image S (fun i : T => (i : ℤ)) hSne
    have hvi1 : v i1 = v imax := (Finset.mem_filter.1 hi1S).2
    have heq := congrFun hCv i1
    rw [hC] at heq
    simp only [Pi.zero_apply] at heq
    have hey := hext_le v _ hMpos hle (y i1)
    have hez := hext_le v _ hMpos hle (z i1)
    have hy_eq : ext v (y i1) = v imax := by linarith
    have hz_eq : ext v (z i1) = v imax := by linarith
    have hyT : y i1 ∈ T := by
      by_contra h
      simp only [ext, h, dif_neg, not_false_eq_true] at hy_eq
      linarith
    have hzT : z i1 ∈ T := by
      by_contra h
      simp only [ext, h, dif_neg, not_false_eq_true] at hz_eq
      linarith
    have hyS : (⟨y i1, hyT⟩ : T) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [ext, hyT] using hy_eq
    have hzS : (⟨z i1, hzT⟩ : T) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [ext, hzT] using hz_eq
    have hyle : y i1 ≤ (i1 : ℤ) := hi1max _ hyS
    have hzle : z i1 ≤ (i1 : ℤ) := hi1max _ hzS
    have h3 := hwsum i1
    have h4 := hwne i1
    simp only [hy, hz] at hyle hzle
    omega
  have hdet : C.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have h1 := key v hCv
    have h2 := key (-v) (by rw [Matrix.mulVec_neg, hCv, neg_zero])
    apply hv0
    funext i
    have a1 := h1 i
    have a2 := h2 i
    simp only [Pi.neg_apply] at a2
    simp only [Pi.zero_apply]
    omega
  -- determinant bound
  have hrow : ∀ i, 0 ≤ ∑ j, C i j := by
    intro i
    have : ∑ j, C i j = (C *ᵥ (fun _ => (1 : ℤ))) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [this, hC]
    have := hext_le (fun _ => (1 : ℤ)) 1 one_pos (fun _ => le_refl _) (y i)
    have := hext_le (fun _ => (1 : ℤ)) 1 one_pos (fun _ => le_refl _) (z i)
    linarith
  have hBnn : ∀ i j, 0 ≤ B i j := by
    intro i j
    simp only [B]
    split_ifs <;> norm_num
  have hCoff : ∀ i j, i ≠ j → C i j ≤ 0 := by
    intro i j hij
    have := hBnn i j
    simp only [C, if_neg hij]
    linarith
  have hCdiag : ∀ i, C i i ≤ 2 := by
    intro i
    have := hBnn i i
    simp only [C, if_true]
    linarith
  have hbound := mo348211_det_bound (2 : ℚ) (C.map (fun x : ℤ => (x : ℚ)))
    (fun i j hij => by
      rw [Matrix.map_apply]
      exact_mod_cast hCoff i j hij)
    (fun i => by
      simp only [Matrix.map_apply]
      exact_mod_cast hrow i)
    (fun i => by
      rw [Matrix.map_apply]
      exact_mod_cast hCdiag i)
  rw [← Int.cast_det] at hbound
  obtain ⟨hb1, hb2⟩ := hbound
  have hdetnn : 0 ≤ C.det := by exact_mod_cast hb1
  have hdetle : C.det ≤ 2 ^ Fintype.card T := by exact_mod_cast hb2
  have hdetpos : 0 < C.det := lt_of_le_of_ne hdetnn (Ne.symm hdet)
  -- Cramer
  have hcr : C.det • xv = p • (C.adjugate *ᵥ u) := by
    calc C.det • xv = (C.det • (1 : Matrix T T ℤ)) *ᵥ xv := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (C.adjugate * C) *ᵥ xv := by rw [Matrix.adjugate_mul]
      _ = C.adjugate *ᵥ (C *ᵥ xv) := by rw [Matrix.mulVec_mulVec]
      _ = C.adjugate *ᵥ (p • u) := by rw [hCx]
      _ = p • (C.adjugate *ᵥ u) := by rw [Matrix.mulVec_smul]
  have hqT : q ∈ T := (hmemT q).2 ⟨hqA, by omega, by omega⟩
  have hq := congrFun hcr ⟨q, hqT⟩
  simp only [Pi.smul_apply, smul_eq_mul, xv] at hq
  have hdvd : p ∣ C.det * q := ⟨_, hq⟩
  have hpd : p ∣ C.det := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hple : p ≤ C.det := Int.le_of_dvd hdetpos hpd
  rw [Fintype.card_coe, hcardT] at hdetle
  exact le_trans hple hdetle

theorem OMA.solution : OMA.R_mo_348211_R1.H2 := by
  intro p q hq hqp hcop m hm
  obtain ⟨A, hA, hqA, rfl⟩ := hm
  have hcop' : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hlow := mo348211_lower (p : ℤ) (q : ℤ) A hA hqA (by exact_mod_cast hq)
    (by exact_mod_cast hqp) hcop'
  have h2 : 2 ≤ A.card := by
    obtain ⟨h0A, hpA, -, -⟩ := hA
    have hp0 : (p : ℤ) ≠ 0 := by
      have : (0 : ℤ) < p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le q) hqp)
      omega
    have : ({0, (p : ℤ)} : Finset ℤ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0A
      · exact hpA
    have := Finset.card_le_card this
    rw [Finset.card_pair (Ne.symm hp0)] at this
    exact this
  have hle : p ≤ 2 ^ (A.card - 2) := by exact_mod_cast hlow
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hle
  omega
