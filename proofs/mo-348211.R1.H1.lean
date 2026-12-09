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

theorem mo348211_card_lower (p q : ℕ) (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime q p)
    (A : Finset ℤ) (hA : OMA.S_mo_348211.Mediated p A) (hqA : (q : ℤ) ∈ A) :
    Nat.clog 2 p + 2 ≤ A.card := by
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

def mo348211_inE (p q : ℤ) (C : Finset ℤ) (x : ℤ) : Prop :=
  x ∈ C ∨ x = 0 ∨ x = p ∨ x = q

def mo348211_slot (p q : ℤ) (k : ℕ) (C : Finset ℤ) (s t a g : ℤ) : Prop :=
  0 ≤ s ∧ 2 ^ k * t = a * p + g * q ∧ 0 ≤ a ∧ 0 ≤ g ∧ a + g ≤ 2 ^ k ∧ mo348211_inE p q C t

def mo348211_inv (p q : ℤ) (l k : ℕ) (C : Finset ℤ)
    (s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ) : Prop :=
  mo348211_slot p q k C s1 t1 a1 g1 ∧ mo348211_slot p q k C s2 t2 a2 g2 ∧
  mo348211_slot p q k C s3 t3 a3 g3 ∧
  s1 + s2 + s3 = 2 ^ (l - k) ∧
  s1 * a1 + s2 * a2 + s3 * a3 = q ∧
  s1 * g1 + s2 * g2 + s3 * g3 = 2 ^ l - p ∧
  ((Odd s1 ∧ (k = 0 ∨ t1 ∈ C)) ∨ (Odd s2 ∧ (k = 0 ∨ t2 ∈ C)) ∨ (Odd s3 ∧ (k = 0 ∨ t3 ∈ C))) ∧
  C.card ≤ k ∧
  ∀ c ∈ C, 0 ≤ c ∧ c ≤ p ∧
    ∃ y z, mo348211_inE p q C y ∧ mo348211_inE p q C z ∧ y ≠ z ∧ y + z = 2 * c

theorem mo348211_inE_mono {p q : ℤ} {C C' : Finset ℤ} (h : C ⊆ C') {x : ℤ}
    (hx : mo348211_inE p q C x) : mo348211_inE p q C' x := by
  rcases hx with hx | hx
  · exact Or.inl (h hx)
  · exact Or.inr hx

theorem mo348211_inv_swap12 {p q : ℤ} {l k : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ}
    (h : mo348211_inv p q l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3) :
    mo348211_inv p q l k C s2 t2 a2 g2 s1 t1 a1 g1 s3 t3 a3 g3 := by
  obtain ⟨h1, h2, h3, hs, ha, hg, hodd, hc, hC⟩ := h
  exact ⟨h2, h1, h3, by linarith, by linarith, by linarith, by tauto, hc, hC⟩

theorem mo348211_inv_swap23 {p q : ℤ} {l k : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ}
    (h : mo348211_inv p q l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3) :
    mo348211_inv p q l k C s1 t1 a1 g1 s3 t3 a3 g3 s2 t2 a2 g2 := by
  obtain ⟨h1, h2, h3, hs, ha, hg, hodd, hc, hC⟩ := h
  exact ⟨h1, h3, h2, by linarith, by linarith, by linarith, by tauto, hc, hC⟩

theorem mo348211_step {p q : ℤ} {l k : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ}
    (hq0 : 0 < q) (hqp : q < p) (hcop : IsCoprime q p) (hkl : k < l) (hpow : (2 : ℤ) ^ k < p)
    (h : mo348211_inv p q l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3)
    (ho1 : Odd s1) (ho2 : Odd s2) (he3 : Even s3) (hle : s1 ≤ s2) :
    ∃ (C' : Finset ℤ) (s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' : ℤ),
      mo348211_inv p q l (k + 1) C' s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' := by
  obtain ⟨⟨hs1, ht1, ha1, hg1, hag1, hE1⟩, ⟨hs2, ht2, ha2, hg2, hag2, hE2⟩,
    ⟨hs3, ht3, ha3, hg3, hag3, hE3⟩, hsum, hsa, hsg, -, hcard, hCprop⟩ := h
  obtain ⟨α, hα⟩ := ho1
  obtain ⟨β, hβ⟩ := ho2
  obtain ⟨γ, hγ⟩ := he3
  subst hα hβ hγ
  have hpow1 : (2 : ℤ) ^ (l - k) = 2 * 2 ^ (l - (k + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpowl : (2 : ℤ) ^ l = 2 ^ k * 2 ^ (l - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hl1 : (2 : ℤ) ^ l = 2 * 2 ^ (l - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  have hwt : (2 * α + 1) * t1 + (2 * β + 1) * t2 + (γ + γ) * t3 = 2 ^ (l - k) * q := by
    have : 2 ^ k * ((2 * α + 1) * t1 + (2 * β + 1) * t2 + (γ + γ) * t3) = 2 ^ k * (2 ^ (l - k) * q) := by
      calc 2 ^ k * ((2 * α + 1) * t1 + (2 * β + 1) * t2 + (γ + γ) * t3)
          = (2 * α + 1) * (2 ^ k * t1) + (2 * β + 1) * (2 ^ k * t2) + (γ + γ) * (2 ^ k * t3) := by ring
        _ = (2 * α + 1) * (a1 * p + g1 * q) + (2 * β + 1) * (a2 * p + g2 * q)
              + (γ + γ) * (a3 * p + g3 * q) := by rw [ht1, ht2, ht3]
        _ = p * ((2 * α + 1) * a1 + (2 * β + 1) * a2 + (γ + γ) * a3)
              + q * ((2 * α + 1) * g1 + (2 * β + 1) * g2 + (γ + γ) * g3) := by ring
        _ = p * q + q * (2 ^ l - p) := by rw [hsa, hsg]
        _ = 2 ^ k * (2 ^ (l - k) * q) := by rw [hpowl]; ring
    exact mul_left_cancel₀ h2k.ne' this
  obtain ⟨n, hn⟩ : ∃ n, t1 + t2 = 2 * n :=
    ⟨2 ^ (l - (k + 1)) * q - α * t1 - β * t2 - γ * t3, by
      rw [hpow1] at hwt
      linear_combination hwt⟩
  have hne : t1 ≠ t2 := by
    intro heq
    have h12 : a1 * p + g1 * q = a2 * p + g2 * q := by rw [← ht1, ← ht2, heq]
    have hdvd : p ∣ (g2 - g1) * q := ⟨a1 - a2, by linear_combination -h12⟩
    have hdvd' : p ∣ g2 - g1 := hcop.symm.dvd_of_dvd_mul_right hdvd
    have habs : |g2 - g1| < p := by
      rw [abs_lt]
      constructor <;> linarith
    have hg : g2 - g1 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd' habs
    have ha : a1 = a2 := by
      have h0 : (a1 - a2) * p = 0 := by
        have : g2 = g1 := by linarith
        rw [this] at h12
        linear_combination h12
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · linarith
    have hg' : g2 = g1 := by linarith
    subst ha hg'
    obtain ⟨u, v, huv⟩ := hcop
    have hqe : q = 2 * ((α + β + 1) * a1 + γ * a3) := by rw [← hsa]; ring
    have hpe : p = 2 * (2 ^ (l - 1) - ((α + β + 1) * g2 + γ * g3)) := by
      linear_combination hsg + hl1
    have : 2 * (u * ((α + β + 1) * a1 + γ * a3) + v * (2 ^ (l - 1) - ((α + β + 1) * g2 + γ * g3))) = 1 := by
      linear_combination huv - u * hqe - v * hpe
    omega
  have hsub : C ⊆ insert n C := Finset.subset_insert n C
  have hn2 : 2 ^ (k + 1) * n = (a1 + a2) * p + (g1 + g2) * q := by
    rw [pow_succ]
    linear_combination 2 ^ k * hn.symm + ht1 + ht2
  have hpk : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  refine ⟨insert n C, 2 * α + 1, n, a1 + a2, g1 + g2, β - α, t2, 2 * a2, 2 * g2, γ, t3, 2 * a3,
    2 * g3, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact hs1
  · exact hn2
  · linarith
  · linarith
  · rw [hpk]; linarith
  · exact Or.inl (Finset.mem_insert_self n C)
  · linarith
  · rw [pow_succ]; linear_combination 2 * ht2
  · linarith
  · linarith
  · rw [hpk]; linarith
  · exact mo348211_inE_mono hsub hE2
  · linarith
  · rw [pow_succ]; linear_combination 2 * ht3
  · linarith
  · linarith
  · rw [hpk]; linarith
  · exact mo348211_inE_mono hsub hE3
  · rw [hpow1] at hsum; linarith
  · linear_combination hsa
  · linear_combination hsg
  · exact Or.inl ⟨⟨α, rfl⟩, Or.inr (Finset.mem_insert_self n C)⟩
  · have := Finset.card_insert_le n C
    omega
  · intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have h2k1 : (0 : ℤ) < 2 ^ (k + 1) := by positivity
      refine ⟨?_, ?_, t1, t2, mo348211_inE_mono hsub hE1, mo348211_inE_mono hsub hE2, hne, hn⟩
      · have : 0 ≤ 2 ^ (k + 1) * c := by
          rw [hn2]
          have := mul_nonneg (add_nonneg ha1 ha2) (by linarith : (0 : ℤ) ≤ p)
          have := mul_nonneg (add_nonneg hg1 hg2) hq0.le
          linarith
        exact nonneg_of_mul_nonneg_right (by linarith) h2k1 |> fun h => by nlinarith
      · have hb : (a1 + a2) * p + (g1 + g2) * q ≤ 2 ^ (k + 1) * p := by
          have := mul_le_mul_of_nonneg_left hqp.le (add_nonneg hg1 hg2)
          have := mul_le_mul_of_nonneg_right (by rw [hpk]; linarith : a1 + a2 + (g1 + g2) ≤ 2 ^ (k + 1))
            (by linarith : (0 : ℤ) ≤ p)
          nlinarith
        rw [← hn2] at hb
        exact le_of_mul_le_mul_left hb h2k1
    · obtain ⟨hc0, hcp, y, z, hy, hz, hyz, hyzs⟩ := hCprop c hc
      exact ⟨hc0, hcp, y, z, mo348211_inE_mono hsub hy, mo348211_inE_mono hsub hz, hyz, hyzs⟩

theorem mo348211_step_ord {p q : ℤ} {l k : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ}
    (hq0 : 0 < q) (hqp : q < p) (hcop : IsCoprime q p) (hkl : k < l) (hpow : (2 : ℤ) ^ k < p)
    (h : mo348211_inv p q l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3)
    (ho1 : Odd s1) (ho2 : Odd s2) (he3 : Even s3) :
    ∃ (C' : Finset ℤ) (s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' : ℤ),
      mo348211_inv p q l (k + 1) C' s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' := by
  rcases le_total s1 s2 with hle | hle
  · exact mo348211_step hq0 hqp hcop hkl hpow h ho1 ho2 he3 hle
  · exact mo348211_step hq0 hqp hcop hkl hpow (mo348211_inv_swap12 h) ho2 ho1 he3 hle

theorem mo348211_step_any {p q : ℤ} {l k : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ}
    (hq0 : 0 < q) (hqp : q < p) (hcop : IsCoprime q p) (hkl : k < l) (hpow : (2 : ℤ) ^ k < p)
    (h : mo348211_inv p q l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3) :
    ∃ (C' : Finset ℤ) (s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' : ℤ),
      mo348211_inv p q l (k + 1) C' s1' t1' a1' g1' s2' t2' a2' g2' s3' t3' a3' g3' := by
  have hsum := h.2.2.2.1
  have hodd := h.2.2.2.2.2.2.1
  have heven : Even (s1 + s2 + s3) := by
    rw [hsum]
    exact (Int.even_pow).2 ⟨even_two, by omega⟩
  obtain ⟨e, he⟩ := heven
  rcases Int.even_or_odd s1 with ⟨x1, e1⟩ | ⟨x1, o1⟩ <;>
    rcases Int.even_or_odd s2 with ⟨x2, e2⟩ | ⟨x2, o2⟩ <;>
    rcases Int.even_or_odd s3 with ⟨x3, e3⟩ | ⟨x3, o3⟩
  · exfalso
    rcases hodd with ⟨⟨w, hw⟩, -⟩ | ⟨⟨w, hw⟩, -⟩ | ⟨⟨w, hw⟩, -⟩ <;> omega
  · exfalso; omega
  · exfalso; omega
  · -- s2, s3 odd, s1 even
    exact mo348211_step_ord hq0 hqp hcop hkl hpow
      (mo348211_inv_swap23 (mo348211_inv_swap12 h)) ⟨x2, o2⟩ ⟨x3, o3⟩ ⟨x1, e1⟩
  · exfalso; omega
  · exact mo348211_step_ord hq0 hqp hcop hkl hpow (mo348211_inv_swap23 h) ⟨x1, o1⟩ ⟨x3, o3⟩ ⟨x2, e2⟩
  · exact mo348211_step_ord hq0 hqp hcop hkl hpow h ⟨x1, o1⟩ ⟨x2, o2⟩ ⟨x3, e3⟩
  · exfalso; omega

theorem mo348211_base (p q : ℤ) (l : ℕ) (hq0 : 0 < q) (hqp : q < p) (hpl : p ≤ 2 ^ l)
    (hcop : IsCoprime q p) :
    mo348211_inv p q l 0 ∅ q p 1 0 (p - q) 0 0 0 (2 ^ l - p) q 0 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · linarith
  · ring
  · norm_num
  · norm_num
  · norm_num
  · unfold mo348211_inE; tauto
  · linarith
  · ring
  · norm_num
  · norm_num
  · norm_num
  · unfold mo348211_inE; tauto
  · linarith
  · ring
  · norm_num
  · norm_num
  · norm_num
  · unfold mo348211_inE; tauto
  · rw [Nat.sub_zero]; ring
  · ring
  · ring
  · rcases Int.even_or_odd q with hqe | hqo
    · right; left
      refine ⟨?_, Or.inl rfl⟩
      rcases Int.even_or_odd (p - q) with hpe | hpo
      · exfalso
        obtain ⟨a, ha⟩ := hqe
        obtain ⟨b, hb⟩ := hpe
        obtain ⟨u, v, huv⟩ := hcop
        have : 2 * (u * a + v * (a + b)) = 1 := by
          rw [← huv]
          have : p = (a + b) + (a + b) := by linarith
          rw [ha, this]
          ring
        omega
      · exact hpo
    · left
      exact ⟨hqo, Or.inl rfl⟩
  · simp
  · simp

theorem mo348211_final1 {p q : ℤ} {l : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ} (hl : l ≠ 0)
    (h : mo348211_inv p q l l C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3)
    (ho : Odd s1 ∧ (l = 0 ∨ t1 ∈ C)) : q ∈ C := by
  obtain ⟨⟨hs1, ht1, -⟩, ⟨hs2, -⟩, ⟨hs3, -⟩, hsum, hsa, hsg, -⟩ := h
  obtain ⟨⟨w, hw⟩, hmem⟩ := ho
  have hmem : t1 ∈ C := hmem.resolve_left hl
  rw [Nat.sub_self, pow_zero] at hsum
  have e1 : s1 = 1 := by omega
  have e2 : s2 = 0 := by omega
  have e3 : s3 = 0 := by omega
  subst e1 e2 e3
  have ha : a1 = q := by linarith
  have hg : g1 = 2 ^ l - p := by linarith
  have h2l : (0 : ℤ) < 2 ^ l := by positivity
  have : 2 ^ l * t1 = 2 ^ l * q := by rw [ht1, ha, hg]; ring
  have := mul_left_cancel₀ h2l.ne' this
  rw [← this]
  exact hmem

theorem mo348211_final {p q : ℤ} {l : ℕ} {C : Finset ℤ}
    {s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ} (hl : l ≠ 0)
    (h : mo348211_inv p q l l C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3) : q ∈ C := by
  rcases h.2.2.2.2.2.2.1 with ho | ho | ho
  · exact mo348211_final1 hl h ho
  · exact mo348211_final1 hl (mo348211_inv_swap12 h) ho
  · exact mo348211_final1 hl (mo348211_inv_swap12 (mo348211_inv_swap23 h)) ho

theorem OMA.solution : OMA.R_mo_348211_R1.H1 := by
  intro p q hq hqp hcop
  have hcop' : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  set l := Nat.clog 2 p with hl
  have hpl : p ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) p
  have hpl' : (p : ℤ) ≤ 2 ^ l := by exact_mod_cast hpl
  have hl0 : l ≠ 0 := by
    have := Nat.clog_pos (b := 2) (n := p) (by norm_num) (by omega)
    omega
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hqp' : (q : ℤ) < p := by exact_mod_cast hqp
  have hall : ∀ k ≤ l, ∃ (C : Finset ℤ) (s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 : ℤ),
      mo348211_inv (p : ℤ) (q : ℤ) l k C s1 t1 a1 g1 s2 t2 a2 g2 s3 t3 a3 g3 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mo348211_base (p : ℤ) (q : ℤ) l hq0 hqp' hpl' hcop'⟩
    | succ k ih =>
      intro hk
      obtain ⟨C, s1, t1, a1, g1, s2, t2, a2, g2, s3, t3, a3, g3, h⟩ := ih (by omega)
      have hpow : 2 ^ k < p := Nat.pow_lt_of_lt_clog (by omega)
      have hpow' : (2 : ℤ) ^ k < p := by exact_mod_cast hpow
      exact mo348211_step_any hq0 hqp' hcop' (by omega) hpow' h
  obtain ⟨C, s1, t1, a1, g1, s2, t2, a2, g2, s3, t3, a3, g3, h⟩ := hall l le_rfl
  have hqC : (q : ℤ) ∈ C := mo348211_final hl0 h
  have hCprop := h.2.2.2.2.2.2.2.2
  have hcard := h.2.2.2.2.2.2.2.1
  have hp0 : (0 : ℤ) ≤ p := by omega
  have hmed : OMA.S_mo_348211.Mediated (p : ℤ) (insert 0 (insert (p : ℤ) C)) := by
    refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨le_refl _, hp0⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨hp0, le_refl _⟩
      obtain ⟨h0, h1, -⟩ := hCprop x hx
      exact ⟨h0, h1⟩
    · intro x hx hx0 hxp
      have hxC : x ∈ C := by
        rcases Finset.mem_insert.1 hx with h | hx
        · exact absurd h hx0
        rcases Finset.mem_insert.1 hx with h | hx
        · exact absurd h hxp
        exact hx
      obtain ⟨-, -, y, z, hy, hz, hyz, hyzs⟩ := hCprop x hxC
      have hin : ∀ w, mo348211_inE (p : ℤ) (q : ℤ) C w → w ∈ insert 0 (insert (p : ℤ) C) := by
        intro w hw
        rcases hw with hw | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqC)
      exact ⟨y, hin y hy, z, hin z hz, hyz, hyzs⟩
  have hqS : (q : ℤ) ∈ insert 0 (insert (p : ℤ) C) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqC)
  refine ⟨insert 0 (insert (p : ℤ) C), hmed, hqS, ?_⟩
  apply le_antisymm
  · have h1 := Finset.card_insert_le (0 : ℤ) (insert (p : ℤ) C)
    have h2 := Finset.card_insert_le (p : ℤ) C
    omega
  · exact mo348211_card_lower p q hq hqp hcop _ hmed hqS
