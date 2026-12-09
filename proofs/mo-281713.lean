import OMAStatements.S_mo_281713

/-!
# Two-sided multiplicative bounds for truncated matrix Neumann series

Proves `OMA.S_mo_281713.main` by diagonalizing `A` and `B` via `Matrix.IsHermitian.spectral_theorem`:
1. Eigenvalues of a positive semidefinite Hermitian matrix `M` satisfy `0 ≤ λ_i ≤ ‖M‖`.
2. Expressing `M ^ k`, `partialSum M t`, and `totalSum M` in the eigenbasis yields the Loewner-order
   bounds `(1 - ‖M‖ ^ (t + 1)) • totalSum M ≤ partialSum M t ≤ totalSum M` as well as
   `1 ≤ totalSum B` and `totalSum A ≤ (1 - ‖A‖)⁻¹ • 1`.
3. A general infimum-attainment lemma shows `scales X Y = {c | 1 ≤ c ∧ X ≤ c • Y}` attains
   its infimum whenever it is nonempty and `0 ≤ X, Y`, from which both inequalities on
   `gamma (partialSum A t) (partialSum B t)` and `gamma (totalSum A) (totalSum B)` follow.
-/

namespace OMA.P_mo_281713

open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators

abbrev Mat (n : ℕ) := OMA.S_mo_281713.Mat n

private abbrev PosSD {n : ℕ} (M : Mat n) : Prop :=
  @Matrix.PosSemidef (Fin n) ℂ _ (@RCLike.toPartialOrder ℂ _) _ M

private lemma nonneg_iff_psd {n : ℕ} {M : Mat n} : (0 : Mat n) ≤ M ↔ PosSD M :=
  Matrix.nonneg_iff_posSemidef

private lemma ofReal_nonneg_cplx {r : ℝ} (hr : 0 ≤ r) :
    @LE.le ℂ (@Preorder.toLE ℂ (@PartialOrder.toPreorder ℂ (@RCLike.toPartialOrder ℂ _))) 0 (r : ℂ) :=
  RCLike.nonneg_iff.mpr ⟨by simp [hr], Complex.ofReal_im r⟩

private lemma le_iff_sub_psd {n : ℕ} {M N : Mat n} : M ≤ N ↔ PosSD (N - M) :=
  sub_nonneg.symm.trans nonneg_iff_psd

private lemma finsupp_quad_eq {n : ℕ} (M : Mat n) (x : Fin n →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (⇑x) ⬝ᵥ M.mulVec (⇑x) := by
  have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      ∑ i : Fin n, ∑ j : Fin n, star (x i) * M i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finsupp.sum_fintype _ _ (fun _ => by simp)
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

private lemma psd_eig_nonneg {n : ℕ} {M : Mat n} (hM : PosSD M) (i : Fin n) :
    0 ≤ hM.1.eigenvalues i := by
  rw [hM.1.eigenvalues_eq i]
  let x : Fin n →₀ ℂ := Finsupp.equivFunOnFinite.symm (hM.1.eigenvectorBasis i).ofLp
  have hx : ⇑x = (hM.1.eigenvectorBasis i).ofLp := rfl
  have hq := hM.2 x
  rw [finsupp_quad_eq, hx] at hq
  exact (RCLike.nonneg_iff.mp hq).1

private lemma abs_eig_le_norm {n : ℕ} {M : Mat n} (hM : M.IsHermitian) (i : Fin n) :
    |hM.eigenvalues i| ≤ ‖M‖ := by
  let v : EuclideanSpace ℂ (Fin n) := hM.eigenvectorBasis i
  let w : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm (M.mulVec v.ofLp)
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hw_norm : ‖w‖ ≤ ‖M‖ * ‖v‖ := Matrix.l2_opNorm_mulVec M v
  have hinner : star v.ofLp ⬝ᵥ M.mulVec v.ofLp = @inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hM.eigenvalues_eq i, hinner]
  have h1 : |RCLike.re (@inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w)| ≤
      ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w‖ :=
    RCLike.abs_re_le_norm _
  have h2 : ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w‖ ≤ ‖v‖ * ‖w‖ :=
    norm_inner_le_norm v w
  calc
    |RCLike.re (@inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w)|
      ≤ ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ v w‖ := h1
    _ ≤ ‖v‖ * ‖w‖ := h2
    _ ≤ 1 * (‖M‖ * 1) := by
        rw [hv_norm]
        exact mul_le_mul_of_nonneg_left (hw_norm.trans (by rw [hv_norm])) zero_le_one
    _ = ‖M‖ := by ring

private lemma eig_le_norm {n : ℕ} {M : Mat n} (hM : PosSD M) (i : Fin n) :
    hM.1.eigenvalues i ≤ ‖M‖ :=
  (le_abs_self _).trans (abs_eig_le_norm hM.1 i)

private lemma spectral_pow {n : ℕ} {M : Mat n} (hM : M.IsHermitian) (k : ℕ) :
    M ^ k = (hM.eigenvectorUnitary : Mat n) *
      Matrix.diagonal (fun i : Fin n => ((hM.eigenvalues i : ℂ) ^ k)) *
      star (hM.eigenvectorUnitary : Mat n) := by
  let U : Mat n := hM.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal (fun i : Fin n => (hM.eigenvalues i : ℂ)) * star U := by
    simpa [U, Function.comp_def] using hM.spectral_theorem
  induction k with
  | zero =>
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simp [U, hUU']
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rhs; rw [hspec]
    calc
      (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ k) * star U) *
          (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U)
        = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ k) * (star U * U) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ k) *
            Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) * star U := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) ^ (k + 1)) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          simp_rw [← pow_succ]

private lemma spectral_sum_diag {n : ℕ} (U : Mat n) (f : ℕ → Fin n → ℂ) (s : Finset ℕ) :
    ∑ k ∈ s, U * Matrix.diagonal (f k) * star U =
      U * Matrix.diagonal (fun i => ∑ k ∈ s, f k i) * star U := by
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext a b
  simp [Matrix.sum_apply, Matrix.diagonal_apply]

private lemma spectral_partialSum {n : ℕ} {M : Mat n} (hM : M.IsHermitian) (t : ℕ) :
    OMA.S_mo_281713.partialSum M t = (hM.eigenvectorUnitary : Mat n) *
      Matrix.diagonal (fun i : Fin n =>
        ((∑ k ∈ Finset.range (t + 1), (hM.eigenvalues i) ^ k : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Mat n) := by
  unfold OMA.S_mo_281713.partialSum
  simp_rw [spectral_pow hM]
  rw [spectral_sum_diag]
  congr 2; ext i; push_cast; rfl

private lemma spectral_totalSum {n : ℕ} {M : Mat n} (hM : PosSD M) (hnorm : ‖M‖ < 1) :
    OMA.S_mo_281713.totalSum M = (hM.1.eigenvectorUnitary : Mat n) *
      Matrix.diagonal (fun i : Fin n => (((1 - hM.1.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
      star (hM.1.eigenvectorUnitary : Mat n) := by
  let hH := hM.1
  let U : Mat n := hH.eigenvectorUnitary
  let E : Fin n → Mat n := fun i => U * Matrix.diagonal (Pi.single i (1 : ℂ)) * star U
  have hdiag_decomp : ∀ c : Fin n → ℂ, U * Matrix.diagonal c * star U = ∑ i : Fin n, c i • E i := by
    intro c
    have hdiag : Matrix.diagonal c = ∑ i : Fin n, c i • Matrix.diagonal (Pi.single i (1 : ℂ)) := by
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hdiag, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [E]
  have hhas : HasSum (fun k : ℕ => M ^ k)
      (U * Matrix.diagonal (fun i : Fin n => (((1 - hH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U) := by
    have hterm : ∀ k : ℕ, M ^ k = ∑ i : Fin n, ((hH.eigenvalues i : ℂ) ^ k) • E i := by
      intro k
      rw [spectral_pow hH k, hdiag_decomp]
    simp_rw [hterm]
    rw [hdiag_decomp]
    refine hasSum_sum fun i _ => ?_
    have hnorm_i : ‖(hH.eigenvalues i : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_eig_le_norm hH i).trans_lt hnorm
    have hgeom := hasSum_geometric_of_norm_lt_one hnorm_i
    have heq : (1 - (hH.eigenvalues i : ℂ))⁻¹ = (((1 - hH.eigenvalues i)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← heq]
    exact hgeom.smul_const (E i)
  unfold OMA.S_mo_281713.totalSum
  exact hhas.tsum_eq

private lemma diag_conj_psd {n : ℕ} (U : Mat n) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    PosSD (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) := by
  let D : Mat n := Matrix.diagonal (fun i => (d i : ℂ))
  have hD_herm : D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hM_herm : (U * D * star U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hD_herm.eq,
      Matrix.mul_assoc]
  refine ⟨hM_herm, fun x => ?_⟩
  rw [finsupp_quad_eq]
  let y : Fin n → ℂ := (star U).mulVec (⇑x)
  have hquad : star (⇑x) ⬝ᵥ (U * D * star U).mulVec (⇑x) = star y ⬝ᵥ D.mulVec y := by
    calc
      star (⇑x) ⬝ᵥ (U * D * star U).mulVec (⇑x)
        = star (⇑x) ⬝ᵥ U.mulVec (D.mulVec y) := by
            simp [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Matrix.vecMul (star (⇑x)) U ⬝ᵥ D.mulVec y := Matrix.dotProduct_mulVec _ _ _
      _ = star y ⬝ᵥ D.mulVec y := by
          have hst : Matrix.vecMul (star (⇑x)) U = star y := by
            ext i
            simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply, mul_comm]
          rw [hst]
  rw [hquad]
  have hsum : star y ⬝ᵥ D.mulVec y =
      ((∑ i : Fin n, d i * Complex.normSq (y i) : ℝ) : ℂ) := by
    simp only [D, dotProduct, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
  rw [hsum]
  exact ofReal_nonneg_cplx
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (Complex.normSq_nonneg _))

private lemma diag_conj_le {n : ℕ} (U : Mat n) {d₁ d₂ : Fin n → ℝ} (hle : ∀ i, d₁ i ≤ d₂ i) :
    U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * star U ≤
      U * Matrix.diagonal (fun i => (d₂ i : ℂ)) * star U := by
  rw [le_iff_sub_psd]
  have hdiff : U * Matrix.diagonal (fun i => (d₂ i : ℂ)) * star U -
      U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * star U =
      U * Matrix.diagonal (fun i => ((d₂ i - d₁ i : ℝ) : ℂ)) * star U := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hdiff]
  exact diag_conj_psd U (fun i => sub_nonneg.mpr (hle i))

private lemma diag_conj_nonneg {n : ℕ} (U : Mat n) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (0 : Mat n) ≤ U * Matrix.diagonal (fun i => (d i : ℂ)) * star U := by
  rw [nonneg_iff_psd]
  exact diag_conj_psd U hd

private lemma isLeast_scales {n : ℕ} {X Y : Mat n} (hX : (0 : Mat n) ≤ X) (hY : (0 : Mat n) ≤ Y)
    (hne : (OMA.S_mo_281713.scales X Y).Nonempty) :
    IsLeast (OMA.S_mo_281713.scales X Y) (OMA.S_mo_281713.gamma X Y) := by
  let S := OMA.S_mo_281713.scales X Y
  let g := OMA.S_mo_281713.gamma X Y
  have hbdd : BddBelow S := ⟨1, fun _ hc => hc.1⟩
  refine ⟨⟨le_csInf hne (fun _ hc => hc.1), ?_⟩, fun _ hc => csInf_le hbdd hc⟩
  rw [le_iff_sub_psd]
  rw [nonneg_iff_psd] at hX hY
  have hgHerm : (g • Y - X).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hY.1.eq, hX.1.eq, star_trivial]
  refine ⟨hgHerm, fun x => ?_⟩
  rw [finsupp_quad_eq]
  have hY2 := hY.2 x
  rw [finsupp_quad_eq] at hY2
  have hX2 := hX.2 x
  rw [finsupp_quad_eq] at hX2
  have hYx_nn := RCLike.nonneg_iff.mp hY2
  have hXx_nn := RCLike.nonneg_iff.mp hX2
  let a : ℝ := RCLike.re (star (⇑x) ⬝ᵥ Y.mulVec (⇑x))
  let b : ℝ := RCLike.re (star (⇑x) ⬝ᵥ X.mulVec (⇑x))
  have ha : 0 ≤ a := hYx_nn.1
  have hYc : star (⇑x) ⬝ᵥ Y.mulVec (⇑x) = (a : ℂ) := Complex.ext rfl hYx_nn.2
  have hXc : star (⇑x) ⬝ᵥ X.mulVec (⇑x) = (b : ℂ) := Complex.ext rfl hXx_nn.2
  have hform_vec : ∀ r : ℝ,
      star (⇑x) ⬝ᵥ (r • Y - X).mulVec (⇑x) = ((r * a - b : ℝ) : ℂ) := by
    intro r
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hYc, hXc,
      Complex.real_smul]
    push_cast; ring
  have hbc : ∀ c ∈ S, b ≤ c * a := by
    intro c hc
    have hhc2 := (le_iff_sub_psd.mp hc.2).2 x
    rw [finsupp_quad_eq] at hhc2
    have hpos := RCLike.nonneg_iff.mp hhc2
    have hre : RCLike.re (star (⇑x) ⬝ᵥ (c • Y - X).mulVec (⇑x)) = c * a - b := by
      rw [hform_vec c]; rfl
    linarith [hpos.1]
  have hgab : 0 ≤ g * a - b := by
    rw [sub_nonneg]
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · obtain ⟨c, hc⟩ := hne
      have hle0 := hbc c hc
      rw [← ha0] at hle0 ⊢
      linarith
    · have hdiv : b / a ≤ g := le_csInf hne fun c hc => (div_le_iff₀ ha_pos).mpr (hbc c hc)
      exact (div_le_iff₀ ha_pos).mp hdiv
  rw [hform_vec g]
  exact ofReal_nonneg_cplx hgab

private lemma unit_eq_conj_one {n : ℕ} {M : Mat n} (hM : M.IsHermitian) :
    (1 : Mat n) = (hM.eigenvectorUnitary : Mat n) * Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) *
      star (hM.eigenvectorUnitary : Mat n) := by
  have hUU' : (hM.eigenvectorUnitary : Mat n) * star (hM.eigenvectorUnitary : Mat n) = 1 :=
    Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simp [hUU']

private lemma smul_le_smul_real {n : ℕ} {c : ℝ} {X Y : Mat n} (hc : 0 ≤ c) (hXY : X ≤ Y) :
    c • X ≤ c • Y := by
  rw [le_iff_sub_psd] at hXY ⊢
  rw [← smul_sub]
  have hHerm : (c • (Y - X)).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, hXY.1.eq, star_trivial]
  refine ⟨hHerm, fun x => ?_⟩
  rw [finsupp_quad_eq, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  have hq0 := hXY.2 x
  rw [finsupp_quad_eq] at hq0
  have hq := RCLike.nonneg_iff.mp hq0
  have hzc : star (⇑x) ⬝ᵥ (Y - X).mulVec (⇑x) = ((RCLike.re (star (⇑x) ⬝ᵥ (Y - X).mulVec (⇑x)) : ℝ) : ℂ) :=
    Complex.ext rfl hq.2
  rw [hzc]
  have hmul : (c : ℂ) * ((RCLike.re (star (⇑x) ⬝ᵥ (Y - X).mulVec (⇑x)) : ℝ) : ℂ) =
      ((c * RCLike.re (star (⇑x) ⬝ᵥ (Y - X).mulVec (⇑x)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hmul]
  exact ofReal_nonneg_cplx (mul_nonneg hc hq.1)

private lemma smul_diag_conj {n : ℕ} (r : ℝ) (U : Mat n) (d : Fin n → ℝ) :
    r • (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) =
      U * Matrix.diagonal (fun i => ((r * d i : ℝ) : ℂ)) * star U := by
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext a b
  simp only [Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · simp [Complex.real_smul]
  · simp

private lemma main_aux : ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
    ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
    (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
    ∀ t : ℕ,
      let g := OMA.S_mo_281713.gamma (OMA.S_mo_281713.partialSum A t) (OMA.S_mo_281713.partialSum B t)
      let gTop := OMA.S_mo_281713.gamma (OMA.S_mo_281713.totalSum A) (OMA.S_mo_281713.totalSum B)
      IsLeast (OMA.S_mo_281713.scales (OMA.S_mo_281713.partialSum A t) (OMA.S_mo_281713.partialSum B t)) g ∧
      IsLeast (OMA.S_mo_281713.scales (OMA.S_mo_281713.totalSum A) (OMA.S_mo_281713.totalSum B)) gTop ∧
      (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := by
  intro n A B _ε hA0 hB0 hAn hBn _hε0 _hε1 _hL _hU t g gTop
  have hAp : PosSD A := nonneg_iff_psd.mp hA0
  have hBp : PosSD B := nonneg_iff_psd.mp hB0
  let UA : Mat n := hAp.1.eigenvectorUnitary
  let UB : Mat n := hBp.1.eigenvectorUnitary
  let eigA := hAp.1.eigenvalues
  let eigB := hBp.1.eigenvalues
  have heigA_ge : ∀ i, 0 ≤ eigA i := psd_eig_nonneg hAp
  have heigA_le : ∀ i, eigA i ≤ ‖A‖ := eig_le_norm hAp
  have heigA_lt : ∀ i, eigA i < 1 := fun i => (heigA_le i).trans_lt hAn
  have heigB_ge : ∀ i, 0 ≤ eigB i := psd_eig_nonneg hBp
  have heigB_le : ∀ i, eigB i ≤ ‖B‖ := eig_le_norm hBp
  have heigB_lt : ∀ i, eigB i < 1 := fun i => (heigB_le i).trans_lt hBn

  have hPA0 : (0 : Mat n) ≤ OMA.S_mo_281713.partialSum A t := by
    rw [spectral_partialSum hAp.1 t]
    exact diag_conj_nonneg UA fun i => Finset.sum_nonneg fun k _ => pow_nonneg (heigA_ge i) k
  have hPB0 : (0 : Mat n) ≤ OMA.S_mo_281713.partialSum B t := by
    rw [spectral_partialSum hBp.1 t]
    exact diag_conj_nonneg UB fun i => Finset.sum_nonneg fun k _ => pow_nonneg (heigB_ge i) k
  have hTA0 : (0 : Mat n) ≤ OMA.S_mo_281713.totalSum A := by
    rw [spectral_totalSum hAp hAn]
    exact diag_conj_nonneg UA fun i => inv_nonneg.mpr (sub_nonneg.mpr (heigA_lt i).le)
  have hTB0 : (0 : Mat n) ≤ OMA.S_mo_281713.totalSum B := by
    rw [spectral_totalSum hBp hBn]
    exact diag_conj_nonneg UB fun i => inv_nonneg.mpr (sub_nonneg.mpr (heigB_lt i).le)

  have hPA_le_TA : OMA.S_mo_281713.partialSum A t ≤ OMA.S_mo_281713.totalSum A := by
    rw [spectral_partialSum hAp.1 t, spectral_totalSum hAp hAn]
    refine diag_conj_le UA fun i => ?_
    have h1l : 0 < 1 - eigA i := sub_pos.mpr (heigA_lt i)
    rw [geom_sum_eq (ne_of_lt (heigA_lt i)), ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (heigA_ge i) _)) h1l.le
  have hPB_le_TB : OMA.S_mo_281713.partialSum B t ≤ OMA.S_mo_281713.totalSum B := by
    rw [spectral_partialSum hBp.1 t, spectral_totalSum hBp hBn]
    refine diag_conj_le UB fun i => ?_
    have h1l : 0 < 1 - eigB i := sub_pos.mpr (heigB_lt i)
    rw [geom_sum_eq (ne_of_lt (heigB_lt i)), ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (heigB_ge i) _)) h1l.le

  have hTA_low : (1 - ‖A‖ ^ (t + 1)) • OMA.S_mo_281713.totalSum A ≤ OMA.S_mo_281713.partialSum A t := by
    rw [spectral_totalSum hAp hAn, smul_diag_conj, spectral_partialSum hAp.1 t]
    refine diag_conj_le UA fun i => ?_
    have h1l : 0 < 1 - eigA i := sub_pos.mpr (heigA_lt i)
    rw [geom_sum_eq (ne_of_lt (heigA_lt i)), ← neg_div_neg_eq, neg_sub, neg_sub, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ (heigA_ge i) (heigA_le i) (t + 1)) 1) h1l.le
  have hTB_low : (1 - ‖B‖ ^ (t + 1)) • OMA.S_mo_281713.totalSum B ≤ OMA.S_mo_281713.partialSum B t := by
    rw [spectral_totalSum hBp hBn, smul_diag_conj, spectral_partialSum hBp.1 t]
    refine diag_conj_le UB fun i => ?_
    have h1l : 0 < 1 - eigB i := sub_pos.mpr (heigB_lt i)
    rw [geom_sum_eq (ne_of_lt (heigB_lt i)), ← neg_div_neg_eq, neg_sub, neg_sub, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ (heigB_ge i) (heigB_le i) (t + 1)) 1) h1l.le

  have h1_le_TB : (1 : Mat n) ≤ OMA.S_mo_281713.totalSum B := by
    rw [unit_eq_conj_one hBp.1, spectral_totalSum hBp hBn]
    refine diag_conj_le UB fun i => ?_
    have h1l : 0 < 1 - eigB i := sub_pos.mpr (heigB_lt i)
    exact (one_le_inv₀ h1l).mpr (sub_le_self 1 (heigB_ge i))
  have hTA_le_inv : OMA.S_mo_281713.totalSum A ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := by
    have h1c : (fun _ : Fin n => (1 : ℂ)) = (fun _ : Fin n => ((1 : ℝ) : ℂ)) := by ext; simp
    rw [spectral_totalSum hAp hAn, unit_eq_conj_one hAp.1, h1c, smul_diag_conj]
    refine diag_conj_le UA fun i => ?_
    rw [mul_one]
    exact inv_anti₀ (sub_pos.mpr hAn) (sub_le_sub_left (heigA_le i) 1)

  have h1_le_invA : 1 ≤ (1 - ‖A‖)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hAn)).mpr (sub_le_self 1 (norm_nonneg A))
  have hne_top : (OMA.S_mo_281713.scales (OMA.S_mo_281713.totalSum A) (OMA.S_mo_281713.totalSum B)).Nonempty := by
    refine ⟨(1 - ‖A‖)⁻¹, h1_le_invA, ?_⟩
    exact hTA_le_inv.trans (smul_le_smul_real (by positivity) h1_le_TB)
  have hgTop_least :
      IsLeast (OMA.S_mo_281713.scales (OMA.S_mo_281713.totalSum A) (OMA.S_mo_281713.totalSum B)) gTop :=
    isLeast_scales hTA0 hTB0 hne_top

  have hApow_lt1 : ‖A‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg A) hAn (Nat.succ_ne_zero t)
  have hBpow_lt1 : ‖B‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg B) hBn (Nat.succ_ne_zero t)
  have hApow_ge0 : 0 ≤ ‖A‖ ^ (t + 1) := pow_nonneg (norm_nonneg A) _
  have hBpow_ge0 : 0 ≤ ‖B‖ ^ (t + 1) := pow_nonneg (norm_nonneg B) _
  have h1A_pos : 0 < 1 - ‖A‖ ^ (t + 1) := sub_pos.mpr hApow_lt1
  have h1B_pos : 0 < 1 - ‖B‖ ^ (t + 1) := sub_pos.mpr hBpow_lt1
  have h1B_le1 : 1 - ‖B‖ ^ (t + 1) ≤ 1 := sub_le_self 1 hBpow_ge0
  have h1A_le1 : 1 - ‖A‖ ^ (t + 1) ≤ 1 := sub_le_self 1 hApow_ge0

  have hgTop_ge1 : 1 ≤ gTop := hgTop_least.1.1
  have htop_mem_pt :
      gTop / (1 - ‖B‖ ^ (t + 1)) ∈
        OMA.S_mo_281713.scales (OMA.S_mo_281713.partialSum A t) (OMA.S_mo_281713.partialSum B t) := by
    refine ⟨(one_le_div h1B_pos).mpr (h1B_le1.trans hgTop_ge1), ?_⟩
    calc
      OMA.S_mo_281713.partialSum A t ≤ OMA.S_mo_281713.totalSum A := hPA_le_TA
      _ ≤ gTop • OMA.S_mo_281713.totalSum B := hgTop_least.1.2
      _ = (gTop / (1 - ‖B‖ ^ (t + 1))) • ((1 - ‖B‖ ^ (t + 1)) • OMA.S_mo_281713.totalSum B) := by
          rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt h1B_pos)]
      _ ≤ (gTop / (1 - ‖B‖ ^ (t + 1))) • OMA.S_mo_281713.partialSum B t :=
          smul_le_smul_real (div_nonneg (by linarith) h1B_pos.le) hTB_low

  have hg_least :
      IsLeast (OMA.S_mo_281713.scales (OMA.S_mo_281713.partialSum A t) (OMA.S_mo_281713.partialSum B t)) g :=
    isLeast_scales hPA0 hPB0 ⟨_, htop_mem_pt⟩

  have hg_ge1 : 1 ≤ g := hg_least.1.1
  have hpt_mem_top :
      g / (1 - ‖A‖ ^ (t + 1)) ∈
        OMA.S_mo_281713.scales (OMA.S_mo_281713.totalSum A) (OMA.S_mo_281713.totalSum B) := by
    refine ⟨(one_le_div h1A_pos).mpr (h1A_le1.trans hg_ge1), ?_⟩
    have h1 : (1 - ‖A‖ ^ (t + 1)) • OMA.S_mo_281713.totalSum A ≤ g • OMA.S_mo_281713.totalSum B :=
      hTA_low.trans (hg_least.1.2.trans (smul_le_smul_real (by linarith) hPB_le_TB))
    have h2 := smul_le_smul_real (inv_nonneg.mpr h1A_pos.le) h1
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h1A_pos), one_smul, smul_smul,
      inv_mul_eq_div] at h2
    exact h2

  have hub : g ≤ gTop / (1 - ‖B‖ ^ (t + 1)) := hg_least.2 htop_mem_pt
  have hlb : (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g := by
    have h := hgTop_least.2 hpt_mem_top
    rwa [le_div_iff₀ h1A_pos, mul_comm gTop _] at h

  exact ⟨hg_least, hgTop_least, hlb, hub⟩

end OMA.P_mo_281713

theorem OMA.solution : type_of% @OMA.S_mo_281713.main := OMA.P_mo_281713.main_aux
