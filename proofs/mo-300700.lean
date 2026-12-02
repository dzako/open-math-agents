import OMAStatements.S_mo_300700

open MeasureTheory OMA.S_mo_300700
open scoped ContDiff Matrix

namespace OMA.P_mo_300700

/-! ### Section 1: Pure Matrix Algebra — Cauchy–Binet & Compound Matrix Identities -/

private lemma strictMono_eq_of_range_eq {d k : ℕ} {I J : MinorIdx d k}
    (h : Set.range I.1 = Set.range J.1) : I = J := by
  apply Subtype.ext
  have h1 : Finset.image I.1 Finset.univ = Finset.image J.1 Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp h x
  have hcardI : (Finset.image I.1 Finset.univ).card = k := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  have hcardJ : (Finset.image J.1 Finset.univ).card = k := by
    rw [Finset.card_image_of_injective _ J.2.injective, Finset.card_fin]
  have hembI : OrderEmbedding.ofStrictMono I.1 I.2 =
      (Finset.image I.1 Finset.univ).orderEmbOfFin hcardI :=
    Finset.orderEmbOfFin_unique' hcardI fun a => Finset.mem_image_of_mem I.1 (Finset.mem_univ a)
  have hembJ : OrderEmbedding.ofStrictMono J.1 J.2 =
      (Finset.image J.1 Finset.univ).orderEmbOfFin hcardJ :=
    Finset.orderEmbOfFin_unique' hcardJ fun a => Finset.mem_image_of_mem J.1 (Finset.mem_univ a)
  funext a
  have hcast : ∀ (S T : Finset (Fin d)) (hS : S.card = k) (hT : T.card = k),
      S = T → S.orderEmbOfFin hS a = T.orderEmbOfFin hT a := by
    rintro S _ hS hT rfl; rfl
  have hEq := hcast _ _ hcardI hcardJ h1
  rw [← hembI, ← hembJ] at hEq
  exact hEq

private lemma exists_minorIdx_perm_of_inj {d k : ℕ} {g : Fin k → Fin d}
    (hg : Function.Injective g) :
    ∃ (K : MinorIdx d k) (τ : Equiv.Perm (Fin k)), g = K.1 ∘ τ := by
  let S : Finset (Fin d) := Finset.image g Finset.univ
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  let emb := S.orderEmbOfFin hcard
  let K : MinorIdx d k := ⟨emb, emb.strictMono⟩
  have hrange : Set.range K.1 = Set.range g := by
    ext x
    simp only [Set.mem_range, K, emb]
    constructor
    · rintro ⟨a, rfl⟩
      have hmem : S.orderEmbOfFin hcard a ∈ S := Finset.orderEmbOfFin_mem S hcard a
      rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
      exact ⟨b, hb⟩
    · rintro ⟨a, rfl⟩
      have hmem : g a ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ a)
      have hr : (S : Set (Fin d)) = Set.range (S.orderEmbOfFin hcard) :=
        (Finset.range_orderEmbOfFin S hcard).symm
      have : g a ∈ Set.range (S.orderEmbOfFin hcard) := by rw [← hr]; exact hmem
      exact this
  have hfn : ∀ a : Fin k, ∃ b : Fin k, K.1 b = g a := fun a => by
    have : g a ∈ Set.range K.1 := by rw [hrange]; exact ⟨a, rfl⟩
    exact this
  choose f hf using hfn
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hg
    rw [← hf a, ← hf b, hab]
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨K, τ, ?_⟩
  funext a
  exact (hf a).symm

private lemma minorIdx_perm_inj {d k : ℕ} {K₁ K₂ : MinorIdx d k}
    {τ₁ τ₂ : Equiv.Perm (Fin k)} (h : K₁.1 ∘ τ₁ = K₂.1 ∘ τ₂) :
    K₁ = K₂ ∧ τ₁ = τ₂ := by
  have hrange : Set.range K₁.1 = Set.range K₂.1 := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨τ₂ (τ₁.symm a), ?_⟩
      have := congrFun h (τ₁.symm a)
      simpa using this.symm
    · rintro ⟨a, rfl⟩
      refine ⟨τ₁ (τ₂.symm a), ?_⟩
      have := congrFun h (τ₂.symm a)
      simpa using this
  have hK : K₁ = K₂ := strictMono_eq_of_range_eq hrange
  subst hK
  refine ⟨rfl, ?_⟩
  exact Equiv.ext fun a => K₁.2.injective (congrFun h a)

private noncomputable def injEquivMinorIdxPerm (d k : ℕ) :
    MinorIdx d k × Equiv.Perm (Fin k) ≃ { g : Fin k → Fin d // Function.Injective g } :=
  Equiv.ofBijective
    (fun p => ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩)
    ⟨fun p q h => by
      have h1 : p.1.1 ∘ p.2 = q.1.1 ∘ q.2 := congrArg Subtype.val h
      obtain ⟨hK, hτ⟩ := minorIdx_perm_inj h1
      exact Prod.ext hK hτ,
     fun g => by
      obtain ⟨K, τ, hEq⟩ := exists_minorIdx_perm_of_inj g.2
      exact ⟨(K, τ), Subtype.ext hEq.symm⟩⟩

private noncomputable def minorIdxOfInj {d k : ℕ} {g : Fin k → Fin d}
    (hg : Function.Injective g) : MinorIdx d k :=
  ((injEquivMinorIdxPerm d k).symm ⟨g, hg⟩).1

private noncomputable def permOfInj {d k : ℕ} {g : Fin k → Fin d}
    (hg : Function.Injective g) : Equiv.Perm (Fin k) :=
  ((injEquivMinorIdxPerm d k).symm ⟨g, hg⟩).2

private lemma minorIdxOfInj_comp_permOfInj {d k : ℕ} {g : Fin k → Fin d}
    (hg : Function.Injective g) :
    (minorIdxOfInj hg).1 ∘ (permOfInj hg) = g := by
  have h := (injEquivMinorIdxPerm d k).apply_symm_apply ⟨g, hg⟩
  exact congrArg Subtype.val h

private lemma minorIdxOfInj_range {d k : ℕ} {g : Fin k → Fin d}
    (hg : Function.Injective g) :
    Set.range (minorIdxOfInj hg).1 = Set.range g := by
  conv_rhs => rw [← minorIdxOfInj_comp_permOfInj hg]
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(permOfInj hg).symm a, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨permOfInj hg a, rfl⟩

private lemma det_submatrix_of_inj {d k : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    {r c : Fin k → Fin d} (hr : Function.Injective r) (hc : Function.Injective c) :
    (C.submatrix r c).det =
      ((Equiv.Perm.sign (permOfInj hr) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (permOfInj hc) : ℤ) : ℝ) *
      compoundMatrix C (minorIdxOfInj hr) (minorIdxOfInj hc) := by
  have hsub : C.submatrix r c =
      ((C.submatrix (minorIdxOfInj hr).1 (minorIdxOfInj hc).1).submatrix
        (permOfInj hr) id).submatrix id (permOfInj hc) := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq]
    have h1 := congrFun (minorIdxOfInj_comp_permOfInj hr) a
    have h2 := congrFun (minorIdxOfInj_comp_permOfInj hc) b
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  simp only [compoundMatrix]
  ring

private lemma compoundMatrix_mul {d k : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    compoundMatrix (k := k) (A * B) = compoundMatrix (k := k) A * compoundMatrix (k := k) B := by
  classical
  ext I J
  simp only [compoundMatrix, Matrix.mul_apply]
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin k),
      ∏ a : Fin k, (A * B) (I.1 (σ a)) (J.1 a) =
        ∑ g : Fin k → Fin d, (∏ a : Fin k, A (I.1 (σ a)) (g a)) * (∏ a : Fin k, B (g a) (J.1 a)) := by
    intro σ
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [Matrix.submatrix_apply, hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hfactor : ∀ g : Fin k → Fin d,
      ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ((∏ a : Fin k, A (I.1 (σ a)) (g a)) * (∏ a : Fin k, B (g a) (J.1 a))) =
      (A.submatrix I.1 g).det * (∏ a : Fin k, B (g a) (J.1 a)) := by
    intro g
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, mul_assoc]
  simp_rw [hfactor]
  have hvanish : ∀ g : Fin k → Fin d, ¬ Function.Injective g →
      (A.submatrix I.1 g).det * (∏ a : Fin k, B (g a) (J.1 a)) = 0 := by
    intro g hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    have hdet : (A.submatrix I.1 g).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hab])
    rw [hdet, zero_mul]
  have hsum_inj :
      ∑ g : Fin k → Fin d, (A.submatrix I.1 g).det * (∏ a : Fin k, B (g a) (J.1 a)) =
      ∑ g : { g : Fin k → Fin d // Function.Injective g },
        (A.submatrix I.1 g.1).det * (∏ a : Fin k, B (g.1 a) (J.1 a)) := by
    have h1 :
        ∑ g : { g : Fin k → Fin d // Function.Injective g },
          (A.submatrix I.1 g.1).det * (∏ a : Fin k, B (g.1 a) (J.1 a)) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin d => Function.Injective g),
          (A.submatrix I.1 g).det * (∏ a : Fin k, B (g a) (J.1 a)) :=
      (Finset.sum_subtype (Finset.univ.filter (fun g : Fin k → Fin d => Function.Injective g))
        (fun g => by simp) (fun g => (A.submatrix I.1 g).det * (∏ a : Fin k, B (g a) (J.1 a)))).symm
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : Function.Injective g
    · simp [hg]
    · simp [hg, hvanish g hg]
  rw [hsum_inj, ← Equiv.sum_comp (injEquivMinorIdxPerm d k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hKterm : ∀ τ : Equiv.Perm (Fin k),
      (A.submatrix I.1 (K.1 ∘ τ)).det * (∏ a : Fin k, B (K.1 (τ a)) (J.1 a)) =
        (A.submatrix I.1 K.1).det *
          (Equiv.Perm.sign τ • ∏ a : Fin k, B (K.1 (τ a)) (J.1 a)) := by
    intro τ
    have hsub : A.submatrix I.1 (K.1 ∘ τ) = (A.submatrix I.1 K.1).submatrix id τ := by
      ext a b; rfl
    rw [hsub, Matrix.det_permute']
    simp [Units.smul_def, zsmul_eq_mul]
    ring
  change ∑ τ : Equiv.Perm (Fin k),
      (A.submatrix I.1 (K.1 ∘ τ)).det * (∏ a : Fin k, B (K.1 (τ a)) (J.1 a)) =
    (A.submatrix I.1 K.1).det * (B.submatrix K.1 J.1).det
  simp_rw [hKterm, ← Finset.mul_sum, Matrix.det_apply]
  rfl

private lemma compoundMatrix_one {d k : ℕ} :
    compoundMatrix (1 : Matrix (Fin d) (Fin d) ℝ) =
      (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) := by
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (1 : Matrix (Fin d) (Fin d) ℝ).submatrix I.1 I.1 = 1 := by
      ext a b
      simp [Matrix.one_apply, I.2.injective.eq_iff]
    simp [compoundMatrix, hsub]
  · have hex : ∃ a : Fin k, I.1 a ∉ Set.range J.1 := by
      by_contra hall
      push Not at hall
      have hsub : Finset.image I.1 Finset.univ ⊆ Finset.image J.1 Finset.univ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hcard : (Finset.image I.1 Finset.univ).card = (Finset.image J.1 Finset.univ).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
            Finset.card_image_of_injective _ J.2.injective]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      apply hIJ
      apply strictMono_eq_of_range_eq
      ext x
      have hx := Finset.ext_iff.mp heq x
      simpa [Finset.mem_image, Set.mem_range] using hx
    obtain ⟨a, ha⟩ := hex
    have hrow : ∀ b : Fin k, ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix I.1 J.1) a b = 0 := by
      intro b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [if_neg]
      intro hEq
      exact ha ⟨b, hEq.symm⟩
    simp [compoundMatrix, hIJ, Matrix.det_eq_zero_of_row_eq_zero a hrow]

private lemma compoundMatrix_inv {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) :
    (compoundMatrix (k := k) A).det ≠ 0 ∧
      compoundMatrix (k := k) (A⁻¹) = (compoundMatrix (k := k) A)⁻¹ := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hmul : compoundMatrix (k := k) A * compoundMatrix (k := k) (A⁻¹) = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv A hunit, compoundMatrix_one]
  have hdet_mul : (compoundMatrix (k := k) A).det * (compoundMatrix (k := k) (A⁻¹)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet_ne : (compoundMatrix (k := k) A).det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  refine ⟨hdet_ne, ?_⟩
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma compoundMatrix_diagonal_diag {d k : ℕ} (v : Fin d → ℝ) (I : MinorIdx d k) :
    compoundMatrix (Matrix.diagonal v) I I = ∏ m : Fin k, v (I.1 m) := by
  have hsub : (Matrix.diagonal v).submatrix I.1 I.1 = Matrix.diagonal (v ∘ I.1) := by
    ext a b
    simp [Matrix.diagonal, I.2.injective.eq_iff]
  simp [compoundMatrix, hsub, Matrix.det_diagonal]

/-! ### Section 2: Explicit Smooth Local Sign-Lift `G_base(N)` Near `I` (Zero IFT) -/

private lemma exists_avoid_pair {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    ∃ s : Fin (k - 1) → Fin d,
      Function.Injective s ∧ (∀ m, s m ≠ i) ∧ (∀ m, s m ≠ j) := by
  let S : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hcard : k - 1 ≤ S.card := by
    have h1 : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let emb := T.orderEmbOfFin hTcard
  refine ⟨emb, emb.injective, ?_, ?_⟩
  · intro m
    have hm : emb m ∈ S := hTS (Finset.orderEmbOfFin_mem T hTcard m)
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  · intro m
    have hm : emb m ∈ S := hTS (Finset.orderEmbOfFin_mem T hTcard m)
    exact (Finset.mem_erase.mp hm).1

private noncomputable def avoidSeq {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Fin (k - 1) → Fin d :=
  (exists_avoid_pair hkd i j hij).choose

private lemma avoidSeq_spec {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Function.Injective (avoidSeq hkd i j hij) ∧
    (∀ m, avoidSeq hkd i j hij m ≠ i) ∧
    (∀ m, avoidSeq hkd i j hij m ≠ j) :=
  (exists_avoid_pair hkd i j hij).choose_spec

private noncomputable def laplaceRow {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Fin (k + 1) → Fin d :=
  fun a =>
    if h0 : a.1 = 0 then j
    else if h1 : a.1 = 1 then i
    else avoidSeq hkd i j hij ⟨a.1 - 2, by omega⟩

private noncomputable def laplaceCol {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Fin (k + 1) → Fin d :=
  fun a =>
    if h0 : a.1 = 0 then i
    else if h1 : a.1 = 1 then i
    else avoidSeq hkd i j hij ⟨a.1 - 2, by omega⟩

private lemma laplaceRow_inj {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Function.Injective (laplaceRow hkd i j hij) := by
  have ⟨hs_inj, hs_i, hs_j⟩ := avoidSeq_spec hkd i j hij
  intro a b hab
  unfold laplaceRow at hab
  split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1' ha1' hb0''
  · exact Fin.ext (by omega)
  · exact absurd hab.symm hij
  · exact absurd hab.symm (hs_j _)
  · exact absurd hab hij
  · exact Fin.ext (by omega)
  · exact absurd hab.symm (hs_i _)
  · exact absurd hab (hs_j _)
  · exact absurd hab (hs_i _)
  · have hEq := hs_inj hab
    exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)

private lemma laplaceRow_succAbove_zero_eq_col_succ {d k : ℕ} (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) :
    laplaceRow hkd i j hij ∘ (0 : Fin (k + 1)).succAbove =
      laplaceCol hkd i j hij ∘ Fin.succ := by
  funext m
  simp only [Function.comp_apply, Fin.succAbove_zero, laplaceRow, laplaceCol]
  simp

private lemma laplaceCol_succ_inj {d k : ℕ} (hkd : k ≤ d - 1) (i j : Fin d) (hij : i ≠ j) :
    Function.Injective (laplaceCol hkd i j hij ∘ Fin.succ) := by
  rw [← laplaceRow_succAbove_zero_eq_col_succ hkd i j hij]
  exact (laplaceRow_inj hkd i j hij).comp (Fin.succAbove_right_injective)

private lemma laplaceRow_succAbove_inj {d k : ℕ} (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) (a : Fin (k + 1)) :
    Function.Injective (laplaceRow hkd i j hij ∘ a.succAbove) :=
  (laplaceRow_inj hkd i j hij).comp (Fin.succAbove_right_injective)

private lemma laplace_minor_ne_of_ne_zero {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) {a : Fin (k + 1)} (ha : a ≠ 0) :
    minorIdxOfInj (laplaceRow_succAbove_inj hkd i j hij a) ≠
      minorIdxOfInj (laplaceCol_succ_inj hkd i j hij) := by
  intro hEq
  have hrange : Set.range (laplaceRow hkd i j hij ∘ a.succAbove) =
      Set.range (laplaceCol hkd i j hij ∘ Fin.succ) := by
    rw [← minorIdxOfInj_range (laplaceRow_succAbove_inj hkd i j hij a),
        ← minorIdxOfInj_range (laplaceCol_succ_inj hkd i j hij), hEq]
  have hj_mem : j ∈ Set.range (laplaceRow hkd i j hij ∘ a.succAbove) := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    have ha0 : (⟨0, by omega⟩ : Fin k).castSucc < a := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc]
      exact Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
    simp only [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ ha0]
    simp [laplaceRow]
  rw [hrange] at hj_mem
  rcases hj_mem with ⟨m, hm⟩
  simp only [Function.comp_apply, laplaceCol, Fin.val_succ] at hm
  have hne0 : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
  rw [dif_neg hne0] at hm
  split_ifs at hm with h1
  · exact hij hm
  · exact (avoidSeq_spec hkd i j hij).2.2 _ hm

private noncomputable def laplaceCoeff {d k : ℕ} (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) (a : Fin (k + 1))
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : ℝ :=
  (-1 : ℝ) ^ a.1 *
    ((Equiv.Perm.sign (permOfInj (laplaceRow_succAbove_inj hkd i j hij a)) : ℤ) : ℝ) *
    ((Equiv.Perm.sign (permOfInj (laplaceCol_succ_inj hkd i j hij)) : ℤ) : ℝ) *
    N (minorIdxOfInj (laplaceRow_succAbove_inj hkd i j hij a))
      (minorIdxOfInj (laplaceCol_succ_inj hkd i j hij))

private lemma laplaceCoeff_one_zero {d k : ℕ} (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) :
    laplaceCoeff hkd i j hij 0 1 = 1 := by
  unfold laplaceCoeff
  have hfn : laplaceRow hkd i j hij ∘ (0 : Fin (k + 1)).succAbove =
      laplaceCol hkd i j hij ∘ Fin.succ :=
    laplaceRow_succAbove_zero_eq_col_succ hkd i j hij
  have hI : minorIdxOfInj (laplaceRow_succAbove_inj hkd i j hij 0) =
      minorIdxOfInj (laplaceCol_succ_inj hkd i j hij) := by
    simp only [minorIdxOfInj]
    congr 2
  have hP : permOfInj (laplaceRow_succAbove_inj hkd i j hij 0) =
      permOfInj (laplaceCol_succ_inj hkd i j hij) := by
    simp only [permOfInj]
    congr 2
  rw [hI, hP, Matrix.one_apply_eq]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_one]
  have hsq : ((Equiv.Perm.sign (permOfInj (laplaceCol_succ_inj hkd i j hij)) : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (permOfInj (laplaceCol_succ_inj hkd i j hij))) with
      h | h <;> simp [h]
  linarith [sq ((Equiv.Perm.sign (permOfInj (laplaceCol_succ_inj hkd i j hij)) : ℤ) : ℝ)]

private lemma laplaceCoeff_one_ne_zero {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) {a : Fin (k + 1)} (ha : a ≠ 0) :
    laplaceCoeff hkd i j hij a 1 = 0 := by
  unfold laplaceCoeff
  rw [Matrix.one_apply_ne (laplace_minor_ne_of_ne_zero hk2 hkd i j hij ha), mul_zero]

private lemma laplace_identity {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (i j : Fin d) (hij : i ≠ j) (C : Matrix (Fin d) (Fin d) ℝ) :
    ∑ a : Fin (k + 1),
      laplaceCoeff hkd i j hij a (compoundMatrix C) * C (laplaceRow hkd i j hij a) i = 0 := by
  have hdet0 : (C.submatrix (laplaceRow hkd i j hij) (laplaceCol hkd i j hij)).det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := (0 : Fin (k + 1))) (j := ⟨1, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this) (fun r => ?_)
    simp [Matrix.submatrix_apply, laplaceCol]
  rw [Matrix.det_succ_column_zero] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsub : (C.submatrix (laplaceRow hkd i j hij) (laplaceCol hkd i j hij)).submatrix
      a.succAbove Fin.succ =
      C.submatrix (laplaceRow hkd i j hij ∘ a.succAbove) (laplaceCol hkd i j hij ∘ Fin.succ) := by
    ext x y; rfl
  rw [hsub, det_submatrix_of_inj C (laplaceRow_succAbove_inj hkd i j hij a)
    (laplaceCol_succ_inj hkd i j hij)]
  simp only [Matrix.submatrix_apply, laplaceCol, Fin.val_zero, ↓reduceDIte, laplaceCoeff]
  ring

private noncomputable def linSysMat {d k : ℕ} (hkd : k ≤ d - 1) (i : Fin d)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j r =>
    if hij : i = j then
      if i = r then 1 else 0
    else
      ∑ a : Fin (k + 1), if a.1 ≠ 1 ∧ laplaceRow hkd i j hij a = r then
        laplaceCoeff hkd i j hij a N else 0

private noncomputable def linSysRhs {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (i : Fin d)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Fin d → ℝ :=
  fun j =>
    if hij : i = j then 1
    else -laplaceCoeff hkd i j hij ⟨1, by omega⟩ N

private lemma linSysMat_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (i : Fin d) :
    linSysMat hkd i 1 = 1 := by
  ext j r
  unfold linSysMat
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
  · rw [dif_neg hij]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.val_zero, ne_eq, zero_ne_one, not_false_eq_true, true_and,
        laplaceCoeff_one_zero hkd i j hij, laplaceRow, ↓reduceDIte, Matrix.one_apply]
    · intro a _ ha0
      split_ifs
      · exact laplaceCoeff_one_ne_zero hk2 hkd i j hij ha0
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

private lemma linSysRhs_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (i : Fin d) :
    linSysRhs hk2 hkd i 1 = Pi.single i (1 : ℝ) := by
  ext j
  unfold linSysRhs
  by_cases hij : i = j
  · subst hij; simp
  · rw [dif_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]
    have hne : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [laplaceCoeff_one_ne_zero hk2 hkd i j hij hne, neg_zero]

private lemma linSysMat_mulVec_col {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (i : Fin d)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    linSysMat hkd i (compoundMatrix C) *ᵥ (fun r => C r i) =
      C i i • linSysRhs hk2 hkd i (compoundMatrix C) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  unfold linSysMat linSysRhs
  by_cases hij : i = j
  · subst hij
    simp
  · simp_rw [dif_neg hij]
    have hswap :
        ∑ r : Fin d,
          (∑ a : Fin (k + 1), if a.1 ≠ 1 ∧ laplaceRow hkd i j hij a = r then
            laplaceCoeff hkd i j hij a (compoundMatrix C) else 0) * C r i =
        ∑ a : Fin (k + 1), if a.1 ≠ 1 then
          laplaceCoeff hkd i j hij a (compoundMatrix C) * C (laplaceRow hkd i j hij a) i else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha1 : a.1 = 1
      · simp [ha1]
      · simp only [ha1, ne_eq, not_false_eq_true, true_and]
        rw [Finset.sum_eq_single (laplaceRow hkd i j hij a)]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
    rw [hswap]
    have hid := laplace_identity hk2 hkd i j hij C
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (k + 1)))] at hid
    have herase :
        ∑ a : Fin (k + 1),
          (if a.1 ≠ 1 then
            laplaceCoeff hkd i j hij a (compoundMatrix C) * C (laplaceRow hkd i j hij a) i
          else 0) =
        ∑ a ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin (k + 1)),
          laplaceCoeff hkd i j hij a (compoundMatrix C) * C (laplaceRow hkd i j hij a) i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp [Fin.ext_iff]
    rw [herase]
    have hr1 : laplaceRow hkd i j hij ⟨1, by omega⟩ = i := by
      simp [laplaceRow]
    rw [hr1] at hid
    linarith

private noncomputable def lambdaMat {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun r i => ((linSysMat hkd i N)⁻¹ *ᵥ linSysRhs hk2 hkd i N) r

private lemma lambdaMat_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) :
    lambdaMat hk2 hkd 1 = 1 := by
  ext r i
  simp [lambdaMat, linSysMat_one hk2 hkd i, linSysRhs_one hk2 hkd i, Matrix.one_apply]

private lemma eq_lambdaMat_mul_diagonal {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (C : Matrix (Fin d) (Fin d) ℝ)
    (hL : ∀ i : Fin d, (linSysMat hkd i (compoundMatrix C)).det ≠ 0) :
    C = lambdaMat hk2 hkd (compoundMatrix C) * Matrix.diagonal (fun i => C i i) := by
  ext r i
  rw [Matrix.mul_diagonal]
  have hvec := linSysMat_mulVec_col hk2 hkd i C
  have hunit : IsUnit (linSysMat hkd i (compoundMatrix C)).det := isUnit_iff_ne_zero.mpr (hL i)
  have hsol : (fun s => C s i) =
      (linSysMat hkd i (compoundMatrix C))⁻¹ *ᵥ
        (C i i • linSysRhs hk2 hkd i (compoundMatrix C)) := by
    rw [← hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [Matrix.mulVec_smul] at hsol
  have hr := congrFun hsol r
  simp only [Pi.smul_apply, smul_eq_mul] at hr
  simp only [lambdaMat]
  linarith

private noncomputable def diagCompound {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Matrix (MinorIdx d k) (MinorIdx d k) ℝ :=
  (compoundMatrix (lambdaMat hk2 hkd N))⁻¹ * N

private lemma diagCompound_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) :
    diagCompound hk2 hkd 1 = 1 := by
  simp [diagCompound, lambdaMat_one hk2 hkd, compoundMatrix_one]

private noncomputable def pairMinorIdx {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (i : Fin d) (hi0 : i ≠ ⟨0, by omega⟩) : MinorIdx d k × MinorIdx d k :=
  let s := avoidSeq hkd ⟨0, by omega⟩ i (Ne.symm hi0)
  have hs := avoidSeq_spec hkd ⟨0, by omega⟩ i (Ne.symm hi0)
  let g0 : Fin k → Fin d := fun a =>
    if h : a.1 = 0 then ⟨0, by omega⟩ else s ⟨a.1 - 1, by omega⟩
  let gi : Fin k → Fin d := fun a =>
    if h : a.1 = 0 then i else s ⟨a.1 - 1, by omega⟩
  have hg0 : Function.Injective g0 := by
    intro a b hab
    dsimp only [g0] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab.symm (hs.2.1 _)
    · exact absurd hab (hs.2.1 _)
    · exact Fin.ext (by have := congrArg Fin.val (hs.1 hab); dsimp at this; omega)
  have hgi : Function.Injective gi := by
    intro a b hab
    dsimp only [gi] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab.symm (hs.2.2 _)
    · exact absurd hab (hs.2.2 _)
    · exact Fin.ext (by have := congrArg Fin.val (hs.1 hab); dsimp at this; omega)
  (minorIdxOfInj hg0, minorIdxOfInj hgi)

private lemma prod_pairMinorIdx {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (i : Fin d) (hi0 : i ≠ ⟨0, by omega⟩) (v : Fin d → ℝ) :
    (∏ m : Fin k, v ((pairMinorIdx hk2 hkd i hi0).2.1 m)) * v ⟨0, by omega⟩ =
      (∏ m : Fin k, v ((pairMinorIdx hk2 hkd i hi0).1.1 m)) * v i := by
  let s := avoidSeq hkd ⟨0, by omega⟩ i (Ne.symm hi0)
  have hs := avoidSeq_spec hkd ⟨0, by omega⟩ i (Ne.symm hi0)
  let g0 : Fin k → Fin d := fun a =>
    if h : a.1 = 0 then ⟨0, by omega⟩ else s ⟨a.1 - 1, by omega⟩
  let gi : Fin k → Fin d := fun a =>
    if h : a.1 = 0 then i else s ⟨a.1 - 1, by omega⟩
  have hg0 : Function.Injective g0 := by
    intro a b hab; dsimp only [g0] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab.symm (hs.2.1 _)
    · exact absurd hab (hs.2.1 _)
    · exact Fin.ext (by have := congrArg Fin.val (hs.1 hab); dsimp at this; omega)
  have hgi : Function.Injective gi := by
    intro a b hab; dsimp only [gi] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab.symm (hs.2.2 _)
    · exact absurd hab (hs.2.2 _)
    · exact Fin.ext (by have := congrArg Fin.val (hs.1 hab); dsimp at this; omega)
  have hp0 : ∏ m : Fin k, v ((pairMinorIdx hk2 hkd i hi0).1.1 m) = ∏ a : Fin k, v (g0 a) := by
    change ∏ m : Fin k, v ((minorIdxOfInj hg0).1 m) = ∏ a : Fin k, v (g0 a)
    rw [← Equiv.prod_comp (permOfInj hg0) (fun m => v ((minorIdxOfInj hg0).1 m))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := congrFun (minorIdxOfInj_comp_permOfInj hg0) a
    simpa [Function.comp_apply] using congrArg v this
  have hpi : ∏ m : Fin k, v ((pairMinorIdx hk2 hkd i hi0).2.1 m) = ∏ a : Fin k, v (gi a) := by
    change ∏ m : Fin k, v ((minorIdxOfInj hgi).1 m) = ∏ a : Fin k, v (gi a)
    rw [← Equiv.prod_comp (permOfInj hgi) (fun m => v ((minorIdxOfInj hgi).1 m))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := congrFun (minorIdxOfInj_comp_permOfInj hgi) a
    simpa [Function.comp_apply] using congrArg v this
  rw [hp0, hpi]
  have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
  have hrest :
      ∏ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), v (gi a) =
      ∏ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), v (g0 a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
    simp [gi, g0, ha0]
  rw [hrest]
  simp only [gi, g0, ↓reduceDIte]
  ring

private noncomputable def diagRatio {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) (i : Fin d) : ℝ :=
  if hi0 : i = ⟨0, by omega⟩ then 1
  else
    let p := pairMinorIdx hk2 hkd i hi0
    diagCompound hk2 hkd N p.2 p.2 / diagCompound hk2 hkd N p.1 p.1

private lemma diagRatio_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (i : Fin d) :
    diagRatio hk2 hkd 1 i = 1 := by
  unfold diagRatio
  split_ifs with h
  · rfl
  · simp [diagCompound_one hk2 hkd]

private def firstMinorIdx {d k : ℕ} (hkd : k ≤ d - 1) : MinorIdx d k :=
  ⟨fun m => ⟨m.1, by omega⟩, fun _ _ hab => hab⟩

private noncomputable def diagScalePow {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : ℝ :=
  diagCompound hk2 hkd N (firstMinorIdx hkd) (firstMinorIdx hkd) /
    ∏ m : Fin k, diagRatio hk2 hkd N ((firstMinorIdx hkd).1 m)

private lemma diagScalePow_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) :
    diagScalePow hk2 hkd 1 = 1 := by
  simp [diagScalePow, diagCompound_one hk2 hkd, diagRatio_one hk2 hkd]

private noncomputable def baseLift {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lambdaMat hk2 hkd N *
    Matrix.diagonal (fun i => diagRatio hk2 hkd N i * (diagScalePow hk2 hkd N) ^ ((1 : ℝ) / (k : ℝ)))

private lemma baseLift_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) :
    baseLift hk2 hkd 1 = 1 := by
  simp [baseLift, lambdaMat_one hk2 hkd, diagRatio_one hk2 hkd, diagScalePow_one hk2 hkd]

private def GoodCompound {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) : Prop :=
  (∀ i : Fin d, (linSysMat hkd i N).det ≠ 0) ∧
  (lambdaMat hk2 hkd N).det ≠ 0 ∧
  (∀ T : MinorIdx d k, 0 < diagCompound hk2 hkd N T T)

private lemma goodCompound_one {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) :
    GoodCompound hk2 hkd 1 := by
  refine ⟨fun i => ?_, ?_, fun T => ?_⟩
  · rw [linSysMat_one hk2 hkd i, Matrix.det_one]; exact one_ne_zero
  · rw [lambdaMat_one hk2 hkd, Matrix.det_one]; exact one_ne_zero
  · rw [diagCompound_one hk2 hkd, Matrix.one_apply_eq]; exact zero_lt_one

private lemma baseLift_det_ne_zero {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    {N : Matrix (MinorIdx d k) (MinorIdx d k) ℝ} (hN : GoodCompound hk2 hkd N) :
    (baseLift hk2 hkd N).det ≠ 0 := by
  have hratio_pos : ∀ i : Fin d, 0 < diagRatio hk2 hkd N i := by
    intro i
    unfold diagRatio
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos (hN.2.2 _) (hN.2.2 _)
  have hP_pos : 0 < diagScalePow hk2 hkd N := by
    unfold diagScalePow
    exact div_pos (hN.2.2 _) (Finset.prod_pos fun m _ => hratio_pos _)
  unfold baseLift
  rw [Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero hN.2.1 ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (hratio_pos i).ne' (Real.rpow_pos_of_pos hP_pos _).ne'

private lemma exists_sign_eq_baseLift {d k : ℕ} (hk_even : Even k) (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (C : Matrix (Fin d) (Fin d) ℝ) (hN : GoodCompound hk2 hkd (compoundMatrix C)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ C = σ • baseLift hk2 hkd (compoundMatrix C) := by
  set N := compoundMatrix C
  have hC_eq := eq_lambdaMat_mul_diagonal hk2 hkd C hN.1
  have hdiagC : compoundMatrix (Matrix.diagonal (fun i => C i i)) = diagCompound hk2 hkd N := by
    have hmul : compoundMatrix (lambdaMat hk2 hkd N) *
        compoundMatrix (Matrix.diagonal (fun i => C i i)) = N := by
      rw [← compoundMatrix_mul, ← hC_eq]
    have ⟨hdet, _⟩ := compoundMatrix_inv (k := k) hN.2.1
    have hunit : IsUnit (compoundMatrix (lambdaMat hk2 hkd N)).det := isUnit_iff_ne_zero.mpr hdet
    calc compoundMatrix (Matrix.diagonal (fun i => C i i))
        = (compoundMatrix (lambdaMat hk2 hkd N))⁻¹ *
            (compoundMatrix (lambdaMat hk2 hkd N) *
              compoundMatrix (Matrix.diagonal (fun i => C i i))) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      _ = diagCompound hk2 hkd N := by
          rw [hmul, diagCompound]
  have hprod : ∀ T : MinorIdx d k, ∏ m : Fin k, C (T.1 m) (T.1 m) = diagCompound hk2 hkd N T T := by
    intro T
    rw [← compoundMatrix_diagonal_diag (fun i => C i i) T, hdiagC]
  have hC0_ne : C ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hT := hprod (firstMinorIdx hkd)
    have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hp0 : ∏ m : Fin k, C ((firstMinorIdx hkd).1 m) ((firstMinorIdx hkd).1 m) = 0 := by
      refine Finset.prod_eq_zero h0_mem ?_
      simpa [firstMinorIdx] using h0
    linarith [hN.2.2 (firstMinorIdx hkd)]
  have hC_ratio : ∀ i : Fin d, C i i = diagRatio hk2 hkd N i * C ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro i
    unfold diagRatio
    split_ifs with hi0
    · subst hi0; simp
    · have hrel := prod_pairMinorIdx hk2 hkd i hi0 (fun r => C r r)
      rw [hprod, hprod] at hrel
      have hpos := hN.2.2 (pairMinorIdx hk2 hkd i hi0).1
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
      linarith
  have hratio_pos : ∀ i : Fin d, 0 < diagRatio hk2 hkd N i := by
    intro i
    unfold diagRatio
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos (hN.2.2 _) (hN.2.2 _)
  have hP_pos : 0 < diagScalePow hk2 hkd N := by
    unfold diagScalePow
    exact div_pos (hN.2.2 _) (Finset.prod_pos fun m _ => hratio_pos _)
  have hC0_pow : (C ⟨0, by omega⟩ ⟨0, by omega⟩) ^ k = diagScalePow hk2 hkd N := by
    have hT := hprod (firstMinorIdx hkd)
    have hrewrite :
        ∏ m : Fin k, C ((firstMinorIdx hkd).1 m) ((firstMinorIdx hkd).1 m) =
        (∏ m : Fin k, diagRatio hk2 hkd N ((firstMinorIdx hkd).1 m)) *
          (C ⟨0, by omega⟩ ⟨0, by omega⟩) ^ k := by
      calc ∏ m : Fin k, C ((firstMinorIdx hkd).1 m) ((firstMinorIdx hkd).1 m)
          = ∏ m : Fin k, (diagRatio hk2 hkd N ((firstMinorIdx hkd).1 m) *
              C ⟨0, by omega⟩ ⟨0, by omega⟩) :=
            Finset.prod_congr rfl fun m _ => hC_ratio _
        _ = (∏ m : Fin k, diagRatio hk2 hkd N ((firstMinorIdx hkd).1 m)) *
              (C ⟨0, by omega⟩ ⟨0, by omega⟩) ^ k := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrewrite] at hT
    unfold diagScalePow
    have hprod_pos : 0 < ∏ m : Fin k, diagRatio hk2 hkd N ((firstMinorIdx hkd).1 m) :=
      Finset.prod_pos fun m _ => hratio_pos _
    rw [eq_div_iff hprod_pos.ne']
    linarith
  set s : ℝ := (diagScalePow hk2 hkd N) ^ ((1 : ℝ) / (k : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hP_pos _
  have hs_pow : s ^ k = diagScalePow hk2 hkd N := by
    rw [← Real.rpow_natCast s k, ← Real.rpow_mul hP_pos.le]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hk_ne, Real.rpow_one]
  have habs_eq : |C ⟨0, by omega⟩ ⟨0, by omega⟩| = s := by
    have hpow_abs : |C ⟨0, by omega⟩ ⟨0, by omega⟩| ^ k = s ^ k := by
      rw [hk_even.pow_abs, hC0_pow, hs_pow]
    exact (pow_left_inj₀ (abs_nonneg _) hs_pos.le (by omega : k ≠ 0)).mp hpow_abs
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ C ⟨0, by omega⟩ ⟨0, by omega⟩ = σ * s := by
    rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨σ, hσ, hC0_eq⟩ := hsign
  refine ⟨σ, hσ, ?_⟩
  rw [hC_eq]
  ext r i
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, baseLift]
  rw [hC_ratio i, hC0_eq]
  ring

/-! ### Section 3: Smoothness of Matrix Maps and Local Invertible Sign-Lift `G` on an Open Cube -/

private lemma contDiffOn_finset_prod {ι β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {U : Set β} (s : Finset ι) {f : ι → β → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)) (s := U))
  | @insert a t ha ih =>
      have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_matrix_det {α β : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {A : β → Matrix α α ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  have hfun : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, A x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_finset_prod Finset.univ fun i _ => hA (σ i) i

private lemma contDiffOn_matrix_mul {α β γ δ : Type*} [Fintype β]
    [NormedAddCommGroup δ] [NormedSpace ℝ δ] {U : Set δ}
    {A : δ → Matrix α β ℝ} {B : δ → Matrix β γ ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) U) :
    ∀ i j, ContDiffOn ℝ ∞ (fun x => (A x * B x) i j) U := by
  intro i j
  have hfun : (fun x => (A x * B x) i j) = fun x => ∑ r : β, A x i r * B x r j := by
    ext x; simp [Matrix.mul_apply]
  rw [hfun]
  exact ContDiffOn.sum fun r _ => (hA i r).mul (hB r j)

private lemma contDiffOn_matrix_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {A : β → Matrix α α ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hdet : ∀ x ∈ U, (A x).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) U := by
  intro i j
  have hfun : (fun x => (A x)⁻¹ i j) = fun x => ((A x).det)⁻¹ * (A x).adjugate i j := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  refine (contDiffOn_matrix_det hA).inv hdet |>.mul ?_
  have hadj : (fun x => (A x).adjugate i j) =
      fun x => ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    exact Matrix.adjugate_apply (A x) i j
  rw [hadj]
  refine contDiffOn_matrix_det fun r s => ?_
  by_cases hr : r = j
  · subst hr
    have hconst : (fun x => (A x).updateRow r (Pi.single i (1 : ℝ)) r s) =
        fun _ => Pi.single (M := fun _ => ℝ) i (1 : ℝ) s := by
      ext x; simp [Matrix.updateRow_self]
    rw [hconst]
    exact contDiffOn_const
  · have hsame : (fun x => (A x).updateRow j (Pi.single i (1 : ℝ)) r s) = fun x => A x r s := by
      ext x; simp [Matrix.updateRow_ne hr]
    rw [hsame]
    exact hA r s

private lemma contDiffOn_compoundMatrix {d k : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {A : β → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ r i, ContDiffOn ℝ ∞ (fun x => A x r i) U) :
    ∀ I J : MinorIdx d k, ContDiffOn ℝ ∞ (fun x => compoundMatrix (A x) I J) U := by
  intro I J
  exact contDiffOn_matrix_det fun a b => hA (I.1 a) (J.1 b)

private lemma contDiffOn_linSysMat {d k : ℕ} (hkd : k ≤ d - 1) {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {N : β → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hN : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) U) (i : Fin d) :
    ∀ j r, ContDiffOn ℝ ∞ (fun x => linSysMat hkd i (N x) j r) U := by
  intro j r
  unfold linSysMat
  by_cases hij : i = j
  · simp only [hij, ↓reduceDIte]
    exact contDiffOn_const
  · simp only [hij, ↓reduceDIte]
    refine ContDiffOn.sum fun a _ => ?_
    by_cases hcond : a.1 ≠ 1 ∧ laplaceRow hkd i j hij a = r
    · simp_rw [if_pos hcond, laplaceCoeff]
      exact contDiffOn_const.mul (hN _ _)
    · simp_rw [if_neg hcond]
      exact contDiffOn_const

private lemma contDiffOn_linSysRhs {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {N : β → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hN : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) U) (i : Fin d) :
    ∀ j, ContDiffOn ℝ ∞ (fun x => linSysRhs hk2 hkd i (N x) j) U := by
  intro j
  unfold linSysRhs
  by_cases hij : i = j
  · simp only [hij, ↓reduceDIte]; exact contDiffOn_const
  · simp only [hij, ↓reduceDIte, laplaceCoeff]
    exact (contDiffOn_const.mul (hN _ _)).neg

private lemma contDiffOn_lambdaMat {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {N : β → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hN : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) U)
    (hL : ∀ x ∈ U, ∀ i : Fin d, (linSysMat hkd i (N x)).det ≠ 0) :
    ∀ r i, ContDiffOn ℝ ∞ (fun x => lambdaMat hk2 hkd (N x) r i) U := by
  intro r i
  have hfun : (fun x => lambdaMat hk2 hkd (N x) r i) =
      fun x => ∑ s : Fin d, (linSysMat hkd i (N x))⁻¹ r s * linSysRhs hk2 hkd i (N x) s := by
    ext x; simp [lambdaMat, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine ContDiffOn.sum fun s _ => ?_
  exact (contDiffOn_matrix_inv (contDiffOn_linSysMat hkd hN i) (fun x hx => hL x hx i) r s).mul
    (contDiffOn_linSysRhs hk2 hkd hN i s)

private lemma contDiffOn_diagCompound {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {N : β → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hN : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) U)
    (hL : ∀ x ∈ U, ∀ i : Fin d, (linSysMat hkd i (N x)).det ≠ 0)
    (hLam : ∀ x ∈ U, (lambdaMat hk2 hkd (N x)).det ≠ 0) :
    ∀ I J, ContDiffOn ℝ ∞ (fun x => diagCompound hk2 hkd (N x) I J) U := by
  have hLamC := contDiffOn_lambdaMat hk2 hkd hN hL
  have hCompC := contDiffOn_compoundMatrix (k := k) hLamC
  have hCompDet : ∀ x ∈ U, (compoundMatrix (k := k) (lambdaMat hk2 hkd (N x))).det ≠ 0 :=
    fun x hx => (compoundMatrix_inv (k := k) (hLam x hx)).1
  exact contDiffOn_matrix_mul (contDiffOn_matrix_inv hCompC hCompDet) hN

private lemma contDiffOn_baseLift {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {U : Set β}
    {N : β → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hN : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) U)
    (hGood : ∀ x ∈ U, GoodCompound hk2 hkd (N x)) :
    ∀ r i, ContDiffOn ℝ ∞ (fun x => baseLift hk2 hkd (N x) r i) U := by
  have hL : ∀ x ∈ U, ∀ i : Fin d, (linSysMat hkd i (N x)).det ≠ 0 := fun x hx => (hGood x hx).1
  have hLam : ∀ x ∈ U, (lambdaMat hk2 hkd (N x)).det ≠ 0 := fun x hx => (hGood x hx).2.1
  have hLamC := contDiffOn_lambdaMat hk2 hkd hN hL
  have hDC := contDiffOn_diagCompound hk2 hkd hN hL hLam
  have hRatioC : ∀ i : Fin d, ContDiffOn ℝ ∞ (fun x => diagRatio hk2 hkd (N x) i) U := by
    intro i
    unfold diagRatio
    by_cases hi0 : i = ⟨0, by omega⟩
    · simp only [hi0, ↓reduceDIte]; exact contDiffOn_const
    · simp only [hi0, ↓reduceDIte]
      exact (hDC _ _).div (hDC _ _) (fun x hx => ((hGood x hx).2.2 _).ne')
  have hRatioPos : ∀ x ∈ U, ∀ i : Fin d, 0 < diagRatio hk2 hkd (N x) i := by
    intro x hx i
    unfold diagRatio
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos ((hGood x hx).2.2 _) ((hGood x hx).2.2 _)
  have hPC : ContDiffOn ℝ ∞ (fun x => diagScalePow hk2 hkd (N x)) U := by
    unfold diagScalePow
    refine (hDC _ _).div (contDiffOn_finset_prod Finset.univ fun m _ => hRatioC _) ?_
    intro x hx
    exact (Finset.prod_pos fun m _ => hRatioPos x hx _).ne'
  have hPPos : ∀ x ∈ U, 0 < diagScalePow hk2 hkd (N x) := by
    intro x hx
    unfold diagScalePow
    exact div_pos ((hGood x hx).2.2 _) (Finset.prod_pos fun m _ => hRatioPos x hx _)
  have hPowC : ContDiffOn ℝ ∞ (fun x => (diagScalePow hk2 hkd (N x)) ^ ((1 : ℝ) / (k : ℝ))) U := by
    have hcongr : Set.EqOn
        (fun x => (diagScalePow hk2 hkd (N x)) ^ ((1 : ℝ) / (k : ℝ)))
        (fun x => Real.exp (Real.log (diagScalePow hk2 hkd (N x)) * ((1 : ℝ) / (k : ℝ)))) U := by
      intro x hx
      exact Real.rpow_def_of_pos (hPPos x hx) _
    exact ((hPC.log (fun x hx => (hPPos x hx).ne')).mul contDiffOn_const).exp.congr hcongr
  intro r i
  have hfun : (fun x => baseLift hk2 hkd (N x) r i) =
      fun x => lambdaMat hk2 hkd (N x) r i *
        (diagRatio hk2 hkd (N x) i * (diagScalePow hk2 hkd (N x)) ^ ((1 : ℝ) / (k : ℝ))) := by
    ext x
    simp [baseLift, Matrix.mul_diagonal]
  rw [hfun]
  exact (hLamC r i).mul ((hRatioC i).mul hPowC)

private def openCube {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun m => Set.Ioo (a m) (b m)

private lemma isOpen_openCube {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openCube a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private lemma exists_good_openCube {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {M : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hM_smooth : ∀ I J, ContDiffOn ℝ ∞ (fun x => M x I J) Ω)
    (hM_det : ∀ x ∈ Ω, (M x).det ≠ 0)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧
      let Q := openCube (fun m => x₀ m - δ) (fun m => x₀ m + δ)
      Q ⊆ Ω ∧
      (∀ x ∈ Q, ∀ y ∈ Q, GoodCompound hk2 hkd ((M x)⁻¹ * M y)) := by
  let Np : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ :=
    fun p => (M p.1)⁻¹ * M p.2
  have hM1 : ∀ I J, ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => M p.1 I J) (Ω ×ˢ Ω) :=
    fun I J => (hM_smooth I J).comp contDiffOn_fst (fun _ hp => hp.1)
  have hM2 : ∀ I J, ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => M p.2 I J) (Ω ×ˢ Ω) :=
    fun I J => (hM_smooth I J).comp contDiffOn_snd (fun _ hp => hp.2)
  have hNp_smooth : ∀ I J, ContDiffOn ℝ ∞ (fun p => Np p I J) (Ω ×ˢ Ω) :=
    contDiffOn_matrix_mul (contDiffOn_matrix_inv hM1 (fun p hp => hM_det p.1 hp.1)) hM2
  have hNp_diag : Np (x₀, x₀) = 1 :=
    Matrix.nonsing_inv_mul (M x₀) (isUnit_iff_ne_zero.mpr (hM_det x₀ hx₀))
  have hGood0 : GoodCompound hk2 hkd (Np (x₀, x₀)) := by
    rw [hNp_diag]; exact goodCompound_one hk2 hkd
  -- Step 1: open neighborhood `V1 ⊆ Ω ×ˢ Ω` where all `(linSysMat hkd i (Np p)).det ≠ 0`
  have hV1 : ∀ᶠ p in nhds (x₀, x₀), p ∈ Ω ×ˢ Ω ∧ ∀ i : Fin d, (linSysMat hkd i (Np p)).det ≠ 0 := by
    have hmem : Ω ×ˢ Ω ∈ nhds (x₀, x₀) := (hΩ.prod hΩ).mem_nhds ⟨hx₀, hx₀⟩
    refine Filter.Eventually.and hmem ?_
    rw [Filter.eventually_all]
    intro i
    have hcont : ContinuousAt (fun p => (linSysMat hkd i (Np p)).det) (x₀, x₀) :=
      (contDiffOn_matrix_det (contDiffOn_linSysMat hkd hNp_smooth i)).continuousOn.continuousAt hmem
    exact hcont.eventually_ne (hGood0.1 i)
  obtain ⟨U1, hU1_sub, hU1_open, hU1_mem⟩ := eventually_nhds_iff.mp hV1
  -- Step 2: on `U1`, `lambdaMat` is smooth, so `(lambdaMat (Np p)).det ≠ 0` on an open `U2 ⊆ U1`
  have hNp_U1 : ∀ I J, ContDiffOn ℝ ∞ (fun p => Np p I J) U1 :=
    fun I J => (hNp_smooth I J).mono (fun p hp => (hU1_sub p hp).1)
  have hV2 : ∀ᶠ p in nhds (x₀, x₀), p ∈ U1 ∧ (lambdaMat hk2 hkd (Np p)).det ≠ 0 := by
    have hmem1 : U1 ∈ nhds (x₀, x₀) := hU1_open.mem_nhds hU1_mem
    refine Filter.Eventually.and hmem1 ?_
    have hcont : ContinuousAt (fun p => (lambdaMat hk2 hkd (Np p)).det) (x₀, x₀) :=
      (contDiffOn_matrix_det (contDiffOn_lambdaMat hk2 hkd hNp_U1
        (fun p hp => (hU1_sub p hp).2))).continuousOn.continuousAt hmem1
    exact hcont.eventually_ne hGood0.2.1
  obtain ⟨U2, hU2_sub, hU2_open, hU2_mem⟩ := eventually_nhds_iff.mp hV2
  -- Step 3: on `U2`, `diagCompound` is smooth, so all `0 < diagCompound (Np p) T T` on `U3 ⊆ U2`
  have hNp_U2 : ∀ I J, ContDiffOn ℝ ∞ (fun p => Np p I J) U2 :=
    fun I J => (hNp_U1 I J).mono (fun p hp => (hU2_sub p hp).1)
  have hV3 : ∀ᶠ p in nhds (x₀, x₀), p ∈ U2 ∧ ∀ T : MinorIdx d k, 0 < diagCompound hk2 hkd (Np p) T T := by
    have hmem2 : U2 ∈ nhds (x₀, x₀) := hU2_open.mem_nhds hU2_mem
    refine Filter.Eventually.and hmem2 ?_
    rw [Filter.eventually_all]
    intro T
    have hcont : ContinuousAt (fun p => diagCompound hk2 hkd (Np p) T T) (x₀, x₀) :=
      (contDiffOn_diagCompound hk2 hkd hNp_U2
        (fun p hp => (hU1_sub p (hU2_sub p hp).1).2)
        (fun p hp => (hU2_sub p hp).2) T T).continuousOn.continuousAt hmem2
    exact hcont.eventually (Ioi_mem_nhds (hGood0.2.2 T))
  obtain ⟨U3, hU3_sub, hU3_open, hU3_mem⟩ := eventually_nhds_iff.mp hV3
  -- Extract a metric ball `B(x₀, δ) ×ˢ B(x₀, δ) ⊆ U3` (for `Fin d → ℝ`, ball IS openCube!)
  rw [Metric.isOpen_iff] at hU3_open
  obtain ⟨δ, hδ, hball⟩ := hU3_open (x₀, x₀) hU3_mem
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro x hx
    have hxp : (x, x) ∈ Metric.ball (x₀, x₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_self, dist_pi_lt_iff hδ]
      intro m
      have hm := hx m (Set.mem_univ m)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    exact (hU1_sub (x, x) (hU2_sub (x, x) (hU3_sub (x, x) (hball hxp)).1).1).1.1
  · intro x hx y hy
    have hxy : (x, y) ∈ Metric.ball (x₀, x₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
      refine ⟨fun m => ?_, fun m => ?_⟩
      · have hm := hx m (Set.mem_univ m)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have hm := hy m (Set.mem_univ m)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h3 := hU3_sub (x, y) (hball hxy)
    have h2 := hU2_sub (x, y) h3.1
    have h1 := hU1_sub (x, y) h2.1
    exact ⟨h1.2, h2.2, h3.2⟩

/-! ### Section 4: Analytical Toolbox — Parametric Integrals, Fundamental Lemma, 1D IBP & Du Bois–Reymond -/

private lemma exists_ball_contDiffOn_Icc {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} (hU : IsOpen U) {K : H × ℝ → E}
    (hK : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ K (x, t))
    {x₀ : H} (hx₀ : x₀ ∈ U) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧
      ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (0 : ℝ) 1 ⊆ V ∧
        ContDiffOn ℝ (m : ℕ) K (Metric.ball x₀ (2 * r) ×ˢ V) := by
  have hAt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ δ > 0, Metric.ball x₀ δ ⊆ U ∧
        ContDiffOn ℝ (m : ℕ) K (Metric.ball x₀ δ ×ˢ Metric.ball t δ) := by
    intro t ht
    obtain ⟨W, hW_mem, hW_cd⟩ := (hK x₀ hx₀ t ht).contDiffOn (m := (m : ℕ))
      (WithTop.coe_le_coe.mpr le_top)
      (fun h => absurd (WithTop.coe_eq_coe.mp h) (ENat.natCast_ne_top m))
    have hW' : W ∩ (U ×ˢ Set.univ) ∈ nhds (x₀, t) :=
      Filter.inter_mem hW_mem ((hU.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩)
    rw [Metric.mem_nhds_iff] at hW'
    obtain ⟨δ, hδ, hball⟩ := hW'
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro x hx
      have hmem : (x, t) ∈ Metric.ball (x₀, t) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact Metric.mem_ball.mp hx
      exact (hball hmem).2.1
    · refine hW_cd.mono fun p hp => ?_
      have hmem : p ∈ Metric.ball (x₀, t) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩
      exact (hball hmem).1
  choose δ hδ_pos hδ_sub hδ_cd using hAt
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1}, Metric.ball t.1 (δ t.1 t.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
  obtain ⟨S, hScov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1} => Metric.ball t.1 (δ t.1 t.2))
    (fun t => Metric.isOpen_ball) hcov
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := hScov h0
    simp [hemp] at this
  let δmin : ℝ := S.inf' hS_ne (fun t => δ t.1 t.2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hS_ne).mpr fun t _ => hδ_pos t.1 t.2
  refine ⟨δmin / 3, by linarith, ?_, ⋃ t ∈ S, Metric.ball t.1 (δ t.1 t.2),
    isOpen_biUnion fun t _ => Metric.isOpen_ball, hScov, ?_⟩
  · intro x hx
    obtain ⟨t0, ht0⟩ := hS_ne
    have hle : δmin ≤ δ t0.1 t0.2 := Finset.inf'_le _ ht0
    apply hδ_sub t0.1 t0.2
    rw [Metric.mem_ball]
    have hx' : dist x x₀ ≤ δmin / 3 := Metric.mem_closedBall.mp hx
    linarith
  · intro p hp
    rcases Set.mem_iUnion₂.mp hp.2 with ⟨t, htS, hpt⟩
    have hle : δmin ≤ δ t.1 t.2 := Finset.inf'_le _ htS
    have hp1 : p.1 ∈ Metric.ball x₀ (δ t.1 t.2) := by
      have : dist p.1 x₀ < 2 * (δmin / 3) := Metric.mem_ball.mp hp.1
      rw [Metric.mem_ball]; linarith
    have hopen : IsOpen (Metric.ball x₀ (δ t.1 t.2) ×ˢ Metric.ball t.1 (δ t.1 t.2)) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    exact ((hδ_cd t.1 t.2).contDiffAt (hopen.mem_nhds ⟨hp1, hpt⟩)).contDiffWithinAt

private lemma contDiffOn_integral_Icc_nat {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {U : Set H} (hU : IsOpen U) :
    ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {K : H × ℝ → E}
      (_hK : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ K (x, t)),
      ContDiffOn ℝ (n : ℕ) (fun x => ∫ t in Set.Icc (0 : ℝ) 1, K (x, t)) U
  | 0, E, _, _, _, K, hK => by
      rw [Nat.cast_zero, contDiffOn_zero]
      intro x₀ hx₀
      obtain ⟨r, hr, _, V, _, hIcc_V, hK_cd⟩ := exists_ball_contDiffOn_Icc hU hK hx₀ 0
      have hK_cont : ContinuousOn K (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine hK_cd.continuousOn.mono fun p hp => ⟨?_, hIcc_V hp.2⟩
        rw [Metric.mem_ball]
        linarith [Metric.mem_closedBall.mp hp.1]
      have hcomp : IsCompact (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1) :=
        (isCompact_closedBall x₀ r).prod isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK_cont
      have hcont_ball : ContinuousOn (fun x => ∫ t in Set.Icc (0 : ℝ) 1, K (x, t))
          (Metric.ball x₀ r) := by
        refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
        · intro x hx
          have hcx : ContinuousOn (fun t => K (x, t)) (Set.Icc (0 : ℝ) 1) :=
            hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
              (fun t ht => ⟨Metric.ball_subset_closedBall hx, ht⟩)
          exact hcx.aestronglyMeasurable measurableSet_Icc
        · intro x hx
          refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
          exact hM (x, t) ⟨Metric.ball_subset_closedBall hx, ht⟩
        · exact integrableOn_const (by simp)
        · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
          exact hK_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x hx => ⟨Metric.ball_subset_closedBall hx, ht⟩)
      exact (hcont_ball.continuousAt (Metric.ball_mem_nhds x₀ hr)).continuousWithinAt
  | n + 1, E, _, _, _, K, hK => by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      let K' : H × ℝ → (H →L[ℝ] E) := fun p => (fderiv ℝ K p).comp (ContinuousLinearMap.inl ℝ H ℝ)
      have hK'_cd : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ K' (x, t) := by
        intro x hx t ht
        have hf : ContDiffAt ℝ ∞ (fderiv ℝ K) (x, t) := (hK x hx t ht).fderiv_right (by simp)
        have hcomp : ContDiffAt ℝ ∞ (fun L : (H × ℝ) →L[ℝ] E =>
            L.comp (ContinuousLinearMap.inl ℝ H ℝ)) (fderiv ℝ K (x, t)) :=
          ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)).contDiff.contDiffAt
        exact hcomp.comp (x, t) hf
      have hderiv : ∀ x₀ ∈ U, HasFDerivAt (fun x => ∫ t in Set.Icc (0 : ℝ) 1, K (x, t))
          (∫ t in Set.Icc (0 : ℝ) 1, K' (x₀, t)) x₀ := by
        intro x₀ hx₀
        obtain ⟨r, hr, _, V, hV_open, hIcc_V, hK_cd⟩ := exists_ball_contDiffOn_Icc hU hK hx₀ 1
        have hK'_cont : ContinuousOn K' (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1) := by
          have hf_cont : ContinuousOn (fderiv ℝ K) (Metric.ball x₀ (2 * r) ×ˢ V) :=
            hK_cd.continuousOn_fderiv_of_isOpen (Metric.isOpen_ball.prod hV_open) le_rfl
          refine ContinuousOn.comp
            ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip
              (ContinuousLinearMap.inl ℝ H ℝ)).continuous.continuousOn
            (hf_cont.mono ?_) (Set.mapsTo_univ _ _)
          exact fun p hp => ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hp.1],
            hIcc_V hp.2⟩
        have hcomp : IsCompact (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall x₀ r).prod isCompact_Icc
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK'_cont
        have hK_cont : ContinuousOn K (Metric.closedBall x₀ r ×ˢ Set.Icc (0 : ℝ) 1) :=
          hK_cd.continuousOn.mono fun p hp =>
            ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hp.1], hIcc_V hp.2⟩
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          (F := fun x t => K (x, t)) (F' := fun x t => K' (x, t))
          (s := Metric.ball x₀ r) (bound := fun _ => M)
          (Metric.ball_mem_nhds x₀ hr) ?_ ?_ ?_ ?_ ?_ ?_
        · refine Filter.Eventually.mono (Metric.ball_mem_nhds x₀ hr) fun x hx => ?_
          exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Metric.ball_subset_closedBall hx, ht⟩)).aestronglyMeasurable measurableSet_Icc
        · exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Metric.mem_closedBall_self hr.le, ht⟩)).integrableOn_Icc
        · exact (hK'_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Metric.mem_closedBall_self hr.le, ht⟩)).aestronglyMeasurable measurableSet_Icc
        · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => ?_
          exact hM (x, t) ⟨Metric.ball_subset_closedBall hx, ht⟩
        · exact integrableOn_const (by simp)
        · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => ?_
          have hmem : (x, t) ∈ Metric.ball x₀ (2 * r) ×ˢ V :=
            ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_ball.mp hx], hIcc_V ht⟩
          have hdK : HasFDerivAt K (fderiv ℝ K (x, t)) (x, t) :=
            ((hK_cd.contDiffAt ((Metric.isOpen_ball.prod hV_open).mem_nhds hmem)).differentiableAt
              (by simp)).hasFDerivAt
          have hpair : HasFDerivAt (fun y : H => (y, t)) (ContinuousLinearMap.inl ℝ H ℝ) x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
          exact hdK.comp x hpair
      refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro htop
        exfalso
        exact WithTop.coe_ne_top htop
      · have ih := contDiffOn_integral_Icc_nat hU n hK'_cd
        exact ih.congr fun x hx => (hderiv x hx).fderiv

private lemma contDiffOn_integral_Icc {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set H} (hU : IsOpen U) {K : H × ℝ → E}
    (hK : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ K (x, t)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in Set.Icc (0 : ℝ) 1, K (x, t)) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_integral_Icc_nat hU n hK

/-! ### Fundamental Lemma of Calculus of Variations on `ι → ℝ` via Product Bumps -/

private noncomputable def bump1D (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r / 2, r, by linarith, by linarith⟩

private noncomputable def prodBump {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r)
    (x : ι → ℝ) : ℝ :=
  ∏ i : ι, (bump1D r hr).normed volume (x i)

private lemma contDiff_prodBump {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (prodBump (ι := ι) r hr) := by
  have h : ContDiffOn ℝ ∞ (prodBump (ι := ι) r hr) Set.univ := by
    refine contDiffOn_finset_prod Finset.univ fun i _ => ?_
    exact ((bump1D r hr).contDiff_normed (n := ⊤)).contDiffOn.comp
      (contDiff_apply ℝ ℝ i).contDiffOn (Set.mapsTo_univ _ _)
  exact contDiffOn_univ.mp h

private lemma prodBump_nonneg {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r) (x : ι → ℝ) :
    0 ≤ prodBump r hr x :=
  Finset.prod_nonneg fun i _ => (bump1D r hr).nonneg_normed (x i)

private lemma prodBump_eq_zero_of_norm_ge {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r)
    {x : ι → ℝ} (hx : r ≤ ‖x‖) : prodBump r hr x = 0 := by
  have hex : ∃ i : ι, r ≤ |x i| := by
    by_contra hall
    push Not at hall
    have hlt : ‖x‖ < r := by
      rw [pi_norm_lt_iff hr]
      intro i
      simpa [Real.norm_eq_abs] using hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_contra hne
  have hmem : x i ∈ Function.support ((bump1D r hr).normed volume) := hne
  rw [(bump1D r hr).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  change |x i| < r at hmem
  linarith

private lemma hasCompactSupport_prodBump {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (prodBump (ι := ι) r hr) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ι → ℝ) r) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  exact hx (prodBump_eq_zero_of_norm_ge r hr (le_of_not_ge hgt))

private lemma integral_prodBump {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r) :
    ∫ x : ι → ℝ, prodBump r hr x = 1 := by
  unfold prodBump
  change ∫ x : ι → ℝ, (∏ i : ι, (bump1D r hr).normed volume (x i)) ∂(Measure.pi fun _ => volume) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [(bump1D r hr).integral_normed]

private lemma ae_eq_zero_of_integral_mul_smooth_eq_zero {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {h : (ι → ℝ) → ℝ} (hh : IntegrableOn h U volume)
    (horth : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, h x * φ x = 0) :
    h =ᵐ[volume.restrict U] 0 := by
  -- Step 1: `∫ x in K, h x = 0` for every compact `K ⊆ U`
  have hcompact : ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U → ∫ x in K, h x = 0 := by
    intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
    let r : ℕ → ℝ := fun n => min (δ / 4) (1 / ((n : ℝ) + 1))
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n => lt_min (by linarith) (by positivity)
    let Kn : ℕ → Set (ι → ℝ) := fun n => {x | Metric.infDist x K ≤ r n}
    have hKn_closed : ∀ n : ℕ, IsClosed (Kn n) := fun n =>
      isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    have hKn_comp : ∀ n : ℕ, IsCompact (Kn n) := by
      intro n
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
      have hbd : Bornology.IsBounded (Kn n) := by
        refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := R + r n + 1)).subset ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hlt : Metric.infDist x K < r n + 1 := lt_of_le_of_lt hx (by linarith)
        obtain ⟨y, hyK, hyx⟩ := (Metric.infDist_lt_iff hKne).mp hlt
        have hyR : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hyK)
        have htri := dist_triangle x y 0
        rw [dist_zero_right] at htri
        linarith
      exact Metric.isCompact_of_isClosed_isBounded (hKn_closed n) hbd
    let χ : ℕ → (ι → ℝ) → ℝ := fun n =>
      convolution (prodBump (r n) (hr_pos n)) ((Kn n).indicator (fun _ => (1 : ℝ)))
        (ContinuousLinearMap.lsmul ℝ ℝ) volume
    have hχ_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n =>
      (hasCompactSupport_prodBump (r n) (hr_pos n)).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_prodBump (r n) (hr_pos n))
        ((integrableOn_const (hKn_comp n).measure_lt_top.ne).integrable_indicator
          (hKn_comp n).measurableSet).locallyIntegrable
    let Sn : ℕ → Set (ι → ℝ) := fun n => {x | Metric.infDist x K ≤ 2 * r n}
    have hSn_closed : ∀ n : ℕ, IsClosed (Sn n) := fun n =>
      isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    have hχ_supp : ∀ n : ℕ, tsupport (χ n) ⊆ Sn n := by
      intro n
      refine closure_minimal ?_ (hSn_closed n)
      intro x hx
      by_contra hnot
      apply hx
      change ∫ y : ι → ℝ, prodBump (r n) (hr_pos n) y * (Kn n).indicator (fun _ => (1 : ℝ)) (x - y) = 0
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : r n ≤ ‖y‖
      · simp [prodBump_eq_zero_of_norm_ge (r n) (hr_pos n) hy]
      · push Not at hy
        have hnotKn : x - y ∉ Kn n := by
          intro hmem
          apply hnot
          have h1 : Metric.infDist (x - y) K ≤ r n := hmem
          have h2 : dist x (x - y) = ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel]
          have htri := Metric.infDist_le_infDist_add_dist (s := K) (x := x) (y := x - y)
          change Metric.infDist x K ≤ 2 * r n
          linarith
        simp [Set.indicator_of_notMem hnotKn]
    have hχ_sub : ∀ n : ℕ, tsupport (χ n) ⊆ U := by
      intro n x hx
      apply hthick
      rw [Metric.mem_thickening_iff_infDist_lt hKne]
      have h1 : Metric.infDist x K ≤ 2 * r n := hχ_supp n hx
      have h2 : r n ≤ δ / 4 := min_le_left _ _
      linarith
    have hχ_cs : ∀ n : ℕ, HasCompactSupport (χ n) := by
      intro n
      refine HasCompactSupport.of_support_subset_isCompact ?_ (subset_tsupport (χ n) |>.trans (hχ_supp n))
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
      have hbd : Bornology.IsBounded (Sn n) := by
        refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := R + 2 * r n + 1)).subset ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hlt : Metric.infDist x K < 2 * r n + 1 := lt_of_le_of_lt hx (by linarith)
        obtain ⟨y, hyK, hyx⟩ := (Metric.infDist_lt_iff hKne).mp hlt
        have hyR : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hyK)
        have htri := dist_triangle x y 0
        rw [dist_zero_right] at htri
        linarith
      exact Metric.isCompact_of_isClosed_isBounded (hSn_closed n) hbd
    have hχ_bounds : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := by
      intro n x
      have hint_b : Integrable (prodBump (r n) (hr_pos n)) (volume : Measure (ι → ℝ)) :=
        (contDiff_prodBump (r n) (hr_pos n)).continuous.integrable_of_hasCompactSupport
          (μ := (volume : Measure (ι → ℝ))) (hasCompactSupport_prodBump (r n) (hr_pos n))
      have hmeas_ind : AEStronglyMeasurable (fun y => (Kn n).indicator (fun _ => (1 : ℝ)) (x - y)) volume :=
        ((measurable_const.indicator (hKn_comp n).measurableSet).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      have hint_prod : Integrable (fun y => prodBump (r n) (hr_pos n) y *
          (Kn n).indicator (fun _ => (1 : ℝ)) (x - y)) volume := by
        refine hint_b.mono' (hint_b.aestronglyMeasurable.mul hmeas_ind)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodBump_nonneg (r n) (hr_pos n) y)]
        have hind : |(Kn n).indicator (fun _ => (1 : ℝ)) (x - y)| ≤ 1 := by
          by_cases hm : x - y ∈ Kn n <;> simp [hm]
        calc prodBump (r n) (hr_pos n) y * |(Kn n).indicator (fun _ => (1 : ℝ)) (x - y)|
            ≤ prodBump (r n) (hr_pos n) y * 1 :=
              mul_le_mul_of_nonneg_left hind (prodBump_nonneg (r n) (hr_pos n) y)
          _ = prodBump (r n) (hr_pos n) y := mul_one _
      constructor
      · exact integral_nonneg fun y => mul_nonneg (prodBump_nonneg _ _ _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      · calc χ n x ≤ ∫ y : ι → ℝ, prodBump (r n) (hr_pos n) y := by
              refine integral_mono hint_prod hint_b fun y => ?_
              by_cases hm : x - y ∈ Kn n
              · simp [hm]
              · simp [hm, prodBump_nonneg]
          _ = 1 := integral_prodBump (r n) (hr_pos n)
    have hχ_tendsto : ∀ x : ι → ℝ,
        Filter.Tendsto (fun n => χ n x) Filter.atTop (nhds (K.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
        refine tendsto_const_nhds.congr fun n => ?_
        symm
        calc χ n x = ∫ y : ι → ℝ, prodBump (r n) (hr_pos n) y *
                (Kn n).indicator (fun _ => (1 : ℝ)) (x - y) := rfl
          _ = ∫ y : ι → ℝ, prodBump (r n) (hr_pos n) y := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
              dsimp only
              by_cases hy : r n ≤ ‖y‖
              · rw [prodBump_eq_zero_of_norm_ge (r n) (hr_pos n) hy, zero_mul]
              · push Not at hy
                have hmem : x - y ∈ Kn n := by
                  have hle : Metric.infDist (x - y) K ≤ dist (x - y) x :=
                    Metric.infDist_le_dist_of_mem hx
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hle
                  exact hle.trans hy.le
                simp [Set.indicator_of_mem hmem]
          _ = 1 := integral_prodBump (r n) (hr_pos n)
      · simp only [Set.indicator_of_notMem hx]
        have hdist_pos : 0 < Metric.infDist x K :=
          (hK.isClosed.notMem_iff_infDist_pos hKne).mp hx
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / Metric.infDist x K)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        symm
        by_contra hne
        have hle1 : Metric.infDist x K ≤ 2 * r n := hχ_supp n (subset_tsupport _ hne)
        have hle2 : r n ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
        have hn1 : (2 : ℝ) / Metric.infDist x K < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hlt : 2 * (1 / ((n : ℝ) + 1)) < Metric.infDist x K := by
          rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have := (div_lt_iff₀ hdist_pos).mp hn1
          linarith
        linarith
    have hlim : Filter.Tendsto (fun n => ∫ x in U, h x * χ n x) Filter.atTop
        (nhds (∫ x in U, h x * K.indicator (fun _ => (1 : ℝ)) x)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) ?_ hh.norm ?_ ?_
      · intro n
        exact hh.aestronglyMeasurable.mul (hχ_smooth n).continuous.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds n x).1]
        calc |h x| * χ n x ≤ |h x| * 1 := mul_le_mul_of_nonneg_left (hχ_bounds n x).2 (abs_nonneg _)
          _ = ‖h x‖ := by rw [mul_one, Real.norm_eq_abs]
      · refine Filter.Eventually.of_forall fun x => ?_
        exact tendsto_const_nhds.mul (hχ_tendsto x)
    have hzero : ∀ n, ∫ x in U, h x * χ n x = 0 := fun n => horth (χ n) (hχ_smooth n) (hχ_cs n) (hχ_sub n)
    have hEq0 : ∫ x in U, h x * K.indicator (fun _ => (1 : ℝ)) x = 0 :=
      tendsto_nhds_unique hlim (by simp [hzero])
    have hK_eq : ∫ x in K, h x = ∫ x in U, h x * K.indicator (fun _ => (1 : ℝ)) x := by
      rw [← integral_indicator hK.measurableSet, ← integral_indicator hU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K
      · simp [hxK, hKU hxK]
      · by_cases hxU : x ∈ U <;> simp [hxK, hxU]
    rw [hK_eq, hEq0]
  -- Step 2: `∫ x in s, h x ∂(volume.restrict U) = 0` for every closed `s`
  refine MeasureTheory.ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hh ?_
  intro s hs
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = Set.univ := Set.compl_empty_iff.mp hUc
    let Km : ℕ → Set (ι → ℝ) := fun m => s ∩ Metric.closedBall 0 (m : ℝ)
    have hKm_comp : ∀ m, IsCompact (Km m) := fun m => (isCompact_closedBall 0 m).inter_left hs
    have hlim : Filter.Tendsto (fun m => ∫ x in Km m, h x) Filter.atTop
        (nhds (∫ x in s, h x ∂(volume.restrict U))) := by
      rw [hU_univ, Measure.restrict_univ, ← integral_indicator hs.measurableSet]
      have hrewrite : ∀ m, ∫ x in Km m, h x = ∫ x, (Km m).indicator h x :=
        fun m => (integral_indicator (hKm_comp m).measurableSet).symm
      simp_rw [hrewrite]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) ?_ ?_ ?_ ?_
      · intro m
        exact (hh.aestronglyMeasurable.mono_measure (by rw [hU_univ, Measure.restrict_univ])).indicator
          (hKm_comp m).measurableSet
      · simpa [hU_univ] using hh.norm
      · intro m
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ Km m <;> simp [hx]
      · refine Filter.Eventually.of_forall fun x => ?_
        by_cases hxs : x ∈ s
        · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop N] with m hm
          have hxm : x ∈ Km m := ⟨hxs, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hN.trans (Nat.cast_le.mpr hm)⟩
          simp [hxs, hxm]
        · refine tendsto_const_nhds.congr fun m => ?_
          have hxm : x ∉ Km m := fun h => hxs h.1
          simp [hxs, hxm]
    have hzero : ∀ m, ∫ x in Km m, h x = 0 := fun m => hcompact (Km m) (hKm_comp m) (by rw [hU_univ]; exact Set.subset_univ _)
    exact tendsto_nhds_unique hlim (by simp [hzero])
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    let Km : ℕ → Set (ι → ℝ) := fun m =>
      s ∩ Metric.closedBall 0 (m : ℝ) ∩ {x | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hKm_closed : ∀ m, IsClosed (Km m) := fun m =>
      (hs.inter Metric.isClosed_closedBall).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hKm_comp : ∀ m, IsCompact (Km m) := fun m =>
      Metric.isCompact_of_isClosed_isBounded (hKm_closed m)
        ((Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := (m : ℝ))).subset fun x hx => hx.1.2)
    have hKm_sub : ∀ m, Km m ⊆ U := by
      intro m x hx
      have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hx.2
      by_contra hnot
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
      linarith
    have hlim : Filter.Tendsto (fun m => ∫ x in Km m, h x) Filter.atTop
        (nhds (∫ x in s, h x ∂(volume.restrict U))) := by
      rw [Measure.restrict_restrict hs.measurableSet, ← integral_indicator (hs.measurableSet.inter hU.measurableSet)]
      have hrewrite : ∀ m, ∫ x in Km m, h x = ∫ x, (Km m).indicator h x :=
        fun m => (integral_indicator (hKm_comp m).measurableSet).symm
      simp_rw [hrewrite]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖U.indicator h x‖) ?_ ?_ ?_ ?_
      · intro m
        have hintm : IntegrableOn h (Km m) volume := hh.mono_set (hKm_sub m)
        exact (hintm.integrable_indicator (hKm_comp m).measurableSet).aestronglyMeasurable
      · exact (hh.integrable_indicator hU.measurableSet).norm
      · intro m
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ Km m
        · simp [hx, hKm_sub m hx]
        · simp [hx]
      · refine Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ s ∩ U
        · have hpos : 0 < Metric.infDist x Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx.2)
          obtain ⟨N1, hN1⟩ := exists_nat_ge ‖x‖
          obtain ⟨N2, hN2⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with m hm
          have hm1 : N1 ≤ m := (le_max_left _ _).trans hm
          have hm2 : N2 ≤ m := (le_max_right _ _).trans hm
          have hxm : x ∈ Km m := by
            refine ⟨⟨hx.1, ?_⟩, ?_⟩
            · rw [Metric.mem_closedBall, dist_zero_right]
              exact hN1.trans (Nat.cast_le.mpr hm1)
            · have hlt : (Metric.infDist x Uᶜ)⁻¹ < (m : ℝ) + 1 := by
                have : (N2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
                linarith
              exact (inv_le_comm₀ (by positivity) hpos).mpr hlt.le
          simp [hx, hxm]
        · refine tendsto_const_nhds.congr fun m => ?_
          have hxm : x ∉ Km m := fun h => hx ⟨h.1.1, hKm_sub m h⟩
          simp [hx, hxm]
    have hzero : ∀ m, ∫ x in Km m, h x = 0 := fun m => hcompact (Km m) (hKm_comp m) (hKm_sub m)
    exact tendsto_nhds_unique hlim (by simp [hzero])

/-! ### 1D Smooth Trapezoids, `Measure.ext_of_Ioc`, Coordinate Splitting, IBP & Du Bois–Reymond -/

private lemma ae_eq_zero_of_forall_Ioc_integral_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume)
    (hIoc : ∀ p q : ℝ, a < p → p < q → q < b → ∫ x in Set.Ioc p q, f x = 0) :
    f =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
  have hall_Ioc : ∀ p q : ℝ, p < q → ∫ x in Set.Ioc p q, f x ∂(volume.restrict (Set.Ioo a b)) = 0 := by
    intro p q hpq
    rw [Measure.restrict_restrict measurableSet_Ioc]
    by_cases hle : max p a < min q b
    · let u := max p a
      let v := min q b
      have huv : u < v := hle
      have hau : a ≤ u := le_max_right p a
      have hvb : v ≤ b := min_le_right q b
      have hset : (Set.Ioc p q ∩ Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioc u v := by
        rw [MeasureTheory.ae_eq_set]
        have hdiff1 : (Set.Ioc p q ∩ Set.Ioo a b) \ Set.Ioc u v = ∅ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
          exact hnot ⟨max_lt h1 h3, le_min h2 h4.le⟩
        have hdiff2 : Set.Ioc u v \ (Set.Ioc p q ∩ Set.Ioo a b) ⊆ {v} := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioo,
            Set.mem_singleton_iff] at hx ⊢
          by_contra hne
          apply hx.2
          have hltv : x < v := lt_of_le_of_ne hx.1.2 hne
          exact ⟨⟨lt_of_le_of_lt (le_max_left p a) hx.1.1,
                  (lt_of_lt_of_le hltv (min_le_left q b)).le⟩,
                 ⟨lt_of_le_of_lt hau hx.1.1, lt_of_lt_of_le hltv hvb⟩⟩
        rw [hdiff1, measure_empty]
        exact ⟨rfl, measure_mono_null hdiff2 Real.volume_singleton⟩
      rw [MeasureTheory.setIntegral_congr_set hset]
      -- Approximate `(u, v]` from inside by `(u + ε_n, v - ε_n]`
      let ε : ℕ → ℝ := fun n => (v - u) / (3 * ((n : ℝ) + 1))
      have hε_pos : ∀ n, 0 < ε n := fun n => div_pos (by linarith) (by positivity)
      have hlim : Filter.Tendsto (fun n => ∫ x in Set.Ioc (u + ε n) (v - ε n), f x) Filter.atTop
          (nhds (∫ x in Set.Ioc u v, f x)) := by
        have hrew : ∀ n, ∫ x in Set.Ioc (u + ε n) (v - ε n), f x =
            ∫ x, (Set.Ioc (u + ε n) (v - ε n)).indicator f x :=
          fun n => (integral_indicator measurableSet_Ioc).symm
        simp_rw [hrew]
        rw [← integral_indicator measurableSet_Ioc]
        have hf_uv : IntegrableOn f (Set.Ioc u v) volume := by
          have hsub : Set.Ioo u v ⊆ Set.Ioo a b := fun x hx =>
            ⟨lt_of_le_of_lt hau hx.1, lt_of_lt_of_le hx.2 hvb⟩
          exact (hf.mono_set hsub).congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun x => ‖(Set.Ioc u v).indicator f x‖) ?_ (hf_uv.integrable_indicator measurableSet_Ioc).norm ?_ ?_
        · intro n
          have hsub : Set.Ioc (u + ε n) (v - ε n) ⊆ Set.Ioc u v := fun x hx =>
            ⟨by linarith [hx.1, hε_pos n], by linarith [hx.2, hε_pos n]⟩
          exact ((hf_uv.mono_set hsub).integrable_indicator measurableSet_Ioc).aestronglyMeasurable
        · intro n
          refine Filter.Eventually.of_forall fun x => ?_
          by_cases hx : x ∈ Set.Ioc (u + ε n) (v - ε n)
          · have hxuv : x ∈ Set.Ioc u v := ⟨by linarith [hx.1, hε_pos n], by linarith [hx.2, hε_pos n]⟩
            simp [hx, hxuv]
          · simp [hx]
        · have hne_v : ∀ᵐ x : ℝ ∂volume, x ≠ v := by
            rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
            have : ({x : ℝ | x ≠ v}ᶜ : Set ℝ) = {v} := by ext x; simp
            rw [this, Real.volume_singleton]
          refine hne_v.mono fun x hxv => ?_
          by_cases hx : x ∈ Set.Ioc u v
          · have hltv : x < v := lt_of_le_of_ne hx.2 hxv
            obtain ⟨N1, hN1⟩ := exists_nat_gt ((v - u) / (3 * (x - u)))
            obtain ⟨N2, hN2⟩ := exists_nat_gt ((v - u) / (3 * (v - x)))
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with n hn
            have hn1 : (v - u) / (3 * (x - u)) < (n : ℝ) + 1 := by
              have : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
              linarith
            have hn2 : (v - u) / (3 * (v - x)) < (n : ℝ) + 1 := by
              have : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
              linarith
            have h1 : ε n < x - u := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ((n : ℝ) + 1))]
              have := (div_lt_iff₀ (by linarith [hx.1] : (0 : ℝ) < 3 * (x - u))).mp hn1
              linarith
            have h2 : ε n < v - x := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ((n : ℝ) + 1))]
              have := (div_lt_iff₀ (by linarith [hltv] : (0 : ℝ) < 3 * (v - x))).mp hn2
              linarith
            have hmem : x ∈ Set.Ioc (u + ε n) (v - ε n) := ⟨by linarith, by linarith⟩
            simp [hx, hmem]
          · refine tendsto_const_nhds.congr fun n => ?_
            have hnot : x ∉ Set.Ioc (u + ε n) (v - ε n) := fun hm =>
              hx ⟨by linarith [hm.1, hε_pos n], by linarith [hm.2, hε_pos n]⟩
            simp [hx, hnot]
      have hzero : ∀ n, ∫ x in Set.Ioc (u + ε n) (v - ε n), f x = 0 := by
        intro n
        have hlt1 : a < u + ε n := by linarith [hau, hε_pos n]
        have hlt2 : u + ε n < v - ε n := by
          have : 2 * ε n < v - u := by
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have : (3 : ℝ) * ((n : ℝ) + 1) ≥ 3 := by linarith
            rw [show ε n = (v - u) / (3 * ((n : ℝ) + 1)) from rfl]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
          linarith
        have hlt3 : v - ε n < b := by linarith [hvb, hε_pos n]
        exact hIoc (u + ε n) (v - ε n) hlt1 hlt2 hlt3
      exact tendsto_nhds_unique hlim (by simp [hzero])
    · have hemp : Set.Ioc p q ∩ Set.Ioo a b = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have hlt1 : max p a < x := max_lt h1 h3
        have hle2 : x ≤ min q b := le_min h2 h4.le
        linarith
      rw [hemp, setIntegral_empty]
  -- Define positive and negative finite measures using a measurable representative `g` of `f`
  let μ := volume.restrict (Set.Ioo a b)
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_int : Integrable g μ := hf.congr hfg
  let gpos : ℝ → ℝ := fun x => max (g x) 0
  let gneg : ℝ → ℝ := fun x => max (-g x) 0
  have hgpos_int : Integrable gpos μ := hg_int.pos_part
  have hgneg_int : Integrable gneg μ := hg_int.neg.pos_part
  let μpos : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (gpos x))
  let μneg : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (gneg x))
  have _ : IsFiniteMeasure μpos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)])
      hgpos_int.hasFiniteIntegral
  have _ : IsFiniteMeasure μneg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)])
      hgneg_int.hasFiniteIntegral
  have hmeas_eq : μpos = μneg := by
    refine MeasureTheory.Measure.ext_of_Ioc μpos μneg fun p q hpq => ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
    have hp_eq : ∫⁻ x in Set.Ioc p q, ENNReal.ofReal (gpos x) ∂μ =
        ENNReal.ofReal (∫ x in Set.Ioc p q, gpos x ∂μ) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgpos_int.integrableOn
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)).symm
    have hn_eq : ∫⁻ x in Set.Ioc p q, ENNReal.ofReal (gneg x) ∂μ =
        ENNReal.ofReal (∫ x in Set.Ioc p q, gneg x ∂μ) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgneg_int.integrableOn
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)).symm
    rw [hp_eq, hn_eq]
    congr 1
    have hsub : ∫ x in Set.Ioc p q, gpos x ∂μ - ∫ x in Set.Ioc p q, gneg x ∂μ =
        ∫ x in Set.Ioc p q, f x ∂μ := by
      rw [← integral_sub hgpos_int.integrableOn hgneg_int.integrableOn]
      refine integral_congr_ae ((ae_restrict_of_ae hfg).mono fun x hx => ?_)
      simp only [gpos, gneg, ← hx]
      rcases le_total 0 (f x) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    linarith [hall_Ioc p q hpq]
  have hgpos_zero : gpos =ᵐ[μ] 0 := by
    have hset : MeasurableSet {x : ℝ | 0 < g x} := measurableSet_lt measurable_const hg_meas
    have h0 : ∫⁻ x in {x : ℝ | 0 < g x}, ENNReal.ofReal (gpos x) ∂μ = 0 := by
      have h1 : μpos {x : ℝ | 0 < g x} = μneg {x : ℝ | 0 < g x} := by rw [hmeas_eq]
      rw [withDensity_apply _ hset, withDensity_apply _ hset] at h1
      rw [h1]
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (hg_meas.neg.max measurable_const))).mpr ?_
      refine (ae_restrict_mem hset).mono fun x hx => ?_
      have hx' : 0 < g x := hx
      simp [max_eq_right (by linarith : -g x ≤ 0)]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      (hg_meas.max measurable_const))).mp h0
    have hae' : ∀ᵐ x ∂μ, x ∈ {x : ℝ | 0 < g x} → ENNReal.ofReal (gpos x) = 0 := by
      have hae1 : ∀ᵐ x ∂(μ.restrict {x : ℝ | 0 < g x}), ENNReal.ofReal (gpos x) = 0 := hae
      rwa [ae_restrict_iff' hset] at hae1
    refine hae'.mono fun x hx => ?_
    by_cases hgt : 0 < g x
    · have h1 := hx hgt
      simp only [ENNReal.ofReal_eq_zero] at h1
      have : gpos x = g x := max_eq_left hgt.le
      linarith
    · push Not at hgt
      exact max_eq_right hgt
  have hgneg_zero : gneg =ᵐ[μ] 0 := by
    have hset : MeasurableSet {x : ℝ | g x < 0} := measurableSet_lt hg_meas measurable_const
    have h0 : ∫⁻ x in {x : ℝ | g x < 0}, ENNReal.ofReal (gneg x) ∂μ = 0 := by
      have h1 : μneg {x : ℝ | g x < 0} = μpos {x : ℝ | g x < 0} := by rw [hmeas_eq]
      rw [withDensity_apply _ hset, withDensity_apply _ hset] at h1
      rw [h1]
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (hg_meas.max measurable_const))).mpr ?_
      refine (ae_restrict_mem hset).mono fun x hx => ?_
      have hx' : g x < 0 := hx
      simp [max_eq_right hx'.le]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      (hg_meas.neg.max measurable_const))).mp h0
    have hae' : ∀ᵐ x ∂μ, x ∈ {x : ℝ | g x < 0} → ENNReal.ofReal (gneg x) = 0 := by
      have hae1 : ∀ᵐ x ∂(μ.restrict {x : ℝ | g x < 0}), ENNReal.ofReal (gneg x) = 0 := hae
      rwa [ae_restrict_iff' hset] at hae1
    refine hae'.mono fun x hx => ?_
    by_cases hlt : g x < 0
    · have h1 := hx hlt
      simp only [ENNReal.ofReal_eq_zero] at h1
      have : gneg x = -g x := max_eq_left (by linarith)
      linarith
    · push Not at hlt
      exact max_eq_right (by linarith)
  filter_upwards [hfg, hgpos_zero, hgneg_zero] with x h1 h2 h3
  have h2' : max (g x) 0 = 0 := h2
  have h3' : max (-g x) 0 = 0 := h3
  have hle : g x ≤ 0 := by linarith [le_max_left (g x) 0]
  have hge : 0 ≤ g x := by linarith [le_max_left (-g x) 0]
  simp only [Pi.zero_apply]
  linarith

/-! ### Section 4b: Coordinate Splitting, 1D IBP, 1D Trapezoids, Du Bois–Reymond & Averaging -/

private def openCube' {d : ℕ} (a b : Fin d → ℝ) (j : Fin d) :
    Set ({m : Fin d // m ≠ j} → ℝ) :=
  Set.pi Set.univ fun m => Set.Ioo (a m.1) (b m.1)

private lemma isOpen_openCube' {d : ℕ} (a b : Fin d → ℝ) (j : Fin d) :
    IsOpen (openCube' a b j) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private def joinCoord {d : ℕ} (j : Fin d) (s : ℝ) (x' : {m : Fin d // m ≠ j} → ℝ) :
    Fin d → ℝ :=
  fun m => if h : m = j then s else x' ⟨m, h⟩

private lemma joinCoord_apply_self {d : ℕ} (j : Fin d) (s : ℝ)
    (x' : {m : Fin d // m ≠ j} → ℝ) : joinCoord j s x' j = s := by
  simp [joinCoord]

private lemma joinCoord_apply_ne {d : ℕ} (j : Fin d) (s : ℝ)
    (x' : {m : Fin d // m ≠ j} → ℝ) (m : {m : Fin d // m ≠ j}) :
    joinCoord j s x' m.1 = x' m := by
  simp [joinCoord, m.2]

private lemma joinCoord_split {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    joinCoord j (x j) (fun m => x m.1) = x := by
  ext m
  unfold joinCoord
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma joinCoord_eq_update {d : ℕ} (j : Fin d) (s : ℝ) (x : Fin d → ℝ) :
    joinCoord j s (fun m => x m.1) = Function.update x j s := by
  ext m
  unfold joinCoord
  by_cases h : m = j
  · subst h; simp
  · simp [h]

private lemma hasDerivAt_joinCoord {d : ℕ} (j : Fin d) (s : ℝ)
    (x' : {m : Fin d // m ≠ j} → ℝ) :
    HasDerivAt (fun t : ℝ => joinCoord j t x') (Pi.single j (1 : ℝ)) s := by
  rw [hasDerivAt_pi]
  intro m
  unfold joinCoord
  by_cases h : m = j
  · subst h
    simpa [id] using hasDerivAt_id' s
  · simpa [h] using hasDerivAt_const s (x' ⟨m, h⟩)

private noncomputable def splitCoord {d : ℕ} (j : Fin d) :
    (Fin d → ℝ) ≃ᵐ ℝ × ({m : Fin d // m ≠ j} → ℝ) :=
  letI : Unique {m : Fin d // m = j} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨_m, hm⟩ => Subtype.ext hm⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun m => m = j)).trans
    ((MeasurableEquiv.piUnique (fun _ : {m : Fin d // m = j} => ℝ)).prodCongr
      (MeasurableEquiv.refl _))

private lemma splitCoord_apply {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    splitCoord j x = (x j, fun m => x m.1) := rfl

private lemma splitCoord_symm_apply {d : ℕ} (j : Fin d) (p : ℝ × ({m : Fin d // m ≠ j} → ℝ)) :
    (splitCoord j).symm p = joinCoord j p.1 p.2 := by
  ext m
  change (if h : m = j then p.1 else p.2 ⟨m, h⟩) = joinCoord j p.1 p.2 m
  rfl

private lemma volume_preserving_splitCoord {d : ℕ} (j : Fin d) :
    MeasurePreserving (splitCoord j) volume volume := by
  let _ : Unique {m : Fin d // m = j} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨_m, hm⟩ => Subtype.ext hm⟩
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun m => m = j))
      volume volume := by
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun m => m = j)
    all_goals rfl
  have hu : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {m : Fin d // m = j} => ℝ)) volume volume :=
    MeasureTheory.volume_preserving_piUnique (fun _ : {m : Fin d // m = j} => ℝ)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piUnique (fun _ : {m : Fin d // m = j} => ℝ)).prodCongr
        (MeasurableEquiv.refl ({m : Fin d // m ≠ j} → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hu.prod (MeasurePreserving.id (volume : Measure ({m : Fin d // m ≠ j} → ℝ)))
  exact h2.comp h1

private lemma splitCoord_preimage_prod {d : ℕ} (a b : Fin d → ℝ) (j : Fin d) :
    (splitCoord j) ⁻¹' (Set.Ioo (a j) (b j) ×ˢ openCube' a b j) = openCube a b := by
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, splitCoord_apply, openCube, openCube',
    Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨hj, hrest⟩ m
    by_cases hm : m = j
    · subst hm; exact hj
    · exact hrest ⟨m, hm⟩
  · intro h
    exact ⟨h j, fun m => h m.1⟩

private lemma volume_preserving_splitCoord_restrict {d : ℕ} (a b : Fin d → ℝ) (j : Fin d) :
    MeasurePreserving (splitCoord j)
      (volume.restrict (openCube a b))
      ((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))) := by
  have hmp := (volume_preserving_splitCoord j).restrict_preimage_emb (splitCoord j).measurableEmbedding
    (Set.Ioo (a j) (b j) ×ˢ openCube' a b j)
  rw [splitCoord_preimage_prod, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  exact hmp

private lemma setIntegral_openCube_split {d : ℕ} (a b : Fin d → ℝ) (j : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : IntegrableOn F (openCube a b) volume) :
    ∫ x in openCube a b, F x =
      ∫ x' in openCube' a b j, ∫ s in Set.Ioo (a j) (b j), F (joinCoord j s x') := by
  have hmp := volume_preserving_splitCoord_restrict a b j
  have hprod_int : Integrable (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) => F (joinCoord j p.1 p.2))
      ((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))) := by
    have hcomp := (hmp.integrable_comp_emb (splitCoord j).measurableEmbedding (g := fun p => F (joinCoord j p.1 p.2))).mp
    apply hcomp
    refine hF.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, splitCoord_apply, joinCoord_split]
  have hEq := hmp.integral_comp (splitCoord j).measurableEmbedding (fun p => F (joinCoord j p.1 p.2))
  have hlhs : ∫ x in openCube a b, F (joinCoord j (splitCoord j x).1 (splitCoord j x).2) =
      ∫ x in openCube a b, F x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [splitCoord_apply, joinCoord_split]
  rw [hlhs] at hEq
  rw [hEq, MeasureTheory.integral_prod_symm _ hprod_int]

private lemma integral_mul_partialDeriv_eq_neg {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ m, a m < b m) (j : Fin d)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u (openCube a b))
    {φ : (Fin d → ℝ) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ openCube a b) :
    ∫ x in openCube a b, u x * fderiv ℝ φ x (Pi.single j (1 : ℝ)) =
      -∫ x in openCube a b, fderiv ℝ u x (Pi.single j (1 : ℝ)) * φ x := by
  classical
  set Q := openCube a b
  have hQ_open : IsOpen Q := isOpen_openCube a b
  have hdu_cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ u x (Pi.single j (1 : ℝ))) Q := by
    have hf : ContDiffOn ℝ ∞ (fderiv ℝ u) Q := fun x hx =>
      ((hu.contDiffAt (hQ_open.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
    exact hf.clm_apply contDiffOn_const
  have hdφ_cd : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (Pi.single j (1 : ℝ))) :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single j (1 : ℝ))) := by
    refine HasCompactSupport.of_support_subset_isCompact (hφ_cs.fderiv ℝ) ?_
    intro x hx
    exact subset_tsupport _ fun h0 => hx (by simp [h0])
  have hdφ_sub : tsupport (fun x => fderiv ℝ φ x (Pi.single j (1 : ℝ))) ⊆ Q := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hφ_sub
    by_contra hnot
    have hmem : x ∈ (tsupport φ)ᶜ := hnot
    have hzero : φ =ᶠ[nhds x] 0 := by
      refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hmem) fun y hy => ?_
      by_contra hne
      exact hy (subset_tsupport φ hne)
    have hf0 : fderiv ℝ φ x = 0 := by
      rw [hzero.fderiv_eq]; simp
    exact hx (by simp [hf0])
  -- Both integrands are continuous on `Q` with compact support contained in `Q`, hence integrable on `Q`
  have hint1 : IntegrableOn (fun x => u x * fderiv ℝ φ x (Pi.single j (1 : ℝ))) Q volume := by
    have hcont_ext : Continuous (fun x => (if x ∈ Q then u x else 0) * fderiv ℝ φ x (Pi.single j (1 : ℝ))) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Q
      · have heq : (fun y => (if y ∈ Q then u y else 0) * fderiv ℝ φ y (Pi.single j (1 : ℝ))) =ᶠ[nhds x]
            (fun y => u y * fderiv ℝ φ y (Pi.single j (1 : ℝ))) :=
          Filter.Eventually.mono (hQ_open.mem_nhds hx) fun y hy => by
            have hyQ : y ∈ Q := hy
            simp [hyQ]
        exact ((hu.continuousOn.continuousAt (hQ_open.mem_nhds hx)).mul hdφ_cd.continuous.continuousAt).congr heq.symm
      · have hnot : x ∉ tsupport (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) := fun hm => hx (hdφ_sub hm)
        have heq : (fun y => (if y ∈ Q then u y else 0) * fderiv ℝ φ y (Pi.single j (1 : ℝ))) =ᶠ[nhds x] 0 := by
          refine Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy => ?_
          have hy0 : fderiv ℝ φ y (Pi.single j (1 : ℝ)) = 0 := by
            by_contra hne; exact hy (subset_tsupport _ hne)
          simp [hy0]
        exact continuousAt_const.congr heq.symm
    have hcs_ext : HasCompactSupport (fun x => (if x ∈ Q then u x else 0) * fderiv ℝ φ x (Pi.single j (1 : ℝ))) :=
      hdφ_cs.mul_left
    exact (hcont_ext.integrable_of_hasCompactSupport hcs_ext).integrableOn.congr_fun
      (fun x hx => by simp [hx]) hQ_open.measurableSet
  have hint2 : IntegrableOn (fun x => fderiv ℝ u x (Pi.single j (1 : ℝ)) * φ x) Q volume := by
    have hcont_ext : Continuous (fun x => (if x ∈ Q then fderiv ℝ u x (Pi.single j (1 : ℝ)) else 0) * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Q
      · have heq : (fun y => (if y ∈ Q then fderiv ℝ u y (Pi.single j (1 : ℝ)) else 0) * φ y) =ᶠ[nhds x]
            (fun y => fderiv ℝ u y (Pi.single j (1 : ℝ)) * φ y) :=
          Filter.Eventually.mono (hQ_open.mem_nhds hx) fun y hy => by
            have hyQ : y ∈ Q := hy
            simp [hyQ]
        exact ((hdu_cd.continuousOn.continuousAt (hQ_open.mem_nhds hx)).mul hφ_cd.continuous.continuousAt).congr heq.symm
      · have hnot : x ∉ tsupport φ := fun hm => hx (hφ_sub hm)
        have heq : (fun y => (if y ∈ Q then fderiv ℝ u y (Pi.single j (1 : ℝ)) else 0) * φ y) =ᶠ[nhds x] 0 := by
          refine Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy => ?_
          have hy0 : φ y = 0 := by by_contra hne; exact hy (subset_tsupport _ hne)
          simp [hy0]
        exact continuousAt_const.congr heq.symm
    have hcs_ext : HasCompactSupport (fun x => (if x ∈ Q then fderiv ℝ u x (Pi.single j (1 : ℝ)) else 0) * φ x) :=
      hφ_cs.mul_left
    exact (hcont_ext.integrable_of_hasCompactSupport hcs_ext).integrableOn.congr_fun
      (fun x hx => by simp [hx]) hQ_open.measurableSet
  rw [setIntegral_openCube_split a b j hint1, setIntegral_openCube_split a b j hint2,
    ← integral_neg]
  refine setIntegral_congr_fun (isOpen_openCube' a b j).measurableSet fun x' hx' => ?_
  -- 1D FTC on a compact subinterval `[c₁, c₂] ⊂ (a j, b j)` containing `tsupport φ` along the slice
  have hcomp_j : IsCompact ((fun x : Fin d → ℝ => x j) '' tsupport φ) :=
    hφ_cs.image (continuous_apply j)
  have hsub_j : (fun x : Fin d → ℝ => x j) '' tsupport φ ⊆ Set.Ioo (a j) (b j) := by
    rintro s ⟨x, hx, rfl⟩
    exact hφ_sub hx j (Set.mem_univ j)
  obtain ⟨δ, hδ_pos, hthick⟩ := hcomp_j.exists_thickening_subset_open isOpen_Ioo hsub_j
  let ε : ℝ := min (δ / 2) ((b j - a j) / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith [hab j])
  let c₁ : ℝ := a j + ε
  let c₂ : ℝ := b j - ε
  have hc_lt : c₁ < c₂ := by
    have : ε ≤ (b j - a j) / 4 := min_le_right _ _
    linarith [hab j]
  have hφ_out : ∀ s : ℝ, s ≤ c₁ ∨ c₂ ≤ s →
      φ (joinCoord j s x') = 0 ∧ fderiv ℝ φ (joinCoord j s x') (Pi.single j (1 : ℝ)) = 0 := by
    intro s hs
    have hnot : joinCoord j s x' ∉ tsupport φ := by
      intro hmem
      have hs_im : s ∈ (fun x : Fin d → ℝ => x j) '' tsupport φ :=
        ⟨joinCoord j s x', hmem, joinCoord_apply_self j s x'⟩
      have hsub_ball : Metric.ball s δ ⊆ Set.Ioo (a j) (b j) := by
        intro t ht
        apply hthick
        exact Metric.mem_thickening_iff.mpr ⟨s, hs_im, ht⟩
      have h1 : s - ε ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith : (s - ε) - s < 0)]
        have : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have h2 : s + ε ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < (s + ε) - s)]
        have : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have hi1 := hsub_ball h1
      have hi2 := hsub_ball h2
      rcases hs with hle | hge <;> linarith [hi1.1, hi2.2]
    have h0 : φ (joinCoord j s x') = 0 := by
      by_contra hne; exact hnot (subset_tsupport φ hne)
    have hd0 : fderiv ℝ φ (joinCoord j s x') (Pi.single j (1 : ℝ)) = 0 := by
      have hzero : φ =ᶠ[nhds (joinCoord j s x')] 0 := by
        refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy => ?_
        by_contra hne; exact hy (subset_tsupport φ hne)
      rw [hzero.fderiv_eq]; simp
    exact ⟨h0, hd0⟩
  have hIcc_sub : Set.Icc c₁ c₂ ⊆ Set.Ioo (a j) (b j) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hjoin_mem : ∀ s ∈ Set.Icc c₁ c₂, joinCoord j s x' ∈ Q := by
    intro s hs m _
    unfold joinCoord
    by_cases hm : m = j
    · subst hm; simpa using hIcc_sub hs
    · simpa [hm] using hx' ⟨m, hm⟩ (Set.mem_univ _)
  have hderiv : ∀ s ∈ Set.Icc c₁ c₂,
      HasDerivAt (fun t => u (joinCoord j t x') * φ (joinCoord j t x'))
        (fderiv ℝ u (joinCoord j s x') (Pi.single j (1 : ℝ)) * φ (joinCoord j s x') +
          u (joinCoord j s x') * fderiv ℝ φ (joinCoord j s x') (Pi.single j (1 : ℝ))) s := by
    intro s hs
    have hu_d : HasFDerivAt u (fderiv ℝ u (joinCoord j s x')) (joinCoord j s x') :=
      ((hu.contDiffAt (hQ_open.mem_nhds (hjoin_mem s hs))).differentiableAt (by simp)).hasFDerivAt
    have hφ_d : HasFDerivAt φ (fderiv ℝ φ (joinCoord j s x')) (joinCoord j s x') :=
      (hφ_cd.differentiable (by simp) (joinCoord j s x')).hasFDerivAt
    have h1 := hu_d.comp_hasDerivAt s (hasDerivAt_joinCoord j s x')
    have h2 := hφ_d.comp_hasDerivAt s (hasDerivAt_joinCoord j s x')
    exact h1.mul h2
  have hcont_d1 : ContinuousOn (fun s => fderiv ℝ u (joinCoord j s x') (Pi.single j (1 : ℝ)) *
      φ (joinCoord j s x')) (Set.Icc c₁ c₂) := by
    refine (hdu_cd.continuousOn.comp ?_ (fun s hs => hjoin_mem s hs)).mul
      (hφ_cd.continuous.comp ?_).continuousOn
    · exact (continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_id; exact continuous_const).continuousOn
    · exact continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_id; exact continuous_const
  have hcont_d2 : ContinuousOn (fun s => u (joinCoord j s x') *
      fderiv ℝ φ (joinCoord j s x') (Pi.single j (1 : ℝ))) (Set.Icc c₁ c₂) := by
    refine (hu.continuousOn.comp ?_ (fun s hs => hjoin_mem s hs)).mul
      (hdφ_cd.continuous.comp ?_).continuousOn
    · exact (continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_id; exact continuous_const).continuousOn
    · exact continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_id; exact continuous_const
  have hftc : ∫ s in c₁..c₂,
      (fderiv ℝ u (joinCoord j s x') (Pi.single j (1 : ℝ)) * φ (joinCoord j s x') +
        u (joinCoord j s x') * fderiv ℝ φ (joinCoord j s x') (Pi.single j (1 : ℝ))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (by
      rwa [Set.uIcc_of_le hc_lt.le] at hs)) ((hcont_d1.add hcont_d2).intervalIntegrable_of_Icc hc_lt.le)]
    rw [(hφ_out c₂ (Or.inr le_rfl)).1, (hφ_out c₁ (Or.inl le_rfl)).1]
    ring
  rw [intervalIntegral.integral_add (hcont_d1.intervalIntegrable_of_Icc hc_lt.le)
    (hcont_d2.intervalIntegrable_of_Icc hc_lt.le)] at hftc
  have hIoo_eq : ∀ g : ℝ → ℝ, (∀ s, s ≤ c₁ ∨ c₂ ≤ s → g s = 0) →
      ∫ s in Set.Ioo (a j) (b j), g s = ∫ s in c₁..c₂, g s := by
    intro g hg
    rw [intervalIntegral.integral_of_le hc_lt.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (s := Set.Ioo c₁ c₂) (t := Set.Ioo (a j) (b j))
      measurableSet_Ioo.nullMeasurableSet
      (fun s hs => hIcc_sub ⟨hs.1.le, hs.2.le⟩) (Filter.Eventually.of_forall fun s hs => by
        have hnot : ¬ (c₁ < s ∧ s < c₂) := hs.2
        apply hg s
        by_cases h1 : s ≤ c₁
        · exact Or.inl h1
        · push Not at h1
          exact Or.inr (by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩))
  rw [hIoo_eq _ (fun s hs => by rw [(hφ_out s hs).2, mul_zero]),
      hIoo_eq _ (fun s hs => by rw [(hφ_out s hs).1, mul_zero])]
  linarith

/-! ### 1D Smooth Bump, Trapezoid, Antiderivative, and Du Bois–Reymond on Open Cubes -/

private lemma intervalIntegral_eq_zero_of_forall {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Set.uIcc a b, f t = 0) : ∫ t in a..b, f t = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

private lemma contDiff_intervalIntegral_1D {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => ∫ t in a..s, f t) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_primitive (fun x y => hf.continuous.intervalIntegrable x y) a
  | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ∫ t in a..u, f t) (f s) s := fun s =>
        intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a s)
          (hf.continuous.stronglyMeasurableAtFilter volume (nhds s)) hf.continuous.continuousAt
      refine ⟨fun s => (hd s).differentiableAt, ?_, ?_⟩
      · intro htop; exfalso; exact WithTop.coe_ne_top htop
      · have hdeq : deriv (fun u : ℝ => ∫ t in a..u, f t) = f := funext fun s => (hd s).deriv
        rw [hdeq]
        exact hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma exists_smooth_antideriv_Ioo {a b : ℝ} (hab : a < b)
    {η₀ ζ : ℝ → ℝ}
    (hη₀_cd : ContDiff ℝ ∞ η₀) (hη₀_cs : HasCompactSupport η₀) (hη₀_sub : tsupport η₀ ⊆ Set.Ioo a b)
    (hη₀_int : ∫ u in Set.Ioo a b, η₀ u = 1)
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Set.Ioo a b) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ Set.Ioo a b ∧
      ∀ s : ℝ, deriv Ψ s = ζ s - (∫ u in Set.Ioo a b, ζ u) * η₀ s := by
  let c : ℝ := ∫ u in Set.Ioo a b, ζ u
  let g : ℝ → ℝ := fun t => ζ t - c * η₀ t
  have hg_cd : ContDiff ℝ ∞ g := hζ_cd.sub (contDiff_const.mul hη₀_cd)
  have hg_cs : HasCompactSupport g := hζ_cs.sub hη₀_cs.mul_left
  have hg_sub : tsupport g ⊆ Set.Ioo a b := by
    refine (tsupport_sub _ _).trans (Set.union_subset hζ_sub ?_)
    exact (tsupport_mul_subset_right (f := fun _ => c) (g := η₀)).trans hη₀_sub
  obtain ⟨δ, hδ_pos, hthick⟩ := hg_cs.exists_thickening_subset_open isOpen_Ioo hg_sub
  let ε : ℝ := min (δ / 2) ((b - a) / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hg_zero_out : ∀ t : ℝ, t ≤ a + ε ∨ b - ε ≤ t → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport g := subset_tsupport g hne
    have hball : Metric.ball t δ ⊆ Set.Ioo a b := fun s hs =>
      hthick (Metric.mem_thickening_iff.mpr ⟨t, hmem, hs⟩)
    have h1 := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith : (t - ε) - t < 0)]; linarith [min_le_left (δ / 2) ((b - a) / 4)])
    have h2 := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < (t + ε) - t)]; linarith [min_le_left (δ / 2) ((b - a) / 4)])
    rcases ht with hle | hge <;> linarith [h1.1, h2.2]
  let Ψ : ℝ → ℝ := fun s => ∫ t in a..s, g t
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_intervalIntegral_1D hg_cd a
  have hΨ_deriv : ∀ s : ℝ, deriv Ψ s = g s := fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable a s)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (nhds s)) hg_cd.continuous.continuousAt).deriv
  have hg_int_ab : ∫ t in a..b, g t = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hζ_int : IntegrableOn ζ (Set.Ioo a b) volume :=
      (hζ_cd.continuous.integrable_of_hasCompactSupport hζ_cs).integrableOn
    have hη₀_int' : IntegrableOn η₀ (Set.Ioo a b) volume :=
      (hη₀_cd.continuous.integrable_of_hasCompactSupport hη₀_cs).integrableOn
    change ∫ t in Set.Ioo a b, (ζ t - c * η₀ t) = 0
    rw [integral_sub hζ_int (hη₀_int'.const_mul c), integral_const_mul, hη₀_int, mul_one, sub_self]
  have hΨ_supp : Function.support Ψ ⊆ Set.Icc (a + ε / 2) (b - ε / 2) := by
    intro s hs
    simp only [Set.mem_Icc]
    by_contra hnot
    apply hs
    change ∫ t in a..s, g t = 0
    by_cases hleft : s < a + ε / 2
    · refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
      apply hg_zero_out t
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨_, hts⟩ | ⟨hts, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · push Not at hleft
      have hright : b - ε / 2 < s := by
        by_contra hle; push Not at hle; exact hnot ⟨hleft, hle⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cd.continuous.intervalIntegrable a b) (hg_cd.continuous.intervalIntegrable b s)]
      have h1 : ∫ t in b..s, g t = 0 := by
        refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
        apply hg_zero_out t
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨hbt, _⟩ | ⟨hst, _⟩
        · exact Or.inr (by linarith)
        · exact Or.inr (by linarith)
      rw [hg_int_ab, h1, zero_add]
  have hΨ_sub : tsupport Ψ ⊆ Set.Ioo a b := by
    refine (closure_minimal hΨ_supp isClosed_Icc).trans fun s hs => ?_
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hΨ_cs : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hΨ_supp
  exact ⟨Ψ, hΨ_cd, hΨ_cs, hΨ_sub, hΨ_deriv⟩

private lemma exists_trapezoid_seq {a b p q : ℝ} (hap : a < p) (hpq : p < q) (hqb : q < b) :
    ∃ τ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (τ n)) ∧
      (∀ n, HasCompactSupport (τ n)) ∧
      (∀ n, tsupport (τ n) ⊆ Set.Ioo a b) ∧
      (∀ n s, 0 ≤ τ n s ∧ τ n s ≤ 1) ∧
      (∀ s, Filter.Tendsto (fun n => τ n s) Filter.atTop
        (nhds ((Set.Icc p q).indicator (fun _ => (1 : ℝ)) s))) := by
  let δ : ℕ → ℝ := fun n => min (min (p - a) (b - q)) (q - p) / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n, 0 < δ n := fun n =>
    div_pos (lt_min (lt_min (by linarith) (by linarith)) (by linarith)) (by positivity)
  have hδ_lt_a : ∀ n, a < p - δ n := fun n => by
    have h1 : δ n ≤ (p - a) / 4 := by
      have hm : min (min (p - a) (b - q)) (q - p) ≤ p - a := (min_le_left _ _).trans (min_le_left _ _)
      have hd : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc δ n ≤ (p - a) / (2 * ((n : ℝ) + 2)) := div_le_div_of_nonneg_right hm (by positivity)
        _ ≤ (p - a) / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd
    linarith
  have hδ_lt_b : ∀ n, q + δ n < b := fun n => by
    have h1 : δ n ≤ (b - q) / 4 := by
      have hm : min (min (p - a) (b - q)) (q - p) ≤ b - q := (min_le_left _ _).trans (min_le_right _ _)
      have hd : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc δ n ≤ (b - q) / (2 * ((n : ℝ) + 2)) := div_le_div_of_nonneg_right hm (by positivity)
        _ ≤ (b - q) / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd
    linarith
  let bL : ∀ n, ContDiffBump (p - δ n / 2) := fun n =>
    ⟨δ n / 4, δ n / 2, by linarith [hδ_pos n], by linarith [hδ_pos n]⟩
  let bR : ∀ n, ContDiffBump (q + δ n / 2) := fun n =>
    ⟨δ n / 4, δ n / 2, by linarith [hδ_pos n], by linarith [hδ_pos n]⟩
  let τ : ℕ → ℝ → ℝ := fun n s =>
    ∫ t in a..s, ((bL n).normed volume t - (bR n).normed volume t)
  have hbL_zero : ∀ n t, t ≤ p - δ n ∨ p ≤ t → (bL n).normed volume t = 0 := by
    intro n t ht
    by_contra hne
    have hmem : t ∈ Function.support ((bL n).normed volume) := hne
    rw [(bL n).support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    change -(δ n / 2) < t - (p - δ n / 2) ∧ t - (p - δ n / 2) < δ n / 2 at hmem
    rcases ht with hle | hge <;> linarith [hmem.1, hmem.2]
  have hbR_zero : ∀ n t, t ≤ q ∨ q + δ n ≤ t → (bR n).normed volume t = 0 := by
    intro n t ht
    by_contra hne
    have hmem : t ∈ Function.support ((bR n).normed volume) := hne
    rw [(bR n).support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    change -(δ n / 2) < t - (q + δ n / 2) ∧ t - (q + δ n / 2) < δ n / 2 at hmem
    rcases ht with hle | hge <;> linarith [hmem.1, hmem.2]
  have hbL_int_full : ∀ n s, p ≤ s → ∫ t in a..s, (bL n).normed volume t = 1 := by
    intro n s hs
    rw [← (bL n).integral_normed (μ := (volume : Measure ℝ))]
    have hcont : Continuous ((bL n).normed (volume : Measure ℝ)) :=
      ((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous
    have hint : Integrable ((bL n).normed volume) (volume : Measure ℝ) :=
      hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (bL n).hasCompactSupport_normed
    rw [intervalIntegral.integral_of_le (by linarith [hap]), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc a s
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      symm
      apply hbL_zero n t
      by_cases h1 : t ≤ a
      · exact Or.inl (by linarith [hδ_lt_a n])
      · push Not at h1
        have h2 : s < t := by by_contra hle; push Not at hle; exact ht ⟨h1, hle⟩
        exact Or.inr (by linarith)
  have hbR_int_full : ∀ n s, q + δ n ≤ s → ∫ t in a..s, (bR n).normed volume t = 1 := by
    intro n s hs
    rw [← (bR n).integral_normed (μ := (volume : Measure ℝ))]
    have hcont : Continuous ((bR n).normed (volume : Measure ℝ)) :=
      ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous
    have hint : Integrable ((bR n).normed volume) (volume : Measure ℝ) :=
      hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (bR n).hasCompactSupport_normed
    rw [intervalIntegral.integral_of_le (by linarith [hap, hpq, hδ_pos n]),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc a s
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      symm
      apply hbR_zero n t
      by_cases h1 : t ≤ a
      · exact Or.inl (by linarith [hap, hpq])
      · push Not at h1
        have h2 : s < t := by by_contra hle; push Not at hle; exact ht ⟨h1, hle⟩
        exact Or.inr (by linarith)
  have hbL_le1 : ∀ n s, a ≤ s → 0 ≤ ∫ t in a..s, (bL n).normed volume t ∧
      ∫ t in a..s, (bL n).normed volume t ≤ 1 := by
    intro n s hs
    have hcont : Continuous ((bL n).normed (volume : Measure ℝ)) :=
      ((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous
    have hint : Integrable ((bL n).normed volume) (volume : Measure ℝ) :=
      hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (bL n).hasCompactSupport_normed
    rw [intervalIntegral.integral_of_le hs]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun t _ => (bL n).nonneg_normed t, ?_⟩
    rw [← (bL n).integral_normed (μ := (volume : Measure ℝ))]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => (bL n).nonneg_normed t)
  have hbR_le1 : ∀ n s, a ≤ s → 0 ≤ ∫ t in a..s, (bR n).normed volume t ∧
      ∫ t in a..s, (bR n).normed volume t ≤ 1 := by
    intro n s hs
    have hcont : Continuous ((bR n).normed (volume : Measure ℝ)) :=
      ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous
    have hint : Integrable ((bR n).normed volume) (volume : Measure ℝ) :=
      hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (bR n).hasCompactSupport_normed
    rw [intervalIntegral.integral_of_le hs]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun t _ => (bR n).nonneg_normed t, ?_⟩
    rw [← (bR n).integral_normed (μ := (volume : Measure ℝ))]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => (bR n).nonneg_normed t)
  have hτ_zero_left : ∀ n s, s ≤ p - δ n → τ n s = 0 := by
    intro n s hs
    refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
    rw [Set.mem_uIcc] at ht
    have htle : t ≤ p - δ n := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hδ_lt_a n]
    rw [hbL_zero n t (Or.inl htle), hbR_zero n t (Or.inl (by linarith [hδ_pos n, hpq])), sub_self]
  have hτ_zero_right : ∀ n s, q + δ n ≤ s → τ n s = 0 := by
    intro n s hs
    have hL : IntervalIntegrable ((bL n).normed (volume : Measure ℝ)) volume a s :=
      ((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
    have hR : IntervalIntegrable ((bR n).normed (volume : Measure ℝ)) volume a s :=
      ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
    change ∫ t in a..s, ((bL n).normed volume t - (bR n).normed volume t) = 0
    rw [intervalIntegral.integral_sub hL hR, hbL_int_full n s (by linarith [hpq, hδ_pos n]),
      hbR_int_full n s hs, sub_self]
  have hτ_one : ∀ n s, p ≤ s → s ≤ q → τ n s = 1 := by
    intro n s hsp hsq
    have hL : IntervalIntegrable ((bL n).normed (volume : Measure ℝ)) volume a s :=
      ((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
    have hR : IntervalIntegrable ((bR n).normed (volume : Measure ℝ)) volume a s :=
      ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
    change ∫ t in a..s, ((bL n).normed volume t - (bR n).normed volume t) = 1
    rw [intervalIntegral.integral_sub hL hR, hbL_int_full n s hsp]
    have hR0 : ∫ t in a..s, (bR n).normed volume t = 0 := by
      refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
      rw [Set.mem_uIcc] at ht
      have htle : t ≤ q := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hap, hpq]
      exact hbR_zero n t (Or.inl htle)
    rw [hR0, sub_zero]
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact contDiff_intervalIntegral_1D
      (((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).sub
        ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤))) a
  · intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p - δ n) (b := q + δ n)) ?_
    intro s hs
    by_contra hnot
    apply hs
    by_cases h1 : s ≤ p - δ n
    · exact hτ_zero_left n s h1
    · push Not at h1
      have h2 : q + δ n ≤ s := by by_contra hlt; push Not at hlt; exact hnot ⟨h1.le, hlt.le⟩
      exact hτ_zero_right n s h2
  · intro n
    refine (closure_minimal (t := Set.Icc (p - δ n) (q + δ n)) (fun s hs => ?_) isClosed_Icc).trans ?_
    · by_contra hnot
      apply hs
      by_cases h1 : s ≤ p - δ n
      · exact hτ_zero_left n s h1
      · push Not at h1
        have h2 : q + δ n ≤ s := by by_contra hlt; push Not at hlt; exact hnot ⟨h1.le, hlt.le⟩
        exact hτ_zero_right n s h2
    · intro s hs
      exact ⟨lt_of_lt_of_le (hδ_lt_a n) hs.1, lt_of_le_of_lt hs.2 (hδ_lt_b n)⟩
  · intro n s
    by_cases h1 : s ≤ p - δ n
    · rw [hτ_zero_left n s h1]; exact ⟨le_rfl, zero_le_one⟩
    · push Not at h1
      have has : a ≤ s := by linarith [hδ_lt_a n]
      have hL : IntervalIntegrable ((bL n).normed (volume : Measure ℝ)) volume a s :=
        ((bL n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
      have hR : IntervalIntegrable ((bR n).normed (volume : Measure ℝ)) volume a s :=
        ((bR n).contDiff_normed (μ := (volume : Measure ℝ)) (n := ⊤)).continuous.intervalIntegrable a s
      have hsub : τ n s = (∫ t in a..s, (bL n).normed volume t) - (∫ t in a..s, (bR n).normed volume t) :=
        intervalIntegral.integral_sub hL hR
      by_cases h2 : s ≤ p
      · have hR0 : ∫ t in a..s, (bR n).normed volume t = 0 := by
          refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
          rw [Set.mem_uIcc] at ht
          have htle : t ≤ q := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hap, hpq]
          exact hbR_zero n t (Or.inl htle)
        rw [hsub, hR0, sub_zero]
        exact hbL_le1 n s has
      · push Not at h2
        rw [hsub, hbL_int_full n s h2.le]
        have ⟨h0, hle⟩ := hbR_le1 n s has
        exact ⟨by linarith, by linarith⟩
  · intro s
    by_cases hs : s ∈ Set.Icc p q
    · simp only [Set.indicator_of_mem hs]
      exact tendsto_const_nhds.congr fun n => (hτ_one n s hs.1 hs.2).symm
    · simp only [Set.indicator_of_notMem hs]
      have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 2))⁻¹) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num)
              (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          exact tendsto_inv_atTop_zero.comp h1
        have hmul := hinv.const_mul (min (min (p - a) (b - q)) (q - p))
        simpa [δ, div_eq_mul_inv] using hmul
      by_cases hleft : s < p
      · have hev : ∀ᶠ n in Filter.atTop, δ n < p - s :=
          hδ_tendsto.eventually (gt_mem_nhds (by linarith))
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => (hτ_zero_left n s (by linarith)).symm)
      · push Not at hleft
        have hright : q < s := by
          by_contra hle; push Not at hle; exact hs ⟨hleft, hle⟩
        have hev : ∀ᶠ n in Filter.atTop, δ n < s - q :=
          hδ_tendsto.eventually (gt_mem_nhds (by linarith))
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => (hτ_zero_right n s (by linarith)).symm)

private lemma ae_eq_slice_const_of_weak_deriv_zero {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ m, a m < b m) (j : Fin d) {w : (Fin d → ℝ) → ℝ}
    (hw : IntegrableOn w (openCube a b) volume)
    (hweak : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ openCube a b →
      ∫ x in openCube a b, w x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) = 0) :
    ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
      ∃ c : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioo (a j) (b j))),
        w (joinCoord j s x') = c := by
  -- Fixed normalized bump `η₀` supported in `(a j, b j)`
  let mid : ℝ := (a j + b j) / 2
  let rad : ℝ := (b j - a j) / 4
  have hrad_pos : 0 < rad := by dsimp [rad]; linarith [hab j]
  let b₀ : ContDiffBump mid := ⟨rad / 2, rad, by linarith, by linarith⟩
  let η₀ : ℝ → ℝ := b₀.normed volume
  have hη₀_cd : ContDiff ℝ ∞ η₀ := b₀.contDiff_normed (n := ⊤)
  have hη₀_cs : HasCompactSupport η₀ := b₀.hasCompactSupport_normed
  have hη₀_sub : tsupport η₀ ⊆ Set.Ioo (a j) (b j) := by
    have hsupp : Function.support η₀ ⊆ Set.Icc (mid - rad) (mid + rad) := by
      intro s hs
      rw [b₀.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      change -rad < s - mid ∧ s - mid < rad at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (closure_minimal hsupp isClosed_Icc).trans fun s hs => by
      dsimp [mid, rad] at hs
      exact ⟨by linarith [hs.1, hab j], by linarith [hs.2, hab j]⟩
  have hη₀_int : ∫ u in Set.Ioo (a j) (b j), η₀ u = 1 := by
    rw [← b₀.integral_normed (μ := (volume : Measure ℝ)), ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioo (a j) (b j)
    · simp [hu, η₀]
    · simp only [Set.indicator_of_notMem hu]
      by_contra hne
      exact hu (hη₀_sub (subset_tsupport η₀ (Ne.symm hne)))
  -- Integrability of slices `s ↦ w (joinCoord j s x')` for a.e. `x' ∈ openCube' a b j`
  have hmp := volume_preserving_splitCoord_restrict a b j
  have hprod_int : Integrable (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) => w (joinCoord j p.1 p.2))
      ((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))) := by
    apply (hmp.integrable_comp_emb (splitCoord j).measurableEmbedding
      (g := fun p => w (joinCoord j p.1 p.2))).mp
    exact hw.congr (Filter.Eventually.of_forall fun x => by simp [splitCoord_apply, joinCoord_split])
  have hslice_int : ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
      IntegrableOn (fun s => w (joinCoord j s x')) (Set.Ioo (a j) (b j)) volume :=
    hprod_int.prod_left_ae
  -- For any smooth compactly supported `Ψ` on `(a j, b j)`, `∫ w(s, x') * deriv Ψ s = 0` for a.e. `x'`
  have hslice_orth : ∀ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      tsupport Ψ ⊆ Set.Ioo (a j) (b j) →
      ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
        ∫ s in Set.Ioo (a j) (b j), w (joinCoord j s x') * deriv Ψ s = 0 := by
    intro Ψ hΨ_cd hΨ_cs hΨ_sub
    have hΨ'_cont : Continuous (deriv Ψ) := by
      have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) Ψ := hΨ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at h1
      exact h1.2.2.continuous
    have hΨ'_bd : ∃ M : ℝ, ∀ s, ‖deriv Ψ s‖ ≤ M := by
      have hcs' : HasCompactSupport (deriv Ψ) := HasCompactSupport.deriv hΨ_cs
      obtain ⟨M, hM⟩ := hcs'.exists_bound_of_continuousOn hΨ'_cont.continuousOn
      exact ⟨max M 0, fun s => by
        by_cases hs : s ∈ tsupport (deriv Ψ)
        · exact (hM s hs).trans (le_max_left _ _)
        · have h0 : deriv Ψ s = 0 := by by_contra hne; exact hs (subset_tsupport _ hne)
          simp [h0]⟩
    obtain ⟨M, hM⟩ := hΨ'_bd
    have hprod_mul : Integrable (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) =>
        w (joinCoord j p.1 p.2) * deriv Ψ p.1)
        ((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))) := by
      refine (hprod_int.norm.const_mul (max M 0)).mono'
        (hprod_int.aestronglyMeasurable.mul (hΨ'_cont.comp continuous_fst).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM p.1).trans (le_max_left _ _)) (norm_nonneg _)
    have hH_int : IntegrableOn (fun x' => ∫ s in Set.Ioo (a j) (b j), w (joinCoord j s x') * deriv Ψ s)
        (openCube' a b j) volume := hprod_mul.integral_prod_right
    refine ae_eq_zero_of_integral_mul_smooth_eq_zero (isOpen_openCube' a b j) hH_int ?_
    intro χ hχ_cd hχ_cs hχ_sub
    let ψ : (Fin d → ℝ) → ℝ := fun x => Ψ (x j) * χ (fun m => x m.1)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (hΨ_cd.comp (contDiff_apply ℝ ℝ j)).mul
        (hχ_cd.comp (contDiff_pi.mpr fun m => contDiff_apply ℝ ℝ m.1))
    have hψ_supp : Function.support ψ ⊆ (splitCoord j) ⁻¹' (tsupport Ψ ×ˢ tsupport χ) := by
      intro x hx
      have h1 : Ψ (x j) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : χ (fun m => x m.1) ≠ 0 := right_ne_zero_of_mul hx
      exact ⟨subset_tsupport Ψ h1, subset_tsupport χ h2⟩
    have hpre_comp : IsCompact ((splitCoord j) ⁻¹' (tsupport Ψ ×ˢ tsupport χ)) := by
      have hcont_symm : Continuous (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) => joinCoord j p.1 p.2) :=
        continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_fst; exact (continuous_apply _).comp continuous_snd
      have him : (splitCoord j) ⁻¹' (tsupport Ψ ×ˢ tsupport χ) =
          (fun p => joinCoord j p.1 p.2) '' (tsupport Ψ ×ˢ tsupport χ) := by
        ext x
        constructor
        · intro hx
          exact ⟨splitCoord j x, hx, by simp [splitCoord_apply, joinCoord_split]⟩
        · rintro ⟨p, hp, rfl⟩
          have heq : splitCoord j (joinCoord j p.1 p.2) = p := by
            ext <;> simp [splitCoord_apply, joinCoord_apply_self, joinCoord_apply_ne]
          simpa [heq] using hp
      rw [him]
      exact (hΨ_cs.prod hχ_cs).image hcont_symm
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hpre_comp hψ_supp
    have hψ_sub : tsupport ψ ⊆ openCube a b := by
      refine (closure_minimal hψ_supp hpre_comp.isClosed).trans ?_
      rw [← splitCoord_preimage_prod]
      exact Set.preimage_mono (Set.prod_mono hΨ_sub hχ_sub)
    have hψ_deriv : ∀ x : Fin d → ℝ, fderiv ℝ ψ x (Pi.single j (1 : ℝ)) =
        deriv Ψ (x j) * χ (fun m => x m.1) := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => ψ (joinCoord j t (fun m => x m.1)))
          (fderiv ℝ ψ x (Pi.single j (1 : ℝ))) (x j) := by
        have hfd : HasFDerivAt ψ (fderiv ℝ ψ x) (joinCoord j (x j) (fun m => x m.1)) := by
          rw [joinCoord_split]; exact (hψ_cd.differentiable (by simp) x).hasFDerivAt
        exact hfd.comp_hasDerivAt (x j) (hasDerivAt_joinCoord j (x j) (fun m => x m.1))
      have h2 : HasDerivAt (fun t : ℝ => ψ (joinCoord j t (fun m => x m.1)))
          (deriv Ψ (x j) * χ (fun m => x m.1)) (x j) := by
        have hfun : (fun t : ℝ => ψ (joinCoord j t (fun m => x m.1))) =
            fun t => Ψ t * χ (fun m => x m.1) := by
          ext t
          simp [ψ, joinCoord_apply_self, joinCoord_apply_ne]
        rw [hfun]
        exact ((hΨ_cd.differentiable (by simp) (x j)).hasDerivAt).mul_const _
      exact h1.unique h2
    have hzero := hweak ψ hψ_cd hψ_cs hψ_sub
    have hχ_bd : ∃ M2 : ℝ, ∀ x', ‖χ x'‖ ≤ M2 := by
      obtain ⟨M2, hM2⟩ := hχ_cs.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
      exact ⟨max M2 0, fun x' => by
        by_cases hx' : x' ∈ tsupport χ
        · exact (hM2 x' hx').trans (le_max_left _ _)
        · have h0 : χ x' = 0 := by by_contra hne; exact hx' (subset_tsupport _ hne)
          simp [h0]⟩
    obtain ⟨M2, hM2⟩ := hχ_bd
    have hint_wψ : IntegrableOn (fun x => w x * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) (openCube a b) volume := by
      refine (hw.norm.const_mul (max M 0 * max M2 0)).mono'
        (hw.aestronglyMeasurable.mul
          (((hΨ'_cont.comp (continuous_apply j)).mul
            (hχ_cd.continuous.comp (continuous_pi fun m => continuous_apply m.1))).aestronglyMeasurable.congr
            (Filter.Eventually.of_forall fun x => (hψ_deriv x).symm)))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [hψ_deriv x, norm_mul, norm_mul, mul_comm ‖w x‖]
      have h1 : ‖deriv Ψ (x j)‖ * ‖χ (fun m => x m.1)‖ ≤ max M 0 * max M2 0 :=
        mul_le_mul ((hM _).trans (le_max_left _ _)) ((hM2 _).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [setIntegral_openCube_split a b j hint_wψ] at hzero
    rw [← hzero]
    refine setIntegral_congr_fun (isOpen_openCube' a b j).measurableSet fun x' _ => ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [hψ_deriv, joinCoord_apply_self]
    have hrest : (fun m : {m : Fin d // m ≠ j} => joinCoord j s x' m.1) = x' := by
      ext m; exact joinCoord_apply_ne j s x' m
    rw [hrest, mul_assoc]
  -- Countable intersection over all rational pairs `p < q` in `(a j, b j)` and `n : ℕ`
  let RatPair := { pq : ℚ × ℚ // a j < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < b j }
  have _ : Countable RatPair := Subtype.countable
  have hrat_ae : ∀ pq : RatPair,
      ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
        ∫ s in Set.Ioc (pq.1.1 : ℝ) (pq.1.2 : ℝ),
          (w (joinCoord j s x') - ∫ u in Set.Ioo (a j) (b j), w (joinCoord j u x') * η₀ u) = 0 := by
    intro pq
    obtain ⟨τ, hτ_cd, hτ_cs, hτ_sub, hτ_bd, hτ_lim⟩ :=
      exists_trapezoid_seq pq.2.1 pq.2.2.1 pq.2.2.2
    have hΨ_exists : ∀ n : ℕ, ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
        tsupport Ψ ⊆ Set.Ioo (a j) (b j) ∧
        ∀ s, deriv Ψ s = τ n s - (∫ u in Set.Ioo (a j) (b j), τ n u) * η₀ s := fun n =>
      exists_smooth_antideriv_Ioo (hab j) hη₀_cd hη₀_cs hη₀_sub hη₀_int
        (hτ_cd n) (hτ_cs n) (hτ_sub n)
    choose Ψ hΨ_cd hΨ_cs hΨ_sub hΨ_deriv using hΨ_exists
    have hall_n : ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
        ∀ n : ℕ, ∫ s in Set.Ioo (a j) (b j), w (joinCoord j s x') * deriv (Ψ n) s = 0 :=
      ae_all_iff.mpr fun n => hslice_orth (Ψ n) (hΨ_cd n) (hΨ_cs n) (hΨ_sub n)
    filter_upwards [hslice_int, hall_n] with x' hx'_int hx'_orth
    set c := ∫ u in Set.Ioo (a j) (b j), w (joinCoord j u x') * η₀ u
    have hlim_lhs : Filter.Tendsto
        (fun n => ∫ s in Set.Ioo (a j) (b j), w (joinCoord j s x') * τ n s) Filter.atTop
        (nhds (∫ s in Set.Ioo (a j) (b j),
          w (joinCoord j s x') * (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) s)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun s => ‖w (joinCoord j s x')‖) ?_ hx'_int.norm ?_ ?_
      · intro n; exact hx'_int.aestronglyMeasurable.mul (hτ_cd n).continuous.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hτ_bd n s).1]
        calc |w (joinCoord j s x')| * τ n s ≤ |w (joinCoord j s x')| * 1 :=
              mul_le_mul_of_nonneg_left (hτ_bd n s).2 (abs_nonneg _)
          _ = ‖w (joinCoord j s x')‖ := by rw [mul_one, Real.norm_eq_abs]
      · exact Filter.Eventually.of_forall fun s => tendsto_const_nhds.mul (hτ_lim s)
    have hlim_τ : Filter.Tendsto (fun n => ∫ u in Set.Ioo (a j) (b j), τ n u) Filter.atTop
        (nhds (∫ u in Set.Ioo (a j) (b j),
          (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) u)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ => (1 : ℝ)) ?_ (integrableOn_const (by simp)) ?_ ?_
      · intro n; exact (hτ_cd n).continuous.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hτ_bd n u).1]
        exact (hτ_bd n u).2
      · exact Filter.Eventually.of_forall hτ_lim
    have hstep : ∀ n, ∫ s in Set.Ioo (a j) (b j), w (joinCoord j s x') * τ n s =
        (∫ u in Set.Ioo (a j) (b j), τ n u) * c := by
      intro n
      have h0 := hx'_orth n
      have hrew : (fun s => w (joinCoord j s x') * deriv (Ψ n) s) =
          fun s => w (joinCoord j s x') * τ n s -
            (∫ u in Set.Ioo (a j) (b j), τ n u) * (w (joinCoord j s x') * η₀ s) := by
        ext s; rw [hΨ_deriv n s]; ring
      rw [hrew] at h0
      have hint1 : IntegrableOn (fun s => w (joinCoord j s x') * τ n s) (Set.Ioo (a j) (b j)) volume := by
        refine hx'_int.norm.mono' (hx'_int.aestronglyMeasurable.mul (hτ_cd n).continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hτ_bd n s).1]
        calc |w (joinCoord j s x')| * τ n s ≤ |w (joinCoord j s x')| * 1 :=
              mul_le_mul_of_nonneg_left (hτ_bd n s).2 (abs_nonneg _)
          _ = ‖w (joinCoord j s x')‖ := by rw [mul_one, Real.norm_eq_abs]
      have hη₀_bd : ∃ M₀ : ℝ, ∀ s, ‖η₀ s‖ ≤ M₀ := by
        obtain ⟨M₀, hM₀⟩ := hη₀_cs.exists_bound_of_continuousOn hη₀_cd.continuous.continuousOn
        exact ⟨max M₀ 0, fun s => by
          by_cases hs : s ∈ tsupport η₀
          · exact (hM₀ s hs).trans (le_max_left _ _)
          · have h0' : η₀ s = 0 := by by_contra hne; exact hs (subset_tsupport _ hne)
            simp [h0']⟩
      obtain ⟨M₀, hM₀⟩ := hη₀_bd
      have hint2 : IntegrableOn (fun s => w (joinCoord j s x') * η₀ s) (Set.Ioo (a j) (b j)) volume := by
        refine (hx'_int.norm.const_mul (max M₀ 0)).mono'
          (hx'_int.aestronglyMeasurable.mul hη₀_cd.continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun s => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM₀ s).trans (le_max_left _ _)) (norm_nonneg _)
      rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul] at h0
      linarith
    have hEq_lim :
        ∫ s in Set.Ioo (a j) (b j),
          w (joinCoord j s x') * (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) s =
        (∫ u in Set.Ioo (a j) (b j),
          (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) u) * c :=
      tendsto_nhds_unique hlim_lhs ((hlim_τ.mul_const c).congr fun n => (hstep n).symm)
    have hIcc_sub : Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ) ⊆ Set.Ioo (a j) (b j) := fun s hs =>
      ⟨lt_of_lt_of_le pq.2.1 hs.1, lt_of_le_of_lt hs.2 pq.2.2.2⟩
    have h1 : ∫ s in Set.Ioo (a j) (b j),
        w (joinCoord j s x') * (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) s =
        ∫ s in Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ), w (joinCoord j s x') := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)
      · simp [hs, hIcc_sub hs]
      · by_cases hs' : s ∈ Set.Ioo (a j) (b j) <;> simp [hs, hs']
    have h2 : ∫ u in Set.Ioo (a j) (b j),
        (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)).indicator (fun _ => (1 : ℝ)) u =
        ∫ _ in Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ), (1 : ℝ) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ)
      · simp [hs, hIcc_sub hs]
      · by_cases hs' : s ∈ Set.Ioo (a j) (b j) <;> simp [hs, hs']
    rw [h1, h2] at hEq_lim
    have hIcc_eq_Ioc : (Set.Icc (pq.1.1 : ℝ) (pq.1.2 : ℝ) : Set ℝ) =ᵐ[volume]
        Set.Ioc (pq.1.1 : ℝ) (pq.1.2 : ℝ) := MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [MeasureTheory.setIntegral_congr_set hIcc_eq_Ioc,
        MeasureTheory.setIntegral_congr_set hIcc_eq_Ioc] at hEq_lim
    rw [integral_sub (hx'_int.mono_set (fun s hs => hIcc_sub ⟨hs.1.le, hs.2⟩))
      (integrableOn_const (by simp))]
    have hconst : ∫ _ in Set.Ioc (pq.1.1 : ℝ) (pq.1.2 : ℝ), c =
        (∫ _ in Set.Ioc (pq.1.1 : ℝ) (pq.1.2 : ℝ), (1 : ℝ)) * c := by
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rw [hconst]
    linarith [hEq_lim]
  have hall_rat := ae_all_iff.mpr hrat_ae
  filter_upwards [hslice_int, hall_rat] with x' hx'_int hx'_rat
  set c := ∫ u in Set.Ioo (a j) (b j), w (joinCoord j u x') * η₀ u
  refine ⟨c, ?_⟩
  have hsub_zero : (fun s => w (joinCoord j s x') - c) =ᵐ[volume.restrict (Set.Ioo (a j) (b j))] 0 := by
    refine ae_eq_zero_of_forall_Ioc_integral_eq_zero
      (hx'_int.sub (integrableOn_const (by simp))) ?_
    intro p q hap hpq hqb
    -- Approximate `p` from above and `q` from below by rationals `p_n < q_n`
    have hex_q : ∀ n : ℕ, ∃ r₁ r₂ : ℚ,
        p < (r₁ : ℝ) ∧ (r₁ : ℝ) < min ((p + q) / 2) (p + 1 / ((n : ℝ) + 1)) ∧
        max ((p + q) / 2) (q - 1 / ((n : ℝ) + 1)) < (r₂ : ℝ) ∧ (r₂ : ℝ) < q := by
      intro n
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt1 : p < min ((p + q) / 2) (p + 1 / ((n : ℝ) + 1)) :=
        lt_min (by linarith) (by linarith)
      have hlt2 : max ((p + q) / 2) (q - 1 / ((n : ℝ) + 1)) < q :=
        max_lt (by linarith) (by linarith)
      obtain ⟨r₁, hr₁⟩ := exists_rat_btwn hlt1
      obtain ⟨r₂, hr₂⟩ := exists_rat_btwn hlt2
      exact ⟨r₁, r₂, hr₁.1, hr₁.2, hr₂.1, hr₂.2⟩
    choose r₁ r₂ hr₁_gt hr₁_lt hr₂_gt hr₂_lt using hex_q
    have hlim : Filter.Tendsto
        (fun n => ∫ s in Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ), (w (joinCoord j s x') - c)) Filter.atTop
        (nhds (∫ s in Set.Ioc p q, (w (joinCoord j s x') - c))) := by
      have hrew : ∀ n, ∫ s in Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ), (w (joinCoord j s x') - c) =
          ∫ s, (Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ)).indicator (fun s => w (joinCoord j s x') - c) s :=
        fun n => (integral_indicator measurableSet_Ioc).symm
      simp_rw [hrew]
      rw [← integral_indicator measurableSet_Ioc]
      have hsub_int : IntegrableOn (fun s => w (joinCoord j s x') - c) (Set.Ioc p q) volume :=
        (hx'_int.sub (integrableOn_const (by simp))).mono_set fun s hs =>
          ⟨lt_trans hap hs.1, lt_of_le_of_lt hs.2 hqb⟩
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun s => ‖(Set.Ioc p q).indicator (fun s => w (joinCoord j s x') - c) s‖) ?_
        (hsub_int.integrable_indicator measurableSet_Ioc).norm ?_ ?_
      · intro n
        have hsub : Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ) ⊆ Set.Ioc p q := fun s hs =>
          ⟨lt_trans (hr₁_gt n) hs.1, le_trans hs.2 (hr₂_lt n).le⟩
        exact ((hsub_int.mono_set hsub).integrable_indicator measurableSet_Ioc).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun s => ?_
        by_cases hs : s ∈ Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ)
        · have hspq : s ∈ Set.Ioc p q := ⟨lt_trans (hr₁_gt n) hs.1, le_trans hs.2 (hr₂_lt n).le⟩
          simp [hs, hspq]
        · simp [hs]
      · have hne_q : ∀ᵐ s : ℝ ∂volume, s ≠ q := by
          rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
          have : ({s : ℝ | s ≠ q}ᶜ : Set ℝ) = {q} := by ext s; simp
          rw [this, Real.volume_singleton]
        refine hne_q.mono fun s hsq => ?_
        by_cases hs : s ∈ Set.Ioc p q
        · have hltq : s < q := lt_of_le_of_ne hs.2 hsq
          obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (s - p))
          obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / (q - s))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with n hn
          have h1 : 1 / ((n : ℝ) + 1) < s - p := by
            have hn1 : 1 / (s - p) < (n : ℝ) + 1 := by
              have : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
              linarith
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have := (div_lt_iff₀ (by linarith [hs.1] : (0 : ℝ) < s - p)).mp hn1
            linarith
          have h2 : 1 / ((n : ℝ) + 1) < q - s := by
            have hn2 : 1 / (q - s) < (n : ℝ) + 1 := by
              have : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
              linarith
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have := (div_lt_iff₀ (by linarith [hltq] : (0 : ℝ) < q - s)).mp hn2
            linarith
          have hr1s : (r₁ n : ℝ) < s := lt_of_lt_of_le (hr₁_lt n) (le_trans (min_le_right _ _) (by linarith))
          have hsr2 : s ≤ (r₂ n : ℝ) := le_of_lt (lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) (hr₂_gt n))
          have hmem : s ∈ Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ) := ⟨hr1s, hsr2⟩
          simp [hs, hmem]
        · refine tendsto_const_nhds.congr fun n => ?_
          have hnot : s ∉ Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ) := fun hm =>
            hs ⟨lt_trans (hr₁_gt n) hm.1, le_trans hm.2 (hr₂_lt n).le⟩
          simp [hs, hnot]
    have hzero : ∀ n, ∫ s in Set.Ioc (r₁ n : ℝ) (r₂ n : ℝ), (w (joinCoord j s x') - c) = 0 := fun n =>
      hx'_rat ⟨(r₁ n, r₂ n), lt_trans hap (hr₁_gt n),
        lt_trans (lt_of_lt_of_le (hr₁_lt n) (min_le_left _ _))
          (lt_of_le_of_lt (le_max_left _ _) (hr₂_gt n)),
        lt_trans (hr₂_lt n) hqb⟩
    exact tendsto_nhds_unique hlim (by simp [hzero])
  refine hsub_zero.mono fun s hs => ?_
  simp only [Pi.zero_apply] at hs
  linarith

private noncomputable def coordAvg {d : ℕ} (a b : Fin d → ℝ) (j : Fin d)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (b j - a j)⁻¹ * ∫ s in Set.Ioo (a j) (b j), u (Function.update x j s)

private lemma coordAvg_ae_eq_of_ae_eq {d : ℕ} {a b : Fin d → ℝ}
    (j : Fin d) {u v : (Fin d → ℝ) → ℝ}
    (huv : u =ᵐ[volume.restrict (openCube a b)] v) :
    coordAvg a b j u =ᵐ[volume.restrict (openCube a b)] coordAvg a b j v := by
  have hmp := volume_preserving_splitCoord_restrict a b j
  have hmp_symm := hmp.symm (splitCoord j)
  have huv_prod : (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) => u (joinCoord j p.1 p.2)) =ᵐ[
      (volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))]
      (fun p => v (joinCoord j p.1 p.2)) := by
    have h1 := hmp_symm.quasiMeasurePreserving.ae huv
    exact h1.mono fun p hp => by simpa [splitCoord_symm_apply] using hp
  have huv_swap : (fun q : ({m : Fin d // m ≠ j} → ℝ) × ℝ => u (joinCoord j q.2 q.1)) =ᵐ[
      (volume.restrict (openCube' a b j)).prod (volume.restrict (Set.Ioo (a j) (b j)))]
      (fun q => v (joinCoord j q.2 q.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae huv_prod
  have hslice := Measure.ae_ae_of_ae_prod huv_swap
  have havg_prod : ∀ᵐ p ∂((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))),
      coordAvg a b j u (joinCoord j p.1 p.2) = coordAvg a b j v (joinCoord j p.1 p.2) := by
    refine (Measure.quasiMeasurePreserving_snd.ae hslice).mono fun p hp => ?_
    unfold coordAvg
    congr 1
    refine integral_congr_ae (hp.mono fun s hs => ?_)
    have heq : ∀ s, Function.update (joinCoord j p.1 p.2) j s = joinCoord j s p.2 := by
      intro s; ext m; unfold joinCoord; by_cases hm : m = j <;> simp [hm]
    dsimp only at hs ⊢
    rw [heq s, hs]
  have hback := hmp.quasiMeasurePreserving.ae havg_prod
  exact hback.mono fun x hx => by simpa [splitCoord_apply, joinCoord_split] using hx

private lemma ae_eq_coordAvg_of_slice_const {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ m, a m < b m) (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (openCube a b)))
    (hslice : ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
      ∃ c : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioo (a j) (b j))),
        u (joinCoord j s x') = c) :
    u =ᵐ[volume.restrict (openCube a b)] coordAvg a b j u := by
  let um := hu_meas.mk u
  have hum_eq : u =ᵐ[volume.restrict (openCube a b)] um := hu_meas.ae_eq_mk
  have hum_meas : Measurable um := hu_meas.stronglyMeasurable_mk.measurable
  have hmp := volume_preserving_splitCoord_restrict a b j
  have hmp_symm := hmp.symm (splitCoord j)
  have hmeas_ne : (b j - a j) ≠ 0 := sub_ne_zero.mpr (hab j).ne'
  have hum_prod_eq : (fun p : ℝ × ({m : Fin d // m ≠ j} → ℝ) => u (joinCoord j p.1 p.2)) =ᵐ[
      (volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))]
      (fun p => um (joinCoord j p.1 p.2)) :=
    (hmp_symm.quasiMeasurePreserving.ae hum_eq).mono fun p hp => by simpa [splitCoord_symm_apply] using hp
  have hum_swap_eq : (fun q : ({m : Fin d // m ≠ j} → ℝ) × ℝ => u (joinCoord j q.2 q.1)) =ᵐ[
      (volume.restrict (openCube' a b j)).prod (volume.restrict (Set.Ioo (a j) (b j)))]
      (fun q => um (joinCoord j q.2 q.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hum_prod_eq
  have hslice_m : ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
      ∃ c : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioo (a j) (b j))),
        um (joinCoord j s x') = c := by
    filter_upwards [hslice, Measure.ae_ae_of_ae_prod hum_swap_eq] with x' ⟨c, hc⟩ heq
    refine ⟨c, ?_⟩
    filter_upwards [hc, heq] with s hs1 hs2
    rw [← hs2, hs1]
  have hjoin_meas : Measurable (fun q : ({m : Fin d // m ≠ j} → ℝ) × ℝ => joinCoord j q.2 q.1) := by
    refine measurable_pi_lambda _ fun m => ?_
    unfold joinCoord
    split_ifs
    · exact measurable_snd
    · exact (measurable_pi_apply _).comp measurable_fst
  have hum_q_meas : Measurable (fun q : ({m : Fin d // m ≠ j} → ℝ) × ℝ => um (joinCoord j q.2 q.1)) :=
    hum_meas.comp hjoin_meas
  have havg_x'_meas : Measurable (fun x' : {m : Fin d // m ≠ j} → ℝ =>
      (b j - a j)⁻¹ * ∫ t in Set.Ioo (a j) (b j), um (joinCoord j t x')) :=
    measurable_const.mul (hum_q_meas.stronglyMeasurable.integral_prod_right.measurable)
  have hset_meas : MeasurableSet {q : ({m : Fin d // m ≠ j} → ℝ) × ℝ |
      um (joinCoord j q.2 q.1) =
        (b j - a j)⁻¹ * ∫ t in Set.Ioo (a j) (b j), um (joinCoord j t q.1)} :=
    measurableSet_eq_fun hum_q_meas (havg_x'_meas.comp measurable_fst)
  have hswap : ∀ᵐ q ∂((volume.restrict (openCube' a b j)).prod (volume.restrict (Set.Ioo (a j) (b j)))),
      um (joinCoord j q.2 q.1) =
        (b j - a j)⁻¹ * ∫ t in Set.Ioo (a j) (b j), um (joinCoord j t q.1) := by
    rw [Measure.ae_prod_iff_ae_ae hset_meas]
    refine hslice_m.mono fun x' ⟨c, hc⟩ => ?_
    have hval : ∫ t in Set.Ioo (a j) (b j), um (joinCoord j t x') = (b j - a j) * c := by
      rw [integral_congr_ae hc, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (hab j).le]
    refine hc.mono fun s hs => ?_
    rw [hval, ← mul_assoc, inv_mul_cancel₀ hmeas_ne, one_mul, hs]
  have hprod : ∀ᵐ p ∂((volume.restrict (Set.Ioo (a j) (b j))).prod (volume.restrict (openCube' a b j))),
      um (joinCoord j p.1 p.2) = coordAvg a b j um (joinCoord j p.1 p.2) := by
    refine (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap).mono fun p hp => ?_
    unfold coordAvg
    have heq : (fun t => um (Function.update (joinCoord j p.1 p.2) j t)) =
        fun t => um (joinCoord j t p.2) := by
      ext t; congr 1; ext m; unfold joinCoord; by_cases hm : m = j <;> simp [hm]
    simpa [heq] using hp
  have hum_avg : um =ᵐ[volume.restrict (openCube a b)] coordAvg a b j um :=
    (hmp.quasiMeasurePreserving.ae hprod).mono fun x hx => by
      simpa [splitCoord_apply, joinCoord_split] using hx
  exact hum_eq.trans (hum_avg.trans (coordAvg_ae_eq_of_ae_eq j hum_eq.symm))

private noncomputable def avgUpTo {d : ℕ} (a b : Fin d → ℝ) :
    ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, u => u
  | m + 1, u =>
      if h : m < d then coordAvg a b ⟨m, h⟩ (avgUpTo a b m u)
      else avgUpTo a b m u

private lemma avgUpTo_ae_eq {d : ℕ} {a b : Fin d → ℝ} {u : (Fin d → ℝ) → ℝ}
    (havg : ∀ j : Fin d, u =ᵐ[volume.restrict (openCube a b)] coordAvg a b j u) :
    ∀ m : ℕ, u =ᵐ[volume.restrict (openCube a b)] avgUpTo a b m u
  | 0 => Filter.EventuallyEq.rfl
  | m + 1 => by
      simp only [avgUpTo]
      split_ifs with h
      · exact (havg ⟨m, h⟩).trans (coordAvg_ae_eq_of_ae_eq ⟨m, h⟩ (avgUpTo_ae_eq havg m))
      · exact avgUpTo_ae_eq havg m

private lemma avgUpTo_indep {d : ℕ} (a b : Fin d → ℝ) (u : (Fin d → ℝ) → ℝ) :
    ∀ m : ℕ, ∀ x y : Fin d → ℝ, (∀ i : Fin d, m ≤ i.1 → x i = y i) →
      avgUpTo a b m u x = avgUpTo a b m u y
  | 0, x, y, h => by
      simp only [avgUpTo]
      congr 1
      ext i
      exact h i (Nat.zero_le _)
  | m + 1, x, y, h => by
      simp only [avgUpTo]
      split_ifs with hm
      · unfold coordAvg
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        refine avgUpTo_indep a b u m _ _ fun i hi => ?_
        by_cases him : i = ⟨m, hm⟩
        · subst him; simp
        · have hgt : m + 1 ≤ i.1 := by
            have hne : i.1 ≠ m := fun heq => him (Fin.ext heq)
            omega
          simp [Function.update, him, h i hgt]
      · refine avgUpTo_indep a b u m x y fun i hi => ?_
        exact h i (by omega)

private lemma ae_eq_const_of_forall_slice_const {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ m, a m < b m) {u : (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (openCube a b)))
    (hslice : ∀ j : Fin d, ∀ᵐ x' ∂(volume.restrict (openCube' a b j)),
      ∃ c : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioo (a j) (b j))),
        u (joinCoord j s x') = c) :
    ∃ c₀ : ℝ, u =ᵐ[volume.restrict (openCube a b)] fun _ => c₀ := by
  have havg : ∀ j : Fin d, u =ᵐ[volume.restrict (openCube a b)] coordAvg a b j u :=
    fun j => ae_eq_coordAvg_of_slice_const hab j hu_meas (hslice j)
  refine ⟨avgUpTo a b d u 0, ?_⟩
  refine (avgUpTo_ae_eq havg d).trans (Filter.Eventually.of_forall fun x => ?_)
  exact avgUpTo_indep a b u d x 0 fun i hi => absurd hi (not_le_of_gt i.2)

/-! ### Section 5: Weak Curl, Smooth Integrating Factor, Constancy of `σ`, Poincaré Potential & Gluing -/

private lemma partialDeriv_comm {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) x (Pi.single i (1 : ℝ)) =
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ))) x (Pi.single j (1 : ℝ)) := by
  have hf2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h1 : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) x (Pi.single i (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    have hclm := hf2.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)
    simp [hclm.fderiv]
  have h2 : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ))) x (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
    have hclm := hf2.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
    simp [hclm.fderiv]
  rw [h1, h2]
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact hsymm.eq (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

private lemma weak_curl_eq_zero {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hWeak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    (r i j : Fin d) {φ : (Fin d → ℝ) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, df x r i * fderiv ℝ φ x (Pi.single j (1 : ℝ)) =
      ∫ x in Ω, df x r j * fderiv ℝ φ x (Pi.single i (1 : ℝ)) := by
  have hd_cd : ∀ k : Fin d, ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (Pi.single k (1 : ℝ))) := fun k =>
    (hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd_cs : ∀ k : Fin d, HasCompactSupport (fun y => fderiv ℝ φ y (Pi.single k (1 : ℝ))) := fun k =>
    HasCompactSupport.of_support_subset_isCompact (hφ_cs.fderiv ℝ) fun x hx =>
      subset_tsupport _ fun h0 => hx (by simp [h0])
  have hd_sub : ∀ k : Fin d, tsupport (fun y => fderiv ℝ φ y (Pi.single k (1 : ℝ))) ⊆ Ω := fun k => by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hφ_sub
    by_contra hnot
    have hzero : φ =ᶠ[nhds x] 0 := by
      refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy => ?_
      by_contra hne; exact hy (subset_tsupport φ hne)
    exact hx (by dsimp only; rw [hzero.fderiv_eq]; simp)
  have h1 := hWeak r i (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) (hd_cd j) (hd_cs j) (hd_sub j)
  have h2 := hWeak r j (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ))) (hd_cd i) (hd_cs i) (hd_sub i)
  have hEq : ∫ x in Ω, f x r * fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) x (Pi.single i (1 : ℝ)) =
      ∫ x in Ω, f x r * fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ))) x (Pi.single j (1 : ℝ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [partialDeriv_comm hφ_cd i j x])
  linarith

private noncomputable def extMul {d : ℕ} (Q : Set (Fin d → ℝ))
    (u ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  by classical exact if x ∈ Q then u x * ψ x else 0

private lemma extMul_spec {d : ℕ} {Q : Set (Fin d → ℝ)} (hQ : IsOpen Q)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Q)
    {ψ : (Fin d → ℝ) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Q) :
    ContDiff ℝ ∞ (extMul Q u ψ) ∧
    HasCompactSupport (extMul Q u ψ) ∧
    tsupport (extMul Q u ψ) ⊆ Q ∧
    (∀ x ∈ Q, extMul Q u ψ x = u x * ψ x) ∧
    (∀ x ∈ Q, ∀ v : Fin d → ℝ,
      fderiv ℝ (extMul Q u ψ) x v = fderiv ℝ u x v * ψ x + u x * fderiv ℝ ψ x v) := by
  classical
  have hval : ∀ x ∈ Q, extMul Q u ψ x = u x * ψ x := fun x hx => by simp [extMul, hx]
  have hsupp : Function.support (extMul Q u ψ) ⊆ tsupport ψ := by
    intro x hx
    by_contra hnot
    apply hx
    have hψ0 : ψ x = 0 := by by_contra hne; exact hnot (subset_tsupport ψ hne)
    simp [extMul, hψ0]
  have hcd : ContDiff ℝ ∞ (extMul Q u ψ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Q
    · have heq : extMul Q u ψ =ᶠ[nhds x] fun y => u y * ψ y :=
        Filter.Eventually.mono (hQ.mem_nhds hx) fun y hy => hval y hy
      exact ((hu.contDiffAt (hQ.mem_nhds hx)).mul hψ_cd.contDiffAt).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport ψ := fun hm => hx (hψ_sub hm)
      have heq : extMul Q u ψ =ᶠ[nhds x] 0 := by
        refine Filter.Eventually.mono ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot) fun y hy => ?_
        have hy0 : ψ y = 0 := by by_contra hne; exact hy (subset_tsupport ψ hne)
        simp [extMul, hy0]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hcs : HasCompactSupport (extMul Q u ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs hsupp
  have hsub : tsupport (extMul Q u ψ) ⊆ Q :=
    (closure_minimal hsupp (isClosed_tsupport ψ)).trans hψ_sub
  have hfd : ∀ x ∈ Q, ∀ v : Fin d → ℝ,
      fderiv ℝ (extMul Q u ψ) x v = fderiv ℝ u x v * ψ x + u x * fderiv ℝ ψ x v := by
    intro x hx v
    have heq : extMul Q u ψ =ᶠ[nhds x] fun y => u y * ψ y :=
      Filter.Eventually.mono (hQ.mem_nhds hx) fun y hy => hval y hy
    have hu_d : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu.contDiffAt (hQ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      (hψ_cd.differentiable (by simp) x).hasFDerivAt
    have hmul := hu_d.fun_mul hψ_d
    rw [heq.fderiv_eq, hmul.fderiv]
    simp [smul_eq_mul]
    ring
  exact ⟨hcd, hcs, hsub, hval, hfd⟩

private lemma exists_integrating_factor {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ m, a m < b m)
    (j : Fin d) {b_fn : (Fin d → ℝ) → ℝ} (hb : ContDiffOn ℝ ∞ b_fn (openCube a b)) :
    ∃ E : (Fin d → ℝ) → ℝ,
      ContDiffOn ℝ ∞ E (openCube a b) ∧
      (∀ x ∈ openCube a b, 0 < E x) ∧
      (∀ x ∈ openCube a b, fderiv ℝ E x (Pi.single j (1 : ℝ)) = -b_fn x * E x) := by
  set Q := openCube a b
  have hQ_open : IsOpen Q := isOpen_openCube a b
  let c : ℝ := (a j + b j) / 2
  have hc_mem : c ∈ Set.Ioo (a j) (b j) := ⟨by dsimp [c]; linarith [hab j], by dsimp [c]; linarith [hab j]⟩
  let K : (Fin d → ℝ) × ℝ → ℝ := fun p =>
    (p.1 j - c) * b_fn (Function.update p.1 j (c + p.2 * (p.1 j - c)))
  have hK_mem : ∀ x ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.update x j (c + t * (x j - c)) ∈ Q := by
    intro x hx t ht m _
    by_cases hm : m = j
    · subst hm
      simp only [Function.update_self, Set.mem_Ioo]
      have hxj : a m < x m ∧ x m < b m := hx m (Set.mem_univ m)
      by_cases hcx : c ≤ x m
      · exact ⟨by nlinarith [ht.1, ht.2, hc_mem.1, hxj.1], by nlinarith [ht.1, ht.2, hc_mem.2, hxj.2]⟩
      · exact ⟨by nlinarith [ht.1, ht.2, hc_mem.1, hxj.1], by nlinarith [ht.1, ht.2, hc_mem.2, hxj.2]⟩
    · simp only [Function.update_of_ne hm]
      exact hx m (Set.mem_univ m)
  have hK_cd : ∀ x ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ K (x, t) := by
    intro x hx t ht
    have hupd_cd : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ =>
        Function.update p.1 j (c + p.2 * (p.1 j - c))) := by
      refine contDiff_pi.mpr fun m => ?_
      by_cases hm : m = j
      · subst hm
        simp only [Function.update_self]
        exact contDiff_const.add
          (contDiff_snd.mul (((contDiff_apply ℝ ℝ m).comp contDiff_fst).sub contDiff_const))
      · simp only [Function.update_of_ne hm]
        exact (contDiff_apply ℝ ℝ m).comp contDiff_fst
    have hb_at : ContDiffAt ℝ ∞ b_fn (Function.update x j (c + t * (x j - c))) :=
      hb.contDiffAt (hQ_open.mem_nhds (hK_mem x hx t ht))
    exact (((contDiff_apply ℝ ℝ j).comp contDiff_fst).sub contDiff_const).contDiffAt.mul
      (hb_at.comp (x, t) hupd_cd.contDiffAt)
  let I : (Fin d → ℝ) → ℝ := fun x => ∫ t in Set.Icc (0 : ℝ) 1, K (x, t)
  have hI_cd : ContDiffOn ℝ ∞ I Q := contDiffOn_integral_Icc hQ_open hK_cd
  have hI_deriv : ∀ x ∈ Q, fderiv ℝ I x (Pi.single j (1 : ℝ)) = b_fn x := by
    intro x hx
    let x' : {m : Fin d // m ≠ j} → ℝ := fun m => x m.1
    have hslice_eq : ∀ s ∈ Set.Ioo (a j) (b j),
        I (joinCoord j s x') = ∫ u in c..s, b_fn (joinCoord j u x') := by
      intro s hs
      have hjoin_upd : ∀ u : ℝ, Function.update (joinCoord j s x') j u = joinCoord j u x' := by
        intro u; ext m; unfold joinCoord; by_cases hm : m = j <;> simp [hm]
      have h1 : I (joinCoord j s x') =
          ∫ t in (0 : ℝ)..1, (s - c) * b_fn (joinCoord j (c + t * (s - c)) x') := by
        dsimp only [I, K]
        rw [intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [joinCoord_apply_self, hjoin_upd]
      rw [h1]
      by_cases hsc : s - c = 0
      · have hs_eq : s = c := by linarith
        subst hs_eq
        simp
      · have hcomp := intervalIntegral.integral_comp_mul_right
          (f := fun v => b_fn (joinCoord j (c + v) x')) hsc (a := (0 : ℝ)) (b := 1)
        have hcomp2 := intervalIntegral.integral_comp_add_left
          (f := fun u => b_fn (joinCoord j u x')) c (a := (0 : ℝ)) (b := s - c)
        simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at hcomp hcomp2
        rw [intervalIntegral.integral_const_mul, hcomp, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hsc, one_mul, hcomp2]
    have hslice_cont : ContinuousOn (fun u => b_fn (joinCoord j u x')) (Set.Ioo (a j) (b j)) := by
      refine hb.continuousOn.comp ?_ fun u hu m _ => ?_
      · exact (continuous_pi fun m => by unfold joinCoord; split_ifs; exact continuous_id; exact continuous_const).continuousOn
      · unfold joinCoord; by_cases hm : m = j
        · subst hm; simpa using hu
        · simpa [hm] using hx m (Set.mem_univ m)
    have hxj : x j ∈ Set.Ioo (a j) (b j) := hx j (Set.mem_univ j)
    have hint_cs : IntervalIntegrable (fun u => b_fn (joinCoord j u x')) volume c (x j) := by
      refine (hslice_cont.mono fun u hu => ?_).intervalIntegrable
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hc_mem.1 h1, lt_of_le_of_lt h2 hxj.2⟩
      · exact ⟨lt_of_lt_of_le hxj.1 h1, lt_of_le_of_lt h2 hc_mem.2⟩
    have hd_rhs : HasDerivAt (fun s => ∫ u in c..s, b_fn (joinCoord j u x')) (b_fn x) (x j) := by
      have hca : ContinuousAt (fun u => b_fn (joinCoord j u x')) (x j) :=
        hslice_cont.continuousAt (isOpen_Ioo.mem_nhds hxj)
      have hjoin_x : joinCoord j (x j) x' = x := joinCoord_split j x
      have hd := intervalIntegral.integral_hasDerivAt_right hint_cs
        (hslice_cont.stronglyMeasurableAtFilter isOpen_Ioo (x j) hxj) hca
      rwa [hjoin_x] at hd
    have hev : (fun s => I (joinCoord j s x')) =ᶠ[nhds (x j)]
        (fun s => ∫ u in c..s, b_fn (joinCoord j u x')) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hxj) hslice_eq
    have hd_lhs : HasDerivAt (fun s => I (joinCoord j s x')) (fderiv ℝ I x (Pi.single j (1 : ℝ))) (x j) := by
      have hfd : HasFDerivAt I (fderiv ℝ I x) (joinCoord j (x j) x') := by
        rw [joinCoord_split]; exact ((hI_cd.contDiffAt (hQ_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt (x j) (hasDerivAt_joinCoord j (x j) x')
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
  let E : (Fin d → ℝ) → ℝ := fun x => Real.exp (-I x)
  refine ⟨E, hI_cd.neg.exp, fun x _ => Real.exp_pos _, fun x hx => ?_⟩
  have hI_fd : HasFDerivAt I (fderiv ℝ I x) x :=
    ((hI_cd.contDiffAt (hQ_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hE_fd : HasFDerivAt E (Real.exp (-I x) • (-fderiv ℝ I x)) x := by
    simpa [E, Function.comp_def] using (Real.hasDerivAt_exp (-I x)).comp_hasFDerivAt x hI_fd.neg
  rw [hE_fd.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, hI_deriv x hx, E]
  ring

private lemma sigma_ae_const_on_cube {d : ℕ} (hd3 : 3 ≤ d)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hWeak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    {a b a₀ b₀ : Fin d → ℝ}
    (hab₀ : ∀ m, a₀ m < b₀ m)
    (hsub_inner : ∀ m, a m < a₀ m ∧ b₀ m < b m)
    (hQ_sub : openCube a b ⊆ Ω)
    {G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hG_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => G x r i) (openCube a b))
    (hG_det : ∀ x ∈ openCube a b, (G x).det ≠ 0)
    {σ : (Fin d → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (openCube a₀ b₀)))
    (hσ_sign : ∀ᵐ x ∂(volume.restrict (openCube a₀ b₀)), σ x = 1 ∨ σ x = -1)
    (hdf_eq : ∀ᵐ x ∂(volume.restrict (openCube a₀ b₀)), df x = σ x • G x) :
    ∃ c₀ : ℝ, σ =ᵐ[volume.restrict (openCube a₀ b₀)] fun _ => c₀ := by
  set Q := openCube a b
  set Q₀ := openCube a₀ b₀
  have hQ_open : IsOpen Q := isOpen_openCube a b
  have hQ₀_open : IsOpen Q₀ := isOpen_openCube a₀ b₀
  have hhab : ∀ m, a m < b m := fun m => by linarith [(hsub_inner m).1, hab₀ m, (hsub_inner m).2]
  have hQ₀_sub_Q : Q₀ ⊆ Q := fun x hx m _ =>
    ⟨lt_trans (hsub_inner m).1 (hx m (Set.mem_univ m)).1,
     lt_trans (hx m (Set.mem_univ m)).2 (hsub_inner m).2⟩
  have hQ₀_closure_sub_Q : closure Q₀ ⊆ Q := by
    have hcl : closure Q₀ ⊆ Set.pi Set.univ fun m => Set.Icc (a₀ m) (b₀ m) :=
      closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
        (isClosed_set_pi fun _ _ => isClosed_Icc)
    exact hcl.trans fun x hx m _ =>
      ⟨lt_of_lt_of_le (hsub_inner m).1 (hx m (Set.mem_univ m)).1,
       lt_of_le_of_lt (hx m (Set.mem_univ m)).2 (hsub_inner m).2⟩
  have hQ₀_comp : IsCompact (closure Q₀) := by
    have hbox : IsCompact (Set.pi Set.univ fun m => Set.Icc (a₀ m) (b₀ m)) :=
      isCompact_univ_pi fun m => isCompact_Icc
    exact hbox.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
        (isClosed_set_pi fun _ _ => isClosed_Icc))
  let H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => (G x)⁻¹
  have hH_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => H x r i) Q := contDiffOn_matrix_inv hG_cd hG_det
  have hHG : ∀ x ∈ Q, H x * G x = 1 := fun x hx =>
    Matrix.nonsing_inv_mul (G x) (isUnit_iff_ne_zero.mpr (hG_det x hx))
  refine ae_eq_const_of_forall_slice_const hab₀ hσ_meas ?_
  intro j
  -- Pick `i ≠ j` (possible since `3 ≤ d`)
  have hex_i : ∃ i : Fin d, i ≠ j := by
    by_cases hj0 : j.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨i, hij⟩ := hex_i
  let b_fn : (Fin d → ℝ) → ℝ := fun x =>
    ∑ r : Fin d,
      (G x r i * fderiv ℝ (fun y => H y i r) x (Pi.single j (1 : ℝ)) -
       G x r j * fderiv ℝ (fun y => H y i r) x (Pi.single i (1 : ℝ)))
  have hb_cd : ContDiffOn ℝ ∞ b_fn Q := by
    refine ContDiffOn.sum fun r _ => ?_
    have hfdH : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => H y i r)) Q := fun x hx =>
      (((hH_cd i r).contDiffAt (hQ_open.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
    have hdH : ∀ k : Fin d, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => H y i r) x (Pi.single k (1 : ℝ))) Q :=
      fun k => hfdH.clm_apply contDiffOn_const
    exact ((hG_cd r i).mul (hdH j)).sub ((hG_cd r j).mul (hdH i))
  obtain ⟨E, hE_cd, hE_pos, hE_deriv⟩ := exists_integrating_factor hhab j hb_cd
  -- `E * σ` is bounded (hence integrable) on `Q₀`
  have hE_bd : ∃ M : ℝ, ∀ x ∈ Q₀, ‖E x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hQ₀_comp.exists_bound_of_continuousOn (hE_cd.continuousOn.mono hQ₀_closure_sub_Q)
    exact ⟨M, fun x hx => hM x (subset_closure hx)⟩
  obtain ⟨ME, hME⟩ := hE_bd
  have hQ₀_fin : volume Q₀ < ⊤ := by
    have hvol : volume Q₀ = ∏ m : Fin d, volume (Set.Ioo (a₀ m) (b₀ m)) := by
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.pi Set.univ fun m => Set.Ioo (a₀ m) (b₀ m)) = _
      exact Measure.pi_pi _ _
    rw [hvol]
    exact ENNReal.prod_lt_top fun m _ => by simp [Real.volume_Ioo]
  have hEσ_int : IntegrableOn (fun x => E x * σ x) Q₀ volume := by
    refine (integrableOn_const (C := max ME 0) hQ₀_fin.ne).mono'
      ((hE_cd.continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet |>.mul hσ_meas) ?_
    filter_upwards [ae_restrict_mem hQ₀_open.measurableSet, hσ_sign] with x hx hsign
    have hσ1 : ‖σ x‖ = 1 := by rcases hsign with h | h <;> simp [h]
    rw [norm_mul, hσ1, mul_one]
    exact (hME x hx).trans (le_max_left _ _)
  -- Prove `∫ x in Q₀, (E x * σ x) * ∂_j ψ x = 0` for all `ψ ∈ C_c^∞(Q₀)`
  have hEσ_weak : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Q₀ →
      ∫ x in Q₀, (E x * σ x) * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) = 0 := by
    intro ψ hψ_cd hψ_cs hψ_sub
    have hterm_zero : ∀ r : Fin d,
        ∫ x in Q₀,
          (df x r i * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single j (1 : ℝ)) -
           df x r j * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single i (1 : ℝ))) = 0 := by
      intro r
      have hu_cd : ContDiffOn ℝ ∞ (fun y => H y i r * E y) Q₀ :=
        ((hH_cd i r).mono hQ₀_sub_Q).mul (hE_cd.mono hQ₀_sub_Q)
      obtain ⟨hφ_cd, hφ_cs, hφ_sub, _, hφ_fd⟩ := extMul_spec hQ₀_open hu_cd hψ_cd hψ_cs hψ_sub
      have hcurl := weak_curl_eq_zero hWeak r i j hφ_cd hφ_cs (hφ_sub.trans (hQ₀_sub_Q.trans hQ_sub))
      have hd_sub : ∀ k : Fin d,
          tsupport (fun y => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) y (Pi.single k (1 : ℝ))) ⊆ Q₀ := by
        intro k
        refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport _)).trans hφ_sub
        by_contra hnot
        have hz : extMul Q₀ (fun y => H y i r * E y) ψ =ᶠ[nhds x] 0 := by
          refine Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy => ?_
          by_contra hne; exact hy (subset_tsupport _ hne)
        exact hx (by dsimp only; rw [hz.fderiv_eq]; simp)
      have hΩ_eq_Q₀ : ∀ k l : Fin d,
          ∫ x in Ω, df x r k * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ)) =
          ∫ x in Q₀, df x r k * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ)) := by
        intro k l
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          hΩ.measurableSet.nullMeasurableSet (hQ₀_sub_Q.trans hQ_sub)
          (Filter.Eventually.of_forall fun x hx => ?_)
        have hnot : x ∉ tsupport (fun y => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) y (Pi.single l (1 : ℝ))) :=
          fun hm => hx.2 (hd_sub l hm)
        have hz : fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ)) = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ hne)
        simp [hz]
      rw [hΩ_eq_Q₀ i j, hΩ_eq_Q₀ j i] at hcurl
      have hint_term : ∀ k l : Fin d,
          IntegrableOn (fun x => df x r k *
            fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) Q₀ volume := by
        intro k l
        have hd_cont : Continuous (fun x => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) :=
          ((hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
        have hd_cs : HasCompactSupport (fun x => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) :=
          HasCompactSupport.of_support_subset_isCompact (hφ_cs.fderiv ℝ) fun x hx =>
            subset_tsupport _ fun h0 => hx (by simp [h0])
        obtain ⟨Md, hMd⟩ := hd_cs.exists_bound_of_continuousOn hd_cont.continuousOn
        obtain ⟨MG, hMG⟩ := hQ₀_comp.exists_bound_of_continuousOn ((hG_cd r k).continuousOn.mono hQ₀_closure_sub_Q)
        have hG_meas : AEStronglyMeasurable (fun x => G x r k) (volume.restrict Q₀) :=
          ((hG_cd r k).continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet
        have hdf_meas : AEStronglyMeasurable (fun x => df x r k) (volume.restrict Q₀) :=
          (hσ_meas.mul hG_meas).congr (hdf_eq.mono fun x hx => by simp [hx])
        refine (integrableOn_const (C := max MG 0 * max Md 0) hQ₀_fin.ne).mono'
          (hdf_meas.mul hd_cont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hQ₀_open.measurableSet, hσ_sign, hdf_eq] with x hx hsign hdfx
        have hσ1 : ‖σ x‖ = 1 := by rcases hsign with h | h <;> simp [h]
        have hd_le : ‖fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))‖ ≤ max Md 0 := by
          by_cases hm : x ∈ tsupport (fun y => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) y (Pi.single l (1 : ℝ)))
          · exact (hMd x hm).trans (le_max_left _ _)
          · have h0 : fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ)) = 0 := by
              by_contra hne; exact hm (subset_tsupport _ hne)
            simp [h0]
        rw [hdfx, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, hσ1, one_mul]
        exact mul_le_mul ((hMG x (subset_closure hx)).trans (le_max_left _ _)) hd_le
          (norm_nonneg _) (le_max_right _ _)
      rw [integral_sub (hint_term i j) (hint_term j i), hcurl, sub_self]
    have hsum0 : ∑ r : Fin d, ∫ x in Q₀,
        (df x r i * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single j (1 : ℝ)) -
         df x r j * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single i (1 : ℝ))) = 0 :=
      Finset.sum_eq_zero fun r _ => hterm_zero r
    -- Swap sum and integral and simplify algebraically using `H * G = 1` and `∂_j E = -b_fn * E`
    have hint_r : ∀ r : Fin d, IntegrableOn (fun x =>
        df x r i * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single j (1 : ℝ)) -
        df x r j * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single i (1 : ℝ))) Q₀ volume := by
      intro r
      have hu_cd : ContDiffOn ℝ ∞ (fun y => H y i r * E y) Q₀ :=
        ((hH_cd i r).mono hQ₀_sub_Q).mul (hE_cd.mono hQ₀_sub_Q)
      obtain ⟨hφ_cd, hφ_cs, _, _, _⟩ := extMul_spec hQ₀_open hu_cd hψ_cd hψ_cs hψ_sub
      have hsub_int : ∀ k l : Fin d, IntegrableOn (fun x =>
          df x r k * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) Q₀ volume := by
        intro k l
        have hd_cont : Continuous (fun x => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) :=
          ((hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
        have hd_cs : HasCompactSupport (fun x => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))) :=
          HasCompactSupport.of_support_subset_isCompact (hφ_cs.fderiv ℝ) fun x hx =>
            subset_tsupport _ fun h0 => hx (by simp [h0])
        obtain ⟨Md, hMd⟩ := hd_cs.exists_bound_of_continuousOn hd_cont.continuousOn
        obtain ⟨MG, hMG⟩ := hQ₀_comp.exists_bound_of_continuousOn ((hG_cd r k).continuousOn.mono hQ₀_closure_sub_Q)
        have hG_meas : AEStronglyMeasurable (fun x => G x r k) (volume.restrict Q₀) :=
          ((hG_cd r k).continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet
        have hdf_meas : AEStronglyMeasurable (fun x => df x r k) (volume.restrict Q₀) :=
          (hσ_meas.mul hG_meas).congr (hdf_eq.mono fun x hx => by simp [hx])
        refine (integrableOn_const (C := max MG 0 * max Md 0) hQ₀_fin.ne).mono'
          (hdf_meas.mul hd_cont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hQ₀_open.measurableSet, hσ_sign, hdf_eq] with x hx hsign hdfx
        have hσ1 : ‖σ x‖ = 1 := by rcases hsign with h | h <;> simp [h]
        have hd_le : ‖fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ))‖ ≤ max Md 0 := by
          by_cases hm : x ∈ tsupport (fun y => fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) y (Pi.single l (1 : ℝ)))
          · exact (hMd x hm).trans (le_max_left _ _)
          · have h0 : fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single l (1 : ℝ)) = 0 := by
              by_contra hne; exact hm (subset_tsupport _ hne)
            simp [h0]
        rw [hdfx, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, hσ1, one_mul]
        exact mul_le_mul ((hMG x (subset_closure hx)).trans (le_max_left _ _)) hd_le
          (norm_nonneg _) (le_max_right _ _)
      exact (hsub_int i j).sub (hsub_int j i)
    rw [← integral_finsetSum _ fun r _ => hint_r r] at hsum0
    rw [← hsum0]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hQ₀_open.measurableSet, hdf_eq] with x hx hdfx
    have hxQ : x ∈ Q := hQ₀_sub_Q hx
    have hpt : ∀ r : Fin d,
        df x r i * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single j (1 : ℝ)) -
        df x r j * fderiv ℝ (extMul Q₀ (fun y => H y i r * E y) ψ) x (Pi.single i (1 : ℝ)) =
        σ x * (
          (H x i r * G x r i) * (fderiv ℝ E x (Pi.single j (1 : ℝ)) * ψ x + E x * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) -
          (H x i r * G x r j) * (fderiv ℝ E x (Pi.single i (1 : ℝ)) * ψ x + E x * fderiv ℝ ψ x (Pi.single i (1 : ℝ))) +
          (G x r i * fderiv ℝ (fun y => H y i r) x (Pi.single j (1 : ℝ)) -
           G x r j * fderiv ℝ (fun y => H y i r) x (Pi.single i (1 : ℝ))) * (E x * ψ x)) := by
      intro r
      have hu_cd : ContDiffOn ℝ ∞ (fun y => H y i r * E y) Q₀ :=
        ((hH_cd i r).mono hQ₀_sub_Q).mul (hE_cd.mono hQ₀_sub_Q)
      obtain ⟨_, _, _, _, hφ_fd⟩ := extMul_spec hQ₀_open hu_cd hψ_cd hψ_cs hψ_sub
      have hHE_fd : ∀ v : Fin d → ℝ,
          fderiv ℝ (fun y => H y i r * E y) x v =
            fderiv ℝ (fun y => H y i r) x v * E x + H x i r * fderiv ℝ E x v := by
        intro v
        have h1 := (((hH_cd i r).contDiffAt (hQ_open.mem_nhds hxQ)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((hE_cd.contDiffAt (hQ_open.mem_nhds hxQ)).differentiableAt (by simp)).hasFDerivAt
        rw [(h1.fun_mul h2).fderiv]
        simp [smul_eq_mul]; ring
      rw [hdfx, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        hφ_fd x hx, hφ_fd x hx, hHE_fd, hHE_fd]
      ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hsum_ii : ∑ r : Fin d, H x i r * G x r i = 1 := by
      have := congrFun (congrFun (hHG x hxQ) i) i
      simpa [Matrix.mul_apply] using this
    have hsum_ij : ∑ r : Fin d, H x i r * G x r j = 0 := by
      have := congrFun (congrFun (hHG x hxQ) i) j
      simpa [Matrix.mul_apply, hij] using this
    rw [hsum_ii, hsum_ij, one_mul, zero_mul, sub_zero]
    change (E x * σ x) * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) =
      σ x * ((fderiv ℝ E x (Pi.single j (1 : ℝ)) * ψ x + E x * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) +
        b_fn x * (E x * ψ x))
    rw [hE_deriv x hxQ]
    ring
  -- Deduce `σ` is a.e. constant on almost every 1D slice along coordinate `j`
  have hEσ_slice := ae_eq_slice_const_of_weak_deriv_zero hab₀ j hEσ_int hEσ_weak
  have hmp := volume_preserving_splitCoord_restrict a₀ b₀ j
  have hmp_symm := hmp.symm (splitCoord j)
  have hσ_swap : ∀ᵐ q ∂((volume.restrict (openCube' a₀ b₀ j)).prod (volume.restrict (Set.Ioo (a₀ j) (b₀ j)))),
      σ (joinCoord j q.2 q.1) = 1 ∨ σ (joinCoord j q.2 q.1) = -1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((hmp_symm.quasiMeasurePreserving.ae hσ_sign).mono fun p hp => by simpa [splitCoord_symm_apply] using hp)
  have hσ_slice_sign := Measure.ae_ae_of_ae_prod hσ_swap
  filter_upwards [ae_restrict_mem (isOpen_openCube' a₀ b₀ j).measurableSet, hEσ_slice, hσ_slice_sign]
    with x' hx' ⟨c, hc⟩ hss
  have hjoin_mem : ∀ s ∈ Set.Ioo (a₀ j) (b₀ j), joinCoord j s x' ∈ Q := fun s hs =>
    hQ₀_sub_Q fun m _ => by
      unfold joinCoord; by_cases hm : m = j
      · subst hm; simpa using hs
      · simpa [hm] using hx' ⟨m, hm⟩ (Set.mem_univ _)
  by_cases hc_pos : 0 < c
  · refine ⟨1, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc, hss] with s hs hcs hsign
    have hEp : 0 < E (joinCoord j s x') := hE_pos _ (hjoin_mem s hs)
    rcases hsign with h1 | hm1
    · exact h1
    · exfalso; rw [hm1] at hcs; nlinarith
  · refine ⟨-1, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc, hss] with s hs hcs hsign
    have hEp : 0 < E (joinCoord j s x') := hE_pos _ (hjoin_mem s hs)
    rcases hsign with h1 | hm1
    · exfalso; rw [h1] at hcs; nlinarith
    · exact hm1

private lemma exists_poincare_potential {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ m, a m < b m)
    {K : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hK_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => K x r i) (openCube a b))
    (hcurl : ∀ x ∈ openCube a b, ∀ r i j : Fin d,
      fderiv ℝ (fun y => K y r i) x (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fun y => K y r j) x (Pi.single i (1 : ℝ))) :
    ∃ F : (Fin d → ℝ) → (Fin d → ℝ),
      ContDiffOn ℝ ∞ F (openCube a b) ∧
      ∀ x ∈ openCube a b, ∀ r i : Fin d,
        fderiv ℝ (fun y => F y r) x (Pi.single i (1 : ℝ)) = K x r i := by
  set Q := openCube a b
  have hQ_open : IsOpen Q := isOpen_openCube a b
  let xc : Fin d → ℝ := fun m => (a m + b m) / 2
  have hxc_mem : xc ∈ Q := fun m _ =>
    ⟨by dsimp [xc]; linarith [hab m], by dsimp [xc]; linarith [hab m]⟩
  have hseg_mem : ∀ x ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) 1, xc + t • (x - xc) ∈ Q := by
    intro x hx t ht m _
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Ioo]
    have h1 : a m < xc m ∧ xc m < b m := hxc_mem m (Set.mem_univ m)
    have h2 : a m < x m ∧ x m < b m := hx m (Set.mem_univ m)
    by_cases hcx : xc m ≤ x m
    · exact ⟨by nlinarith [ht.1, ht.2, h1.1, h2.1], by nlinarith [ht.1, ht.2, h1.2, h2.2]⟩
    · exact ⟨by nlinarith [ht.1, ht.2, h1.1, h2.1], by nlinarith [ht.1, ht.2, h1.2, h2.2]⟩
  let g : Fin d → (Fin d → ℝ) × ℝ → ℝ := fun r p =>
    ∑ m : Fin d, K (xc + p.2 • (p.1 - xc)) r m * (p.1 m - xc m)
  have hg_cd : ∀ r : Fin d, ∀ x ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (g r) (x, t) := by
    intro r x hx t ht
    have hseg_cd : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => xc + p.2 • (p.1 - xc)) :=
      contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
    refine ContDiffAt.sum fun m _ => ?_
    have hKm : ContDiffAt ℝ ∞ (fun y => K y r m) (xc + t • (x - xc)) :=
      (hK_cd r m).contDiffAt (hQ_open.mem_nhds (hseg_mem x hx t ht))
    exact (hKm.comp (x, t) hseg_cd.contDiffAt).mul
      (((contDiff_apply ℝ ℝ m).comp contDiff_fst).sub contDiff_const).contDiffAt
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x r => ∫ t in Set.Icc (0 : ℝ) 1, g r (x, t)
  have hF_coord_cd : ∀ r : Fin d, ContDiffOn ℝ ∞ (fun x => F x r) Q := fun r =>
    contDiffOn_integral_Icc hQ_open (hg_cd r)
  refine ⟨F, contDiffOn_pi.mpr hF_coord_cd, ?_⟩
  intro x hx r i
  -- Differentiate `F (·) r` under the integral sign at `x` in direction `Pi.single i 1`
  obtain ⟨ρ, hρ, _, V, hV_open, hIcc_V, hg_cd1⟩ := exists_ball_contDiffOn_Icc hQ_open (hg_cd r) hx 1
  let g' : (Fin d → ℝ) × ℝ → ((Fin d → ℝ) →L[ℝ] ℝ) := fun p =>
    (fderiv ℝ (g r) p).comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)
  have hg'_cont : ContinuousOn g' (Metric.closedBall x ρ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hf_cont : ContinuousOn (fderiv ℝ (g r)) (Metric.ball x (2 * ρ) ×ˢ V) :=
      hg_cd1.continuousOn_fderiv_of_isOpen (Metric.isOpen_ball.prod hV_open) le_rfl
    refine ContinuousOn.comp
      ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) ((Fin d → ℝ) × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)).continuous.continuousOn
      (hf_cont.mono fun p hp => ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hp.1],
        hIcc_V hp.2⟩) (Set.mapsTo_univ _ _)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x ρ).prod isCompact_Icc).exists_bound_of_continuousOn hg'_cont
  have hg_cont : ContinuousOn (g r) (Metric.closedBall x ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hg_cd1.continuousOn.mono fun p hp =>
      ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hp.1], hIcc_V hp.2⟩
  have hF_fderiv : HasFDerivAt (fun y => F y r) (∫ t in Set.Icc (0 : ℝ) 1, g' (x, t)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (F := fun y t => g r (y, t)) (F' := fun y t => g' (y, t))
      (s := Metric.ball x ρ) (bound := fun _ => M)
      (Metric.ball_mem_nhds x hρ) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.mono (Metric.ball_mem_nhds x hρ) fun y hy => ?_
      exact (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.ball_subset_closedBall hy, ht⟩)).aestronglyMeasurable measurableSet_Icc
    · exact (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.mem_closedBall_self hρ.le, ht⟩)).integrableOn_Icc
    · exact (hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.mem_closedBall_self hρ.le, ht⟩)).aestronglyMeasurable measurableSet_Icc
    · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => ?_
      exact hM (y, t) ⟨Metric.ball_subset_closedBall hy, ht⟩
    · exact integrableOn_const (by simp)
    · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => ?_
      have hmem : (y, t) ∈ Metric.ball x (2 * ρ) ×ˢ V :=
        ⟨by rw [Metric.mem_ball]; linarith [Metric.mem_ball.mp hy], hIcc_V ht⟩
      have hd := ((hg_cd1.contDiffAt ((Metric.isOpen_ball.prod hV_open).mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt
      exact hd.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) t y))
  rw [hF_fderiv.fderiv]
  have hint_g' : IntegrableOn (fun t => g' (x, t)) (Set.Icc (0 : ℝ) 1) volume :=
    (hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨Metric.mem_closedBall_self hρ.le, ht⟩)).integrableOn_Icc
  have heval_int : (∫ t in Set.Icc (0 : ℝ) 1, g' (x, t)) (Pi.single i (1 : ℝ)) =
      ∫ t in Set.Icc (0 : ℝ) 1, g' (x, t) (Pi.single i (1 : ℝ)) := by
    let ev : (((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
    exact (ev.integral_comp_comm hint_g').symm
  rw [heval_int]
  -- Compute `g' (x, t) (Pi.single i 1)` = `d/dt [t * K (xc + t • (x - xc)) r i]`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g' (x, t) (Pi.single i (1 : ℝ)) =
        K (xc + t • (x - xc)) r i +
          t * ∑ m : Fin d,
            fderiv ℝ (fun y => K y r i) (xc + t • (x - xc)) (Pi.single m (1 : ℝ)) * (x m - xc m) := by
    intro t ht
    have hd_pair : HasFDerivAt (fun y => g r (y, t)) (g' (x, t)) x := by
      have hd := ((hg_cd r x hx t ht).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
    have hd_sum : HasFDerivAt (fun y => g r (y, t))
        (∑ m : Fin d,
          ((x m - xc m) •
            ((fderiv ℝ (fun z => K z r m) (xc + t • (x - xc))).comp
              (t • ContinuousLinearMap.id ℝ (Fin d → ℝ))) +
           K (xc + t • (x - xc)) r m • ContinuousLinearMap.proj m)) x := by
      refine HasFDerivAt.fun_sum fun m _ => ?_
      have hK_d : HasFDerivAt (fun z => K z r m) (fderiv ℝ (fun z => K z r m) (xc + t • (x - xc)))
          (xc + t • (x - xc)) :=
        (((hK_cd r m).contDiffAt (hQ_open.mem_nhds (hseg_mem x hx t ht))).differentiableAt (by simp)).hasFDerivAt
      have hlin_d : HasFDerivAt (fun y : Fin d → ℝ => xc + t • (y - xc))
          (t • ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
        have h1 : HasFDerivAt (fun y : Fin d → ℝ => y - xc) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x :=
          (hasFDerivAt_id x).sub_const xc
        simpa using (h1.const_smul t).const_add xc
      have hcoord_d : HasFDerivAt (fun y : Fin d → ℝ => y m - xc m)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m).hasFDerivAt).sub_const (xc m)
      have hmul := (hK_d.comp x hlin_d).fun_mul hcoord_d
      simpa [add_comm] using hmul
    have huniq := hd_pair.unique hd_sum
    rw [huniq]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      map_smul]
    rw [Finset.sum_add_distrib]
    have hterm1 : ∑ m : Fin d, K (xc + t • (x - xc)) r m * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) m) =
        K (xc + t • (x - xc)) r i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [Pi.single_eq_of_ne hm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hterm2 : ∑ m : Fin d, (x m - xc m) *
        (t * fderiv ℝ (fun z => K z r m) (xc + t • (x - xc)) (Pi.single i (1 : ℝ))) =
        t * ∑ m : Fin d,
          fderiv ℝ (fun z => K z r i) (xc + t • (x - xc)) (Pi.single m (1 : ℝ)) * (x m - xc m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcurl (xc + t • (x - xc)) (hseg_mem x hx t ht) r m i]
      ring
    linarith
  have hderiv_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => s * K (xc + s • (x - xc)) r i)
        (g' (x, t) (Pi.single i (1 : ℝ))) t := by
    intro t ht
    rw [hpt t ht]
    have hK_d : HasFDerivAt (fun z => K z r i) (fderiv ℝ (fun z => K z r i) (xc + t • (x - xc)))
        (xc + t • (x - xc)) :=
      (((hK_cd r i).contDiffAt (hQ_open.mem_nhds (hseg_mem x hx t ht))).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => xc + s • (x - xc)) (x - xc) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - xc)).const_add xc
    have hcomp := hK_d.comp_hasDerivAt t hline
    have hmul := (hasDerivAt_id t).fun_mul hcomp
    have hdecomp : x - xc = ∑ m : Fin d, (x m - xc m) • Pi.single m (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hfd_exp : fderiv ℝ (fun z => K z r i) (xc + t • (x - xc)) (x - xc) =
        ∑ m : Fin d, fderiv ℝ (fun z => K z r i) (xc + t • (x - xc)) (Pi.single m (1 : ℝ)) * (x m - xc m) := by
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hfd_exp] at hmul
    simpa [one_mul, add_comm] using hmul
  have hint_ftc : IntervalIntegrable (fun t => g' (x, t) (Pi.single i (1 : ℝ))) volume 0 1 := by
    have hcont : ContinuousOn (fun t => g' (x, t) (Pi.single i (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
      (hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.mem_closedBall_self hρ.le, ht⟩)).clm_apply continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv_t t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hint_ftc]
  simp

private lemma exists_local_smooth_rep {d k : ℕ}
    (hk_even : Even k) (hd3 : 3 ≤ d) (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {M : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hdf_lp : ∀ r i : Fin d, MemLp (fun x => df x r i) (ENNReal.ofReal p) (volume.restrict Ω))
    (hWeak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    (hdet : ∀ᵐ x ∂(volume.restrict Ω), 0 < (df x).det)
    (hM_smooth : ∀ I J, ContDiffOn ℝ ∞ (fun x => M x I J) Ω)
    (hM_det : ∀ x ∈ Ω, (M x).det ≠ 0)
    (hM_eq : ∀ᵐ x ∂(volume.restrict Ω), compoundMatrix (df x) = M x)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ Ω) :
    ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ∃ F : (Fin d → ℝ) → (Fin d → ℝ), ContDiffOn ℝ ∞ F U ∧ f =ᵐ[volume.restrict U] F := by
  obtain ⟨δ, hδ, hQ_sub, hGood⟩ := exists_good_openCube hk2 hkd hΩ hM_smooth hM_det hx₀
  let a : Fin d → ℝ := fun m => x₀ m - δ
  let b : Fin d → ℝ := fun m => x₀ m + δ
  let a₀ : Fin d → ℝ := fun m => x₀ m - δ / 2
  let b₀ : Fin d → ℝ := fun m => x₀ m + δ / 2
  set Q := openCube a b
  set Q₀ := openCube a₀ b₀
  have hab₀ : ∀ m, a₀ m < b₀ m := fun m => by dsimp [a₀, b₀]; linarith
  have hsub_inner : ∀ m, a m < a₀ m ∧ b₀ m < b m := fun m => by
    dsimp [a, b, a₀, b₀]; exact ⟨by linarith, by linarith⟩
  have hQ_open : IsOpen Q := isOpen_openCube a b
  have hQ₀_open : IsOpen Q₀ := isOpen_openCube a₀ b₀
  have hQ₀_sub_Q : Q₀ ⊆ Q := fun x hx m _ =>
    ⟨lt_trans (hsub_inner m).1 (hx m (Set.mem_univ m)).1,
     lt_trans (hx m (Set.mem_univ m)).2 (hsub_inner m).2⟩
  have hx₀_mem : x₀ ∈ Q₀ := fun m _ => by dsimp [a₀, b₀]; exact ⟨by linarith, by linarith⟩
  have hQ_ne : Q.Nonempty := ⟨x₀, hQ₀_sub_Q hx₀_mem⟩
  -- Pick one point `x₁ ∈ Q` where `0 < (df x₁).det` and `compoundMatrix (df x₁) = M x₁`
  have hQ_ae : ∀ᵐ x ∂(volume.restrict Q), x ∈ Q ∧ 0 < (df x).det ∧ compoundMatrix (df x) = M x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hQ_sub hdet
    have h2 := ae_restrict_of_ae_restrict_of_subset hQ_sub hM_eq
    filter_upwards [ae_restrict_mem hQ_open.measurableSet, h1, h2] with x hx h1x h2x
    exact ⟨hx, h1x, h2x⟩
  have hQ_pos : volume Q ≠ 0 := (hQ_open.measure_pos volume hQ_ne).ne'
  have _ : NeZero (volume.restrict Q) := ⟨by simp [hQ_pos]⟩
  obtain ⟨x₁, hx₁_Q, hx₁_det, hx₁_M⟩ := hQ_ae.exists
  -- Define smooth invertible local lift `G(x) = df x₁ * baseLift ((M x₁)⁻¹ * M x)` on `Q`
  let N : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ := fun x => (M x₁)⁻¹ * M x
  have hN_cd : ∀ I J, ContDiffOn ℝ ∞ (fun x => N x I J) Q :=
    contDiffOn_matrix_mul (fun _ _ => contDiffOn_const) (fun I J => (hM_smooth I J).mono hQ_sub)
  have hN_good : ∀ x ∈ Q, GoodCompound hk2 hkd (N x) := fun x hx => hGood x₁ hx₁_Q x hx
  let G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => df x₁ * baseLift hk2 hkd (N x)
  have hG_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => G x r i) Q :=
    contDiffOn_matrix_mul (fun _ _ => contDiffOn_const) (contDiffOn_baseLift hk2 hkd hN_cd hN_good)
  have hG_det : ∀ x ∈ Q, (G x).det ≠ 0 := fun x hx => by
    rw [Matrix.det_mul]
    exact mul_ne_zero hx₁_det.ne' (baseLift_det_ne_zero hk2 hkd (hN_good x hx))
  -- Define explicit measurable sign function `σ x = (df x * (G x)⁻¹) 0 0`
  let σ : (Fin d → ℝ) → ℝ := fun x => (df x * (G x)⁻¹) ⟨0, by omega⟩ ⟨0, by omega⟩
  have hGinv_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ r i) Q := contDiffOn_matrix_inv hG_cd hG_det
  have hσ_meas : AEStronglyMeasurable σ (volume.restrict Q₀) := by
    have hfun : σ = fun x => ∑ r : Fin d, df x ⟨0, by omega⟩ r * (G x)⁻¹ r ⟨0, by omega⟩ := by
      ext x; simp [σ, Matrix.mul_apply]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun r _ => ?_
    exact ((hdf_lp ⟨0, by omega⟩ r).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hQ₀_sub_Q.trans hQ_sub) le_rfl)).mul
      (((hGinv_cd r ⟨0, by omega⟩).continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet)
  have hσ_and_df : ∀ᵐ x ∂(volume.restrict Q₀), (σ x = 1 ∨ σ x = -1) ∧ df x = σ x • G x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (hQ₀_sub_Q.trans hQ_sub) hM_eq
    filter_upwards [ae_restrict_mem hQ₀_open.measurableSet, h1] with x hx hMx
    have hxQ : x ∈ Q := hQ₀_sub_Q hx
    let C := (df x₁)⁻¹ * df x
    have hC_comp : compoundMatrix (k := k) C = N x := by
      rw [compoundMatrix_mul, (compoundMatrix_inv (k := k) hx₁_det.ne').2, hx₁_M, hMx]
    have hC_good : GoodCompound hk2 hkd (compoundMatrix (k := k) C) := by
      rw [hC_comp]; exact hN_good x hxQ
    obtain ⟨s, hs, hCs⟩ := exists_sign_eq_baseLift hk_even hk2 hkd C hC_good
    have hdfx : df x = s • G x := by
      have hunit : IsUnit (df x₁).det := isUnit_iff_ne_zero.mpr hx₁_det.ne'
      calc df x = df x₁ * C := by
              dsimp [C]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
        _ = df x₁ * (s • baseLift hk2 hkd (N x)) := by rw [hCs, hC_comp]
        _ = s • G x := by rw [Matrix.mul_smul]
    have hσ_eq_s : σ x = s := by
      have hunitG : IsUnit (G x).det := isUnit_iff_ne_zero.mpr (hG_det x hxQ)
      dsimp only [σ]
      rw [hdfx, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hunitG, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hσ_eq_s]
    exact ⟨hs, hdfx⟩
  obtain ⟨c₀, hc₀⟩ := sigma_ae_const_on_cube hd3 hΩ hWeak hab₀ hsub_inner hQ_sub hG_cd hG_det
    hσ_meas (hσ_and_df.mono fun _ h => h.1) (hσ_and_df.mono fun _ h => h.2)
  let K : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => c₀ • G x
  have hK_cd : ∀ r i, ContDiffOn ℝ ∞ (fun x => K x r i) Q₀ := fun r i =>
    contDiffOn_const.mul ((hG_cd r i).mono hQ₀_sub_Q)
  have hdf_K : ∀ᵐ x ∂(volume.restrict Q₀), df x = K x := by
    filter_upwards [hσ_and_df, hc₀] with x h1 h2
    rw [h1.2, h2]
  -- `K` is curl-free on `Q₀`
  have hK_curl : ∀ x ∈ Q₀, ∀ r i j : Fin d,
      fderiv ℝ (fun y => K y r i) x (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fun y => K y r j) x (Pi.single i (1 : ℝ)) := by
    have hQ₀_closure_sub_Q : closure Q₀ ⊆ Q := by
      have hcl : closure Q₀ ⊆ Set.pi Set.univ fun m => Set.Icc (a₀ m) (b₀ m) :=
        closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
          (isClosed_set_pi fun _ _ => isClosed_Icc)
      exact hcl.trans fun x hx m _ =>
        ⟨lt_of_lt_of_le (hsub_inner m).1 (hx m (Set.mem_univ m)).1,
         lt_of_le_of_lt (hx m (Set.mem_univ m)).2 (hsub_inner m).2⟩
    have hQ₀_comp : IsCompact (closure Q₀) :=
      (isCompact_univ_pi fun m => isCompact_Icc (a := a₀ m) (b := b₀ m)).of_isClosed_subset
        isClosed_closure
        (closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
          (isClosed_set_pi fun _ _ => isClosed_Icc))
    have hQ₀_fin : volume Q₀ < ⊤ := by
      have hvol : volume Q₀ = ∏ m : Fin d, volume (Set.Ioo (a₀ m) (b₀ m)) := by
        change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
        exact Measure.pi_pi _ _
      rw [hvol]
      exact ENNReal.prod_lt_top fun m _ => by simp [Real.volume_Ioo]
    intro x hx r i j
    let D : (Fin d → ℝ) → ℝ := fun y =>
      fderiv ℝ (fun z => K z r i) y (Pi.single j (1 : ℝ)) -
      fderiv ℝ (fun z => K z r j) y (Pi.single i (1 : ℝ))
    have hD_cd_Q : ContDiffOn ℝ ∞ D Q := by
      have hK_Q : ∀ s l, ContDiffOn ℝ ∞ (fun y => K y s l) Q := fun s l =>
        contDiffOn_const.mul (hG_cd s l)
      have hdK : ∀ l m, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun z => K z r l) y (Pi.single m (1 : ℝ))) Q :=
        fun l m => by
          have hfdK : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => K z r l)) Q := fun y hy =>
            (((hK_Q r l).contDiffAt (hQ_open.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
          exact hfdK.clm_apply contDiffOn_const
      exact (hdK i j).sub (hdK j i)
    have hD_int : IntegrableOn D Q₀ volume := by
      obtain ⟨MD, hMD⟩ := hQ₀_comp.exists_bound_of_continuousOn (hD_cd_Q.continuousOn.mono hQ₀_closure_sub_Q)
      refine (integrableOn_const (C := max MD 0) hQ₀_fin.ne).mono'
        ((hD_cd_Q.continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet) ?_
      filter_upwards [ae_restrict_mem hQ₀_open.measurableSet] with y hy
      exact (hMD y (subset_closure hy)).trans (le_max_left _ _)
    have hD_ae : D =ᵐ[volume.restrict Q₀] 0 := by
      refine ae_eq_zero_of_integral_mul_smooth_eq_zero hQ₀_open hD_int ?_
      intro φ hφ_cd hφ_cs hφ_sub
      have hcurl := weak_curl_eq_zero hWeak r i j hφ_cd hφ_cs (hφ_sub.trans (hQ₀_sub_Q.trans hQ_sub))
      have hd_sub : ∀ l : Fin d, tsupport (fun y => fderiv ℝ φ y (Pi.single l (1 : ℝ))) ⊆ Q₀ := by
        intro l
        refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)).trans hφ_sub
        by_contra hnot
        have hz : φ =ᶠ[nhds y] 0 := by
          refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun z hz => ?_
          by_contra hne; exact hz (subset_tsupport φ hne)
        exact hy (by dsimp only; rw [hz.fderiv_eq]; simp)
      have hΩ_eq : ∀ s l : Fin d,
          ∫ y in Ω, df y r s * fderiv ℝ φ y (Pi.single l (1 : ℝ)) =
          ∫ y in Q₀, K y r s * fderiv ℝ φ y (Pi.single l (1 : ℝ)) := by
        intro s l
        have h1 : ∫ y in Ω, df y r s * fderiv ℝ φ y (Pi.single l (1 : ℝ)) =
            ∫ y in Q₀, df y r s * fderiv ℝ φ y (Pi.single l (1 : ℝ)) := by
          refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            hΩ.measurableSet.nullMeasurableSet (hQ₀_sub_Q.trans hQ_sub)
            (Filter.Eventually.of_forall fun y hy => ?_)
          have hnot : y ∉ tsupport (fun z => fderiv ℝ φ z (Pi.single l (1 : ℝ))) := fun hm => hy.2 (hd_sub l hm)
          have hz : fderiv ℝ φ y (Pi.single l (1 : ℝ)) = 0 := by
            by_contra hne; exact hnot (subset_tsupport _ hne)
          simp [hz]
        rw [h1]
        refine integral_congr_ae (hdf_K.mono fun y hy => by dsimp only; rw [hy])
      rw [hΩ_eq i j, hΩ_eq j i] at hcurl
      have hibp1 := integral_mul_partialDeriv_eq_neg hab₀ j (hK_cd r i) hφ_cd hφ_cs hφ_sub
      have hibp2 := integral_mul_partialDeriv_eq_neg hab₀ i (hK_cd r j) hφ_cd hφ_cs hφ_sub
      have hDφ : (fun y => D y * φ y) = fun y =>
          fderiv ℝ (fun z => K z r i) y (Pi.single j (1 : ℝ)) * φ y -
          fderiv ℝ (fun z => K z r j) y (Pi.single i (1 : ℝ)) * φ y := by
        ext y; simp only [D]; ring
      have hint_part : ∀ s l : Fin d,
          IntegrableOn (fun y => fderiv ℝ (fun z => K z r s) y (Pi.single l (1 : ℝ)) * φ y) Q₀ volume := by
        intro s l
        obtain ⟨Mφ, hMφ⟩ := hφ_cs.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
        have hK_Q_s : ContDiffOn ℝ ∞ (fun z => K z r s) Q := contDiffOn_const.mul (hG_cd r s)
        have hfdK_Q : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => K z r s)) Q := fun y hy =>
          ((hK_Q_s.contDiffAt (hQ_open.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
        have hdK_Q : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun z => K z r s) y (Pi.single l (1 : ℝ))) Q :=
          hfdK_Q.clm_apply contDiffOn_const
        obtain ⟨MK, hMK⟩ := hQ₀_comp.exists_bound_of_continuousOn (hdK_Q.continuousOn.mono hQ₀_closure_sub_Q)
        refine (integrableOn_const (C := max MK 0 * max Mφ 0) hQ₀_fin.ne).mono'
          (((hdK_Q.continuousOn.mono hQ₀_sub_Q).aestronglyMeasurable hQ₀_open.measurableSet).mul
            hφ_cd.continuous.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hQ₀_open.measurableSet] with y hy
        have hφ_le : ‖φ y‖ ≤ max Mφ 0 := by
          by_cases hm : y ∈ tsupport φ
          · exact (hMφ y hm).trans (le_max_left _ _)
          · have h0 : φ y = 0 := by by_contra hne; exact hm (subset_tsupport _ hne)
            simp [h0]
        rw [norm_mul]
        exact mul_le_mul ((hMK y (subset_closure hy)).trans (le_max_left _ _)) hφ_le
          (norm_nonneg _) (le_max_right _ _)
      rw [hDφ, integral_sub (hint_part i j) (hint_part j i)]
      linarith
    -- Continuous `D` vanishing a.e. on open `Q₀` vanishes everywhere on `Q₀`
    have hDx : D x = 0 := by
      by_contra hne
      have hcont : ContinuousAt D x := (hD_cd_Q.continuousOn.mono hQ₀_sub_Q).continuousAt (hQ₀_open.mem_nhds hx)
      have hev : ∀ᶠ y in nhds x, y ∈ Q₀ ∧ D y ≠ 0 :=
        Filter.Eventually.and (hQ₀_open.mem_nhds hx) (hcont.eventually_ne hne)
      obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.mp hev
      have hV_pos : volume V ≠ 0 := (hV_open.measure_pos volume ⟨x, hxV⟩).ne'
      have hV_sub_Q₀ : V ⊆ Q₀ := fun y hy => (hV_sub y hy).1
      have hV_ae := ae_restrict_of_ae_restrict_of_subset hV_sub_Q₀ hD_ae
      have _ : NeZero (volume.restrict V) := ⟨by simp [hV_pos]⟩
      obtain ⟨y, hyV, hy0⟩ := (Filter.Eventually.and (ae_restrict_mem hV_open.measurableSet) hV_ae).exists
      exact (hV_sub y hyV).2 hy0
    dsimp only [D] at hDx
    linarith
  -- Construct smooth Poincaré potential `F_Q` on `Q₀` with `∂_i F_Q r = K r i`
  obtain ⟨F_Q, hFQ_cd, hFQ_deriv⟩ := exists_poincare_potential hab₀ hK_cd hK_curl
  -- Shrink to `Q₁ := openCube (x₀ - δ / 4) (x₀ + δ / 4)` so `closure Q₁ ⊆ Q₀` is compact
  let a₁ : Fin d → ℝ := fun m => x₀ m - δ / 4
  let b₁ : Fin d → ℝ := fun m => x₀ m + δ / 4
  set Q₁ := openCube a₁ b₁
  have hab₁ : ∀ m, a₁ m < b₁ m := fun m => by dsimp [a₁, b₁]; linarith
  have hQ₁_open : IsOpen Q₁ := isOpen_openCube a₁ b₁
  have hx₀_Q₁ : x₀ ∈ Q₁ := fun m _ => by dsimp [a₁, b₁]; exact ⟨by linarith, by linarith⟩
  have hQ₁_sub_Q₀ : Q₁ ⊆ Q₀ := fun x hx m _ =>
    ⟨by have h := (hx m (Set.mem_univ m)).1; dsimp [a₁, a₀] at *; linarith,
     by have h := (hx m (Set.mem_univ m)).2; dsimp [b₁, b₀] at *; linarith⟩
  have hQ₁_sub_Ω : Q₁ ⊆ Ω := hQ₁_sub_Q₀.trans (hQ₀_sub_Q.trans hQ_sub)
  have hQ₁_closure_sub_Q₀ : closure Q₁ ⊆ Q₀ := by
    have hcl : closure Q₁ ⊆ Set.pi Set.univ fun m => Set.Icc (a₁ m) (b₁ m) :=
      closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
        (isClosed_set_pi fun _ _ => isClosed_Icc)
    exact hcl.trans fun x hx m _ =>
      ⟨by have h := (hx m (Set.mem_univ m)).1; dsimp [a₁, a₀] at *; linarith,
       by have h := (hx m (Set.mem_univ m)).2; dsimp [b₁, b₀] at *; linarith⟩
  have hQ₁_comp : IsCompact (closure Q₁) :=
    (isCompact_univ_pi fun m => isCompact_Icc (a := a₁ m) (b := b₁ m)).of_isClosed_subset
      isClosed_closure
      (closure_minimal (fun x hx m _ => ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩)
        (isClosed_set_pi fun _ _ => isClosed_Icc))
  have hQ₁_fin : volume Q₁ < ⊤ := by
    have hvol : volume Q₁ = ∏ m : Fin d, volume (Set.Ioo (a₁ m) (b₁ m)) := by
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
      exact Measure.pi_pi _ _
    rw [hvol]
    exact ENNReal.prod_lt_top fun m _ => by simp [Real.volume_Ioo]
  have hFQ_int : ∀ r : Fin d, IntegrableOn (fun x => F_Q x r) Q₁ volume := by
    intro r
    have hcd_r : ContDiffOn ℝ ∞ (fun x => F_Q x r) Q₀ := (contDiffOn_pi.mp hFQ_cd) r
    obtain ⟨MF, hMF⟩ := hQ₁_comp.exists_bound_of_continuousOn (hcd_r.continuousOn.mono hQ₁_closure_sub_Q₀)
    refine (integrableOn_const (C := max MF 0) hQ₁_fin.ne).mono'
      ((hcd_r.continuousOn.mono hQ₁_sub_Q₀).aestronglyMeasurable hQ₁_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hQ₁_open.measurableSet] with y hy
    exact (hMF y (subset_closure hy)).trans (le_max_left _ _)
  have hf_int : ∀ r : Fin d, IntegrableOn (fun x => f x r) Q₁ volume := by
    intro r
    have hlp_Q₁ : MemLp f (ENNReal.ofReal p) (volume.restrict Q₁) :=
      hf_lp.mono_measure (Measure.restrict_mono hQ₁_sub_Ω le_rfl)
    have hlp_r : MemLp (fun x => f x r) (ENNReal.ofReal p) (volume.restrict Q₁) :=
      hlp_Q₁.mono ((continuous_apply r).comp_aestronglyMeasurable hlp_Q₁.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => norm_le_pi_norm (f x) r)
    have _ : IsFiniteMeasure (volume.restrict Q₁) := ⟨by simp [hQ₁_fin]⟩
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    exact hlp_r.integrable hp1
  have hdiff_const : ∀ r : Fin d, ∃ c : ℝ, (fun x => f x r - F_Q x r) =ᵐ[volume.restrict Q₁] fun _ => c := by
    intro r
    have hh_int : IntegrableOn (fun x => f x r - F_Q x r) Q₁ volume := (hf_int r).sub (hFQ_int r)
    refine ae_eq_const_of_forall_slice_const hab₁ hh_int.aestronglyMeasurable fun j =>
      ae_eq_slice_const_of_weak_deriv_zero hab₁ j hh_int ?_
    intro φ hφ_cd hφ_cs hφ_sub
    have hd_sub : tsupport (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) ⊆ Q₁ := by
      refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport φ)).trans hφ_sub
      by_contra hnot
      have hz : φ =ᶠ[nhds y] 0 := by
        refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun z hz => ?_
        by_contra hne; exact hz (subset_tsupport φ hne)
      exact hy (by dsimp only; rw [hz.fderiv_eq]; simp)
    have hd_cont : Continuous (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) :=
      (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd_cs : HasCompactSupport (fun y => fderiv ℝ φ y (Pi.single j (1 : ℝ))) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs fun y hy => by
        by_contra hnot
        have hz : φ =ᶠ[nhds y] 0 := by
          refine Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun z hz => ?_
          by_contra hne; exact hz (subset_tsupport φ hne)
        exact hy (by dsimp only; rw [hz.fderiv_eq]; simp)
    obtain ⟨Md, hMd⟩ := hd_cs.exists_bound_of_continuousOn hd_cont.continuousOn
    have hbd_dφ : ∀ y, ‖fderiv ℝ φ y (Pi.single j (1 : ℝ))‖ ≤ max Md 0 := fun y => by
      by_cases hm : y ∈ tsupport (fun z => fderiv ℝ φ z (Pi.single j (1 : ℝ)))
      · exact (hMd y hm).trans (le_max_left _ _)
      · have h0 : fderiv ℝ φ y (Pi.single j (1 : ℝ)) = 0 := by
          by_contra hne; exact hm (subset_tsupport _ hne)
        simp [h0]
    have hmul_int : ∀ g : (Fin d → ℝ) → ℝ, IntegrableOn g Q₁ volume →
        IntegrableOn (fun y => g y * fderiv ℝ φ y (Pi.single j (1 : ℝ))) Q₁ volume := fun g hg => by
      refine (hg.norm.const_mul (max Md 0)).mono'
        (hg.aestronglyMeasurable.mul hd_cont.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd_dφ y) (norm_nonneg _)
    have hsub_eq : (fun y => (f y r - F_Q y r) * fderiv ℝ φ y (Pi.single j (1 : ℝ))) =
        fun y => f y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) -
          F_Q y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) := by ext y; ring
    rw [hsub_eq, integral_sub (hmul_int _ (hf_int r)) (hmul_int _ (hFQ_int r))]
    have hf_eq : ∫ y in Q₁, f y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) =
        -∫ y in Q₁, K y r j * φ y := by
      have h1 : ∫ y in Q₁, f y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) =
          ∫ y in Ω, f y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) := by
        symm
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          hΩ.measurableSet.nullMeasurableSet hQ₁_sub_Ω
          (Filter.Eventually.of_forall fun y hy => ?_)
        have hnot : y ∉ tsupport (fun z => fderiv ℝ φ z (Pi.single j (1 : ℝ))) := fun hm => hy.2 (hd_sub hm)
        have hz : fderiv ℝ φ y (Pi.single j (1 : ℝ)) = 0 := by
          by_contra hne; exact hnot (subset_tsupport _ hne)
        simp [hz]
      rw [h1, hWeak r j φ hφ_cd hφ_cs (hφ_sub.trans hQ₁_sub_Ω)]
      have h2 : ∫ y in Ω, df y r j * φ y = ∫ y in Q₁, df y r j * φ y := by
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          hΩ.measurableSet.nullMeasurableSet hQ₁_sub_Ω
          (Filter.Eventually.of_forall fun y hy => ?_)
        have hnot : y ∉ tsupport φ := fun hm => hy.2 (hφ_sub hm)
        have hz : φ y = 0 := by by_contra hne; exact hnot (subset_tsupport _ hne)
        simp [hz]
      rw [h2]
      congr 1
      refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hQ₁_sub_Q₀ hdf_K).mono fun y hy => ?_)
      dsimp only
      rw [hy]
    have hFQ_eq : ∫ y in Q₁, F_Q y r * fderiv ℝ φ y (Pi.single j (1 : ℝ)) =
        -∫ y in Q₁, K y r j * φ y := by
      rw [integral_mul_partialDeriv_eq_neg hab₁ j (((contDiffOn_pi.mp hFQ_cd) r).mono hQ₁_sub_Q₀)
        hφ_cd hφ_cs hφ_sub]
      congr 1
      refine setIntegral_congr_fun hQ₁_open.measurableSet fun y hy => ?_
      rw [hFQ_deriv y (hQ₁_sub_Q₀ hy) r j]
    rw [hf_eq, hFQ_eq, sub_self]
  choose v hv using hdiff_const
  refine ⟨Q₁, hQ₁_open, hx₀_Q₁, hQ₁_sub_Ω, fun x r => F_Q x r + v r, ?_, ?_⟩
  · refine contDiffOn_pi.mpr fun r => ?_
    exact (((contDiffOn_pi.mp hFQ_cd) r).mono hQ₁_sub_Q₀).add contDiffOn_const
  · have hall : ∀ᵐ x ∂(volume.restrict Q₁), ∀ r : Fin d, f x r - F_Q x r = v r := ae_all_iff.mpr hv
    filter_upwards [hall] with x hx
    ext r
    linarith [hx r]

private lemma main_proof :
    ∀ (d k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
      (f : (Fin d → ℝ) → (Fin d → ℝ))
      (df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (M : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ),
      Even d →
      Even k →
      3 ≤ d →
      2 ≤ k →
      k ≤ d - 1 →
      1 ≤ p →
      IsOpen Ω →
      MemLp f (ENNReal.ofReal p) (volume.restrict Ω) →
      (∀ r i : Fin d, MemLp (fun x => df x r i) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
          -∫ x in Ω, df x r i * φ x) →
      (∀ᵐ x ∂(volume.restrict Ω), 0 < (df x).det) →
      (∀ I J : MinorIdx d k, ContDiffOn ℝ ∞ (fun x => M x I J) Ω) →
      (∀ x ∈ Ω, (M x).det ≠ 0) →
      (∀ᵐ x ∂(volume.restrict Ω), compoundMatrix (df x) = M x) →
      ∃ F : (Fin d → ℝ) → (Fin d → ℝ),
        ContDiffOn ℝ ∞ F Ω ∧ f =ᵐ[volume.restrict Ω] F := by
  intro d k p Ω f df M _hd_even hk_even hd3 hk2 hkd hp hΩ hf_lp hdf_lp hWeak hdet hM_smooth hM_det hM_eq
  classical
  have hloc : ∀ x : Ω, ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x.1 ∈ U ∧ U ⊆ Ω ∧
      ∃ F : (Fin d → ℝ) → (Fin d → ℝ), ContDiffOn ℝ ∞ F U ∧ f =ᵐ[volume.restrict U] F :=
    fun x => exists_local_smooth_rep hk_even hd3 hk2 hkd hp hΩ hf_lp hdf_lp hWeak hdet hM_smooth hM_det hM_eq x.2
  choose U hU_open hU_mem hU_sub hF_ex using hloc
  choose Floc hFloc_cd hFloc_ae using hF_ex
  -- Local smooth representatives agree everywhere on open overlaps
  have hoverlap : ∀ (a b : Ω) (z : Fin d → ℝ), z ∈ U a → z ∈ U b → Floc a z = Floc b z := by
    intro a b z hza hzb
    by_contra hne
    have hcont_a : ContinuousAt (Floc a) z := (hFloc_cd a).continuousOn.continuousAt ((hU_open a).mem_nhds hza)
    have hcont_b : ContinuousAt (Floc b) z := (hFloc_cd b).continuousOn.continuousAt ((hU_open b).mem_nhds hzb)
    have hcont_sub : ContinuousAt (fun w => Floc a w - Floc b w) z := hcont_a.sub hcont_b
    have hev : ∀ᶠ w in nhds z, w ∈ U a ∩ U b ∧ Floc a w - Floc b w ≠ 0 :=
      Filter.Eventually.and (((hU_open a).inter (hU_open b)).mem_nhds ⟨hza, hzb⟩)
        (hcont_sub.eventually_ne (sub_ne_zero.mpr hne))
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := eventually_nhds_iff.mp hev
    have hV_pos : volume V ≠ 0 := (hV_open.measure_pos volume ⟨z, hzV⟩).ne'
    have _ : NeZero (volume.restrict V) := ⟨by simp [hV_pos]⟩
    have hae_a : f =ᵐ[volume.restrict V] Floc a :=
      ae_restrict_of_ae_restrict_of_subset (fun w hw => (hV_sub w hw).1.1) (hFloc_ae a)
    have hae_b : f =ᵐ[volume.restrict V] Floc b :=
      ae_restrict_of_ae_restrict_of_subset (fun w hw => (hV_sub w hw).1.2) (hFloc_ae b)
    have hae_eq : ∀ᵐ w ∂(volume.restrict V), w ∈ V ∧ Floc a w = Floc b w := by
      filter_upwards [ae_restrict_mem hV_open.measurableSet, hae_a, hae_b] with w hw ha hb
      exact ⟨hw, ha.symm.trans hb⟩
    obtain ⟨w, hwV, hweq⟩ := hae_eq.exists
    exact (hV_sub w hwV).2 (sub_eq_zero.mpr hweq)
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun z => if hz : z ∈ Ω then Floc ⟨z, hz⟩ z else 0
  have hF_eq_Floc : ∀ (a : Ω) (z : Fin d → ℝ), z ∈ U a → F z = Floc a z := by
    intro a z hza
    have hzΩ : z ∈ Ω := hU_sub a hza
    simp only [F, dif_pos hzΩ]
    exact hoverlap ⟨z, hzΩ⟩ a z (hU_mem ⟨z, hzΩ⟩) hza
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    have hcd_at : ContDiffAt ℝ ∞ (Floc ⟨x, hx⟩) x :=
      (hFloc_cd ⟨x, hx⟩).contDiffAt ((hU_open ⟨x, hx⟩).mem_nhds (hU_mem ⟨x, hx⟩))
    have hev : F =ᶠ[nhds x] Floc ⟨x, hx⟩ :=
      Filter.Eventually.mono ((hU_open ⟨x, hx⟩).mem_nhds (hU_mem ⟨x, hx⟩))
        (fun z hz => hF_eq_Floc ⟨x, hx⟩ z hz)
    exact (hcd_at.congr_of_eventuallyEq hev).contDiffWithinAt
  · obtain ⟨s, hs_count, hs_union⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    have hΩ_eq : Ω = ⋃ a ∈ s, U a := by
      rw [hs_union]
      ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun hz => ⟨⟨z, hz⟩, hU_mem ⟨z, hz⟩⟩, fun ⟨a, ha⟩ => hU_sub a ha⟩
    have hbad_null : ∀ a ∈ s, volume ({z | f z ≠ F z} ∩ U a) = 0 := by
      intro a _
      have hae : ∀ᵐ z ∂(volume.restrict (U a)), f z = F z := by
        filter_upwards [ae_restrict_mem (hU_open a).measurableSet, hFloc_ae a] with z hz hfz
        rw [hfz, hF_eq_Floc a z hz]
      rw [ae_iff, Measure.restrict_apply' (hU_open a).measurableSet] at hae
      exact hae
    change ∀ᵐ z ∂(volume.restrict Ω), f z = F z
    rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
    have hset : {z | ¬f z = F z} ∩ Ω = ⋃ a ∈ s, ({z | f z ≠ F z} ∩ U a) := by
      conv_lhs => rw [hΩ_eq]
      rw [Set.inter_iUnion₂]
    rw [hset]
    exact (measure_biUnion_null_iff hs_count).mpr hbad_null

end OMA.P_mo_300700

theorem OMA.solution : type_of% @OMA.S_mo_300700.main :=
  OMA.P_mo_300700.main_proof
