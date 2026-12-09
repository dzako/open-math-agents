import OMAStatements.S_mo_478118

namespace OMA.P_mo_478118

open Matrix TopologicalSpace Topology
open scoped Matrix.Norms.Elementwise

private def permLin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_478118.Mat n →ₗ[ℝ] OMA.S_mo_478118.Mat n where
  toFun M := M.submatrix σ.symm id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (OMA.S_mo_478118.permute σ) := by
  refine Continuous.subtype_mk ?_ _
  exact (permLin σ).toContinuousLinearMap.continuous.comp continuous_subtype_val

private lemma permute_ne_self {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (A : OMA.S_mo_478118.InvertibleMatrix n) :
    OMA.S_mo_478118.permute σ A ≠ A := by
  intro h
  have hsymm : σ.symm ≠ 1 := fun hs => hσ (inv_eq_one.mp hs)
  have ⟨i, hi⟩ : ∃ i : Fin n, σ.symm i ≠ i := by
    by_contra hall
    push Not at hall
    exact hsymm (Equiv.ext hall)
  have hrow : A.val (σ.symm i) = A.val i := by
    ext j
    have hij := congrArg (fun M : OMA.S_mo_478118.InvertibleMatrix n => M.val i j) h
    simpa [OMA.S_mo_478118.permute] using hij
  exact A.property (Matrix.det_zero_of_row_eq hi hrow)

private lemma exists_disjoint_open_nhd {n : ℕ} (A : OMA.S_mo_478118.InvertibleMatrix n) :
    ∃ U : Set (OMA.S_mo_478118.InvertibleMatrix n), IsOpen U ∧ A ∈ U ∧
      ∀ σ : Equiv.Perm (Fin n), ((OMA.S_mo_478118.permute σ ·) '' U ∩ U).Nonempty → σ = 1 := by
  have hsep : ∀ σ : {σ : Equiv.Perm (Fin n) // σ ≠ 1},
      ∃ U V : Set (OMA.S_mo_478118.InvertibleMatrix n),
        IsOpen U ∧ IsOpen V ∧ A ∈ U ∧ OMA.S_mo_478118.permute σ.1 A ∈ V ∧ Disjoint U V :=
    fun σ => t2_separation (permute_ne_self σ.2 A).symm
  choose U V hUo hVo hAU hAV hUV using hsep
  refine ⟨⋂ σ : {σ : Equiv.Perm (Fin n) // σ ≠ 1},
    U σ ∩ OMA.S_mo_478118.permute σ.1 ⁻¹' V σ, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun σ =>
      (hUo σ).inter ((hVo σ).preimage (continuous_permute σ.1))
  · exact Set.mem_iInter.mpr fun σ => ⟨hAU σ, hAV σ⟩
  · intro τ ⟨C, ⟨B, hB, hBC⟩, hC⟩
    by_contra hτ
    have hB' := (Set.mem_iInter.mp hB ⟨τ, hτ⟩).2
    have hC' := (Set.mem_iInter.mp hC ⟨τ, hτ⟩).1
    dsimp only at hB' hBC
    rw [Set.mem_preimage, hBC] at hB'
    exact (Set.disjoint_left.mp (hUV ⟨τ, hτ⟩) hC') hB'

private lemma isOpen_det_ne_zero (n : ℕ) :
    IsOpen {M : OMA.S_mo_478118.Mat n | M.det ≠ 0} :=
  isOpen_ne.preimage (Continuous.matrix_det continuous_id)

open Classical in
private noncomputable def chartFor {n : ℕ}
    (U : OMA.S_mo_478118.InvertibleMatrix n → Set (OMA.S_mo_478118.InvertibleMatrix n))
    (hUo : ∀ A, IsOpen (U A))
    (hUdisj : ∀ A σ, ((OMA.S_mo_478118.permute σ ·) '' U A ∩ U A).Nonempty → σ = 1)
    (hq_open : IsOpenQuotientMap (Quotient.mk (OMA.S_mo_478118.rowSetoid n)))
    (A : OMA.S_mo_478118.InvertibleMatrix n) :
    OpenPartialHomeomorph (Quotient (OMA.S_mo_478118.rowSetoid n)) (OMA.S_mo_478118.Mat n) :=
  let q := Quotient.mk (OMA.S_mo_478118.rowSetoid n)
  have hUinj : Set.InjOn q (U A) := by
    intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨σ, hσ⟩ := Quotient.exact heq
    have h1 : σ = 1 := hUdisj A σ ⟨B₂, ⟨B₁, hB₁, hσ⟩, hB₂⟩
    subst h1
    rw [← hσ]
    apply Subtype.ext
    rfl
  let toFun : Quotient (OMA.S_mo_478118.rowSetoid n) → OMA.S_mo_478118.Mat n :=
    fun x => if hx : ∃ B ∈ U A, q B = x then (Classical.choose hx).val else 0
  let invFun : OMA.S_mo_478118.Mat n → Quotient (OMA.S_mo_478118.rowSetoid n) :=
    fun M => if hM : M.det ≠ 0 then q ⟨M, hM⟩ else q A
  have hto : ∀ B ∈ U A, toFun (q B) = B.val := by
    intro B hB
    have hx : ∃ B' ∈ U A, q B' = q B := ⟨B, hB, rfl⟩
    dsimp [toFun]
    rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    exact congrArg Subtype.val (hUinj hspec.1 hB hspec.2)
  { toFun := toFun
    invFun := invFun
    source := q '' U A
    target := Subtype.val '' U A
    map_source' := by
      rintro x ⟨B, hB, rfl⟩
      rw [hto B hB]
      exact ⟨B, hB, rfl⟩
    map_target' := by
      rintro M ⟨B, hB, rfl⟩
      dsimp [invFun]
      rw [dif_pos B.property]
      exact ⟨B, hB, rfl⟩
    left_inv' := by
      rintro x ⟨B, hB, rfl⟩
      rw [hto B hB]
      dsimp [invFun]
      rw [dif_pos B.property]
    right_inv' := by
      rintro M ⟨B, hB, rfl⟩
      dsimp [invFun]
      rw [dif_pos B.property]
      exact hto B hB
    open_source := hq_open.isOpenMap _ (hUo A)
    open_target := (isOpen_det_ne_zero n).isOpenEmbedding_subtypeVal.isOpenMap _ (hUo A)
    continuousOn_toFun := by
      rintro x ⟨B, hB, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      obtain ⟨t, hts, ht_open, hxt⟩ := mem_nhds_iff.mp hs
      have hxt' : B.val ∈ t := by
        simpa [hto B hB] using hxt
      let W : Set (OMA.S_mo_478118.InvertibleMatrix n) :=
        U A ∩ Subtype.val ⁻¹' t
      have hW_open : IsOpen W := (hUo A).inter (ht_open.preimage continuous_subtype_val)
      have hqW_open : IsOpen (q '' W) := hq_open.isOpenMap _ hW_open
      filter_upwards [hqW_open.mem_nhds ⟨B, ⟨hB, hxt'⟩, rfl⟩] with y ⟨C, hCW, hy⟩
      subst hy
      rw [Set.mem_preimage, hto C hCW.1]
      exact hts hCW.2
    continuousOn_invFun := by
      rintro M ⟨B, hB, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      obtain ⟨t, hts, ht_open, hMt⟩ := mem_nhds_iff.mp hs
      have hMt' : q B ∈ t := by
        simpa [invFun, B.property] using hMt
      let V : Set (OMA.S_mo_478118.Mat n) := Subtype.val '' (q ⁻¹' t)
      have hV_open : IsOpen V :=
        (isOpen_det_ne_zero n).isOpenEmbedding_subtypeVal.isOpenMap _
          (ht_open.preimage hq_open.continuous)
      filter_upwards [hV_open.mem_nhds ⟨B, hMt', rfl⟩] with M' ⟨C, hCW, hCM'⟩
      subst hCM'
      rw [Set.mem_preimage]
      dsimp [invFun]
      rw [dif_pos C.property]
      exact hts hCW }

open Classical in
theorem main_proof : ∀ n : ℕ,
    IsCoveringMap (Quotient.mk (OMA.S_mo_478118.rowSetoid n)) ∧
    T2Space (Quotient (OMA.S_mo_478118.rowSetoid n)) ∧
    SecondCountableTopology (Quotient (OMA.S_mo_478118.rowSetoid n)) ∧
    Module.finrank ℝ (OMA.S_mo_478118.Mat n) = n * n ∧
    ∃ C : ChartedSpace (OMA.S_mo_478118.Mat n) (Quotient (OMA.S_mo_478118.rowSetoid n)),
      ∀ e ∈ C.atlas, ∀ e' ∈ C.atlas,
        ContDiffOn ℝ ⊤ (e.symm.trans e') (e.symm.trans e').source := by
  intro n
  let G := Equiv.Perm (Fin n)
  let E := OMA.S_mo_478118.InvertibleMatrix n
  let q : E → Quotient (OMA.S_mo_478118.rowSetoid n) := Quotient.mk (OMA.S_mo_478118.rowSetoid n)
  let : MulAction G E :=
    { smul := OMA.S_mo_478118.permute
      one_smul := fun A => by apply Subtype.ext; rfl
      mul_smul := fun τ σ A => by apply Subtype.ext; rfl }
  have hqc : IsQuotientCoveringMap q G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := fun σ => continuous_permute σ
      apply_eq_iff_mem_orbit := by
        intro A B
        rw [Quotient.eq]
        constructor
        · rintro ⟨σ, hσ⟩
          refine ⟨σ.symm, ?_⟩
          change OMA.S_mo_478118.permute σ.symm B = A
          rw [← hσ]
          apply Subtype.ext
          ext i j
          simp [OMA.S_mo_478118.permute]
        · rintro ⟨σ, hσ⟩
          refine ⟨σ.symm, ?_⟩
          change OMA.S_mo_478118.permute σ B = A at hσ
          rw [← hσ]
          apply Subtype.ext
          ext i j
          simp [OMA.S_mo_478118.permute]
      disjoint := fun A => by
        obtain ⟨U, hUo, hAU, hUdisj⟩ := exists_disjoint_open_nhd A
        exact ⟨U, hUo.mem_nhds hAU, hUdisj⟩ }
  have hq_cov : IsCoveringMap q := hqc.isCoveringMap
  have hq_open : IsOpenQuotientMap q := hqc.isOpenQuotientMap
  have hT2 : T2Space (Quotient (OMA.S_mo_478118.rowSetoid n)) := by
    rw [t2Space_iff_of_isOpenQuotientMap hq_open]
    have heq : {p : E × E | q p.1 = q p.2} =
        ⋃ σ : G, {p : E × E | OMA.S_mo_478118.permute σ p.1 = p.2} := by
      ext ⟨A, B⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, q]
      exact Quotient.eq
    rw [heq]
    exact isClosed_iUnion_of_finite fun σ =>
      isClosed_eq ((continuous_permute σ).comp continuous_fst) continuous_snd
  have h2nd : SecondCountableTopology (Quotient (OMA.S_mo_478118.rowSetoid n)) := by
    have hex : ∃ b : Set (Set (OMA.S_mo_478118.Mat n)),
        b.Countable ∧ ∅ ∉ b ∧ TopologicalSpace.IsTopologicalBasis b :=
      @TopologicalSpace.exists_countable_basis (OMA.S_mo_478118.Mat n) _
        (@secondCountable_of_proper _ _ (FiniteDimensional.proper ℝ _))
    rcases hex with ⟨b, hb_count, -, hb_basis⟩
    let b' : Set (Set (Quotient (OMA.S_mo_478118.rowSetoid n))) :=
      (fun U => q '' (Subtype.val ⁻¹' U)) '' b
    have hb'_count : b'.Countable := hb_count.image _
    have hb'_basis : TopologicalSpace.IsTopologicalBasis b' := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨U, hUb, rfl⟩
        exact hq_open.isOpenMap _ ((hb_basis.isOpen hUb).preimage continuous_subtype_val)
      · intro x W hxW hW
        obtain ⟨A, rfl⟩ := hq_open.surjective x
        have hV_open : IsOpen (Subtype.val '' (q ⁻¹' W)) :=
          (isOpen_det_ne_zero n).isOpenEmbedding_subtypeVal.isOpenMap _
            (hW.preimage hq_open.continuous)
        obtain ⟨U, hUb, hAU, hUV⟩ := hb_basis.isOpen_iff.mp hV_open A.val ⟨A, hxW, rfl⟩
        refine ⟨q '' (Subtype.val ⁻¹' U), ⟨U, hUb, rfl⟩, ⟨A, hAU, rfl⟩, ?_⟩
        rintro _ ⟨C, hCU, rfl⟩
        obtain ⟨C', hC'W, hCC'⟩ := hUV hCU
        have : C' = C := Subtype.val_injective hCC'
        rwa [← this]
    exact ⟨⟨b', hb'_count, hb'_basis.eq_generateFrom⟩⟩
  have hfinrank : Module.finrank ℝ (OMA.S_mo_478118.Mat n) = n * n := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  refine ⟨hq_cov, hT2, h2nd, hfinrank, ?_⟩
  choose U hUo hAU hUdisj using fun A : E => exists_disjoint_open_nhd A
  let chart := chartFor U hUo hUdisj hq_open
  let C : ChartedSpace (OMA.S_mo_478118.Mat n) (Quotient (OMA.S_mo_478118.rowSetoid n)) :=
    { atlas := Set.range chart
      chartAt := fun x => chart (Classical.choose (hq_open.surjective x))
      mem_chart_source := fun x => by
        have hx := Classical.choose_spec (hq_open.surjective x)
        refine ⟨Classical.choose (hq_open.surjective x), hAU _, hx⟩
      chart_mem_atlas := fun x => Set.mem_range_self _ }
  refine ⟨C, ?_⟩
  rintro e ⟨A, rfl⟩ e' ⟨B, rfl⟩
  rw [(chart A).symm.trans (chart B) |>.open_source.contDiffOn_iff]
  intro M hM
  rcases hM with ⟨hMA, hMB⟩
  change M ∈ Subtype.val '' U A at hMA
  change (chart A).symm M ∈ q '' U B at hMB
  obtain ⟨C₀, hC₀A, rfl⟩ := hMA
  have hsymm_eq : (chart A).symm C₀.val = q C₀ := by
    change (if h : C₀.val.det ≠ 0 then q ⟨C₀.val, h⟩ else q A) = q C₀
    rw [dif_pos C₀.property]
  rw [hsymm_eq] at hMB
  obtain ⟨D₀, hD₀B, hqCD⟩ := hMB
  obtain ⟨σ, hσ⟩ := Quotient.exact hqCD.symm
  let W : Set E := U A ∩ OMA.S_mo_478118.permute σ ⁻¹' U B
  have hW_open : IsOpen W := (hUo A).inter ((hUo B).preimage (continuous_permute σ))
  have hC₀W : C₀ ∈ W := ⟨hC₀A, by rwa [Set.mem_preimage, hσ]⟩
  have hVW_open : IsOpen (Subtype.val '' W) :=
    (isOpen_det_ne_zero n).isOpenEmbedding_subtypeVal.isOpenMap _ hW_open
  have hmem_nhds : Subtype.val '' W ∈ 𝓝 C₀.val := hVW_open.mem_nhds ⟨C₀, hC₀W, rfl⟩
  have hev : ((chart A).symm.trans (chart B)) =ᶠ[𝓝 C₀.val] (permLin σ).toContinuousLinearMap := by
    filter_upwards [hmem_nhds] with M' ⟨C', ⟨hC'A, hC'B⟩, hCM'⟩
    subst hCM'
    dsimp only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_toPartialEquiv]
    change chart B ((if h : C'.val.det ≠ 0 then q ⟨C'.val, h⟩ else q A)) =
      (permLin σ).toContinuousLinearMap C'.val
    rw [dif_pos C'.property]
    have hq_perm : q ⟨C'.val, C'.property⟩ = q (OMA.S_mo_478118.permute σ C') :=
      Quotient.sound ⟨σ, rfl⟩
    rw [hq_perm]
    have hUinjB : Set.InjOn q (U B) := by
      intro X₁ hX₁ X₂ hX₂ heq
      obtain ⟨τ, hτ⟩ := Quotient.exact heq
      have h1 : τ = 1 := hUdisj B τ ⟨X₂, ⟨X₁, hX₁, hτ⟩, hX₂⟩
      subst h1
      rw [← hτ]
      apply Subtype.ext
      rfl
    have hxB : ∃ B' ∈ U B, q B' = q (OMA.S_mo_478118.permute σ C') :=
      ⟨OMA.S_mo_478118.permute σ C', hC'B, rfl⟩
    change (if hx : ∃ B' ∈ U B, q B' = q (OMA.S_mo_478118.permute σ C') then
      (Classical.choose hx).val else 0) = _
    rw [dif_pos hxB]
    have hspec := Classical.choose_spec hxB
    have hcho := hUinjB hspec.1 hC'B hspec.2
    rw [hcho]
    rfl
  exact ((permLin σ).toContinuousLinearMap.contDiff.contDiffAt).congr_of_eventuallyEq hev

end OMA.P_mo_478118

theorem OMA.solution : type_of% @OMA.S_mo_478118.main :=
  OMA.P_mo_478118.main_proof
