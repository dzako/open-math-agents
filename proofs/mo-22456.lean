import OMAStatements.S_mo_22456

open CategoryTheory Opposite Set Topology Filter

private abbrev LocBddFun (X : TopCat.{0}) : Type :=
  { f : X → ℕ // ∀ x : X, ∃ U ∈ 𝓝 x, ∃ M : ℕ, ∀ y ∈ U, f y ≤ M }

private def LocBdd : TopCat.{0}ᵒᵖ ⥤ Type where
  obj X := LocBddFun X.unop
  map {X Y} g := TypeCat.ofHom fun f =>
    ⟨fun y => f.1 (g.unop y), fun y => by
      obtain ⟨U, hU, M, hM⟩ := f.2 (g.unop y)
      exact ⟨g.unop ⁻¹' U, g.unop.hom.continuous.continuousAt.preimage_mem_nhds hU,
        M, fun z hz => hM _ hz⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma locBdd_gluesCover {X : TopCat.{0}} {I : Type} (U : I → Set X)
    (hcov : (⋃ i, U i) = Set.univ)
    (hopen_or_closed : (∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) :
    OMA.S_mo_22456.gluesCover (X := X) LocBdd U := by
  classical
  intro s hcompat
  have hex : ∀ x : X, ∃ i : I, x ∈ U i := fun x => by
    have : x ∈ ⋃ i, U i := hcov.symm ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp this
  let idx : X → I := fun x => Classical.choose (hex x)
  have hidx : ∀ x : X, x ∈ U (idx x) := fun x => Classical.choose_spec (hex x)
  let tFun : X → ℕ := fun x => (s (idx x)).1 ⟨x, hidx x⟩
  have ht_eq : ∀ (i : I) (x : U i), tFun x.1 = (s i).1 x := by
    intro i x
    have hcomp := congr_fun (congr_arg Subtype.val (hcompat (idx x.1) i)) ⟨x.1, hidx x.1, x.2⟩
    exact hcomp
  have ht_bdd : ∀ x : X, ∃ W ∈ 𝓝 x, ∃ M : ℕ, ∀ y ∈ W, tFun y ≤ M := by
    intro x
    rcases hopen_or_closed with hopen | ⟨hfin, hclosed⟩
    · let i := idx x
      have hx : x ∈ U i := hidx x
      obtain ⟨V, hV, M, hM⟩ := (s i).2 ⟨x, hx⟩
      rw [nhds_subtype_eq_comap] at hV
      obtain ⟨W₀, hW₀, hW₀_sub⟩ := Filter.mem_comap.mp hV
      refine ⟨W₀ ∩ U i, Filter.inter_mem hW₀ ((hopen i).mem_nhds hx), M, fun y ⟨hyW, hyU⟩ => ?_⟩
      rw [ht_eq i ⟨y, hyU⟩]
      exact hM ⟨y, hyU⟩ (hW₀_sub hyW)
    · have : Fintype I := Fintype.ofFinite I
      have hloc : ∀ i : { i : I // x ∈ U i },
          ∃ V ∈ 𝓝 x, ∃ M : ℕ, ∀ y ∈ V, ∀ hy : y ∈ U i.1, (s i.1).1 ⟨y, hy⟩ ≤ M := by
        intro i
        obtain ⟨V, hV, M, hM⟩ := (s i.1).2 ⟨x, i.2⟩
        rw [nhds_subtype_eq_comap] at hV
        obtain ⟨W₀, hW₀, hW₀_sub⟩ := Filter.mem_comap.mp hV
        exact ⟨W₀, hW₀, M, fun y hyW hyU => hM ⟨y, hyU⟩ (hW₀_sub hyW)⟩
      let V : { i : I // x ∈ U i } → Set X := fun i => Classical.choose (hloc i)
      have hV_nhds : ∀ i, V i ∈ 𝓝 x := fun i => (Classical.choose_spec (hloc i)).1
      let M : { i : I // x ∈ U i } → ℕ := fun i =>
        Classical.choose (Classical.choose_spec (hloc i)).2
      have hM_spec : ∀ (i : { i : I // x ∈ U i }) (y : X),
          y ∈ V i → ∀ hy : y ∈ U i.1, (s i.1).1 ⟨y, hy⟩ ≤ M i :=
        fun i => Classical.choose_spec (Classical.choose_spec (hloc i)).2
      let W : Set X := (⋂ i : { i : I // x ∈ U i }, V i) ∩
        (⋂ j : { j : I // x ∉ U j }, (U j.1)ᶜ)
      have hW_nhds : W ∈ 𝓝 x := by
        refine Filter.inter_mem ?_ ?_
        · exact Filter.iInter_mem.mpr hV_nhds
        · exact Filter.iInter_mem.mpr fun j => (hclosed j.1).isOpen_compl.mem_nhds j.2
      let Mmax : ℕ := Finset.univ.sup M
      refine ⟨W, hW_nhds, Mmax, fun y ⟨hyV, hyC⟩ => ?_⟩
      obtain ⟨i, hyi⟩ := hex y
      have hxi : x ∈ U i := by
        by_contra hxn
        have : y ∈ (U i)ᶜ := Set.mem_iInter.mp hyC ⟨i, hxn⟩
        exact this hyi
      have hyVi : y ∈ V ⟨i, hxi⟩ := Set.mem_iInter.mp hyV ⟨i, hxi⟩
      rw [ht_eq i ⟨y, hyi⟩]
      exact (hM_spec ⟨i, hxi⟩ y hyVi hyi).trans
        (Finset.le_sup (f := M) (Finset.mem_univ (⟨i, hxi⟩ : { i : I // x ∈ U i })))
  refine ⟨⟨tFun, ht_bdd⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact ht_eq i x
  · intro t' ht'
    apply Subtype.ext
    funext x
    have h := congr_fun (congr_arg Subtype.val (ht' (idx x))) ⟨x, hidx x⟩
    exact h

private abbrev WedgeObj (n : SimplexCategory) : Type :=
  Option (ℕ × { f : n ⟶ SimplexCategory.mk 1 // ∃ i, f.toOrderHom i = 1 })

private noncomputable def wedgeMap {m n : SimplexCategory} (θ : n ⟶ m) (x : WedgeObj m) :
    WedgeObj n := by
  classical
  exact match x with
  | none => none
  | some (k, ⟨f, _⟩) =>
    if h : ∃ i, (θ ≫ f).toOrderHom i = 1 then
      some (k, ⟨θ ≫ f, h⟩)
    else
      none

private noncomputable def WedgeK : SSet.{0} where
  obj n := WedgeObj n.unop
  map {m n} θ := TypeCat.ofHom (wedgeMap θ.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨k, ⟨f, hf⟩⟩
      change wedgeMap (𝟙 n.unop) (some (k, ⟨f, hf⟩)) = some (k, ⟨f, hf⟩)
      dsimp only [wedgeMap]
      simp only [Category.id_comp, hf, ↓reduceDIte]
  map_comp {l m n} θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨k, ⟨f, hf⟩⟩
      change wedgeMap (θ₂.unop ≫ θ₁.unop) (some (k, ⟨f, hf⟩)) =
        wedgeMap θ₂.unop (wedgeMap θ₁.unop (some (k, ⟨f, hf⟩)))
      dsimp only [wedgeMap]
      by_cases h1 : ∃ i, (θ₁.unop ≫ f).toOrderHom i = 1
      · simp only [h1, ↓reduceDIte, Category.assoc]
      · simp only [h1, ↓reduceDIte, Category.assoc]
        have h2 : ¬ ∃ i, (θ₂.unop ≫ θ₁.unop ≫ f).toOrderHom i = 1 := by
          rintro ⟨i, hi⟩
          exact h1 ⟨θ₂.unop.toOrderHom i, hi⟩
        simp only [h2, ↓reduceDIte]

private noncomputable def v0 : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) :=
  (SimplexCategory.mk 1).toTopHomeo.symm (stdSimplex.vertex 0)

private noncomputable def pt0 : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 0)) :=
  (SimplexCategory.mk 0).toTopHomeo.symm (stdSimplex.vertex 0)

private lemma map_const_zero_eq_v0 {m : SimplexCategory}
    (f : m ⟶ SimplexCategory.mk 1) (hf : ¬ ∃ i, f.toOrderHom i = 1)
    (x : SSet.toTop.obj (SSet.stdSimplex.obj m)) :
    SSet.toTop.map (SSet.stdSimplex.map f) x = v0 := by
  apply (SimplexCategory.mk 1).toTopHomeo.injective
  rw [SimplexCategory.toTopHomeo_naturality_apply]
  dsimp only [v0]
  rw [Homeomorph.apply_symm_apply]
  have hf_eq : (f : Fin (m.len + 1) → Fin 2) =
      (fun _ : Fin 1 => (0 : Fin 2)) ∘ (fun _ : Fin (m.len + 1) => (0 : Fin 1)) := by
    funext i
    have hne : f.toOrderHom i ≠ 1 := fun h => hf ⟨i, h⟩
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    change f.toOrderHom i = 0
    rcases hfin2 (f.toOrderHom i) with h0 | h1
    · exact h0
    · exact absurd h1 hne
  rw [hf_eq, ← stdSimplex.map_comp_apply]
  have hsub : stdSimplex.map (fun _ : Fin (m.len + 1) => (0 : Fin 1)) (m.toTopHomeo x) =
      stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [hsub, stdSimplex.map_vertex]

private lemma v0_not_isolated :
    ∀ U ∈ 𝓝 v0, ∃ y ∈ U, y ≠ v0 := by
  intro U hU
  let e : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≃ₜ unitInterval :=
    (SimplexCategory.mk 1).toTopHomeo.trans stdSimplexHomeomorphUnitInterval
  have he0 : e v0 = 0 := by
    dsimp only [e, v0]
    simp [Homeomorph.trans_apply, stdSimplexHomeomorphUnitInterval_zero]
  have hmem : e '' U ∈ 𝓝 (0 : unitInterval) := by
    rw [← he0]
    exact e.isOpenMap.image_mem_nhds hU
  let seq : ℕ → unitInterval := fun k =>
    ⟨1 / ((k : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith⟩
  have hseq_lim : Tendsto seq atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using h1
  obtain ⟨N, hN⟩ := (hseq_lim.eventually hmem).exists
  refine ⟨e.symm (seq N), ?_, ?_⟩
  · rcases hN with ⟨y, hyU, hyEq⟩
    have : e.symm (seq N) = y := by rw [← hyEq, e.symm_apply_apply]
    rwa [this]
  · intro heq
    have h0 : seq N = 0 := by
      calc seq N = e (e.symm (seq N)) := (e.apply_symm_apply _).symm
        _ = e v0 := by rw [heq]
        _ = 0 := he0
    have hval : (1 : ℝ) / ((N : ℝ) + 2) = 0 := congr_arg Subtype.val h0
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_22456.main := by
  classical
  intro hall
  have hglues : OMA.S_mo_22456.gluesSimplices LocBdd :=
    hall LocBdd (fun X I U hcov hoc => locBdd_gluesCover U hcov hoc)
  let branchFun : ℕ → SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) → ℕ :=
    fun k x => if x = v0 then 0 else k
  let a : WedgeK ⟶ ((SSet.stdSimplex ⋙ SSet.toTop).op ⋙ LocBdd) :=
    { app := fun n => TypeCat.ofHom fun x =>
        match x with
        | none => ⟨fun _ => 0, fun y => ⟨Set.univ, Filter.univ_mem, 0, fun _ _ => le_rfl⟩⟩
        | some (k, ⟨f, _⟩) =>
          ⟨fun y => branchFun k (SSet.toTop.map (SSet.stdSimplex.map f) y),
            fun y => ⟨Set.univ, Filter.univ_mem, k, fun z _ => by
              dsimp only [branchFun]
              split_ifs
              · exact Nat.zero_le k
              · exact le_rfl⟩⟩
      naturality := fun {m n} θ => by
        apply ConcreteCategory.hom_ext
        intro x
        cases x with
        | none =>
          apply Subtype.ext
          funext y
          rfl
        | some p =>
          rcases p with ⟨k, ⟨f, hf⟩⟩
          apply Subtype.ext
          funext y
          by_cases h1 : ∃ i, (θ.unop ≫ f).toOrderHom i = 1
          · have hwm : wedgeMap θ.unop (some (k, ⟨f, hf⟩)) = some (k, ⟨θ.unop ≫ f, h1⟩) := by
              dsimp only [wedgeMap]; simp only [h1, ↓reduceDIte]
            dsimp only [WedgeK, LocBdd, types_comp_apply, Functor.comp_map, Functor.op_map]
            change ((match wedgeMap θ.unop (some (k, ⟨f, hf⟩)) with
              | none => (⟨fun _ => 0, _⟩ : LocBddFun _)
              | some (k', ⟨f', _⟩) => ⟨fun z => branchFun k' (SSet.toTop.map (SSet.stdSimplex.map f') z), _⟩).1 y) =
              branchFun k (SSet.toTop.map (SSet.stdSimplex.map f)
                (SSet.toTop.map (SSet.stdSimplex.map θ.unop) y))
            rw [hwm]
            change branchFun k (SSet.toTop.map (SSet.stdSimplex.map (θ.unop ≫ f)) y) =
              branchFun k (SSet.toTop.map (SSet.stdSimplex.map f)
                (SSet.toTop.map (SSet.stdSimplex.map θ.unop) y))
            have hmc : SSet.stdSimplex.map (θ.unop ≫ f) =
                SSet.stdSimplex.map θ.unop ≫ SSet.stdSimplex.map f :=
              CategoryTheory.Functor.map_comp SSet.stdSimplex θ.unop f
            rw [hmc, CategoryTheory.Functor.map_comp]
            rfl
          · have hwm : wedgeMap θ.unop (some (k, ⟨f, hf⟩)) = none := by
              dsimp only [wedgeMap]; simp only [h1, ↓reduceDIte]
            dsimp only [WedgeK, LocBdd, types_comp_apply, Functor.comp_map, Functor.op_map]
            change ((match wedgeMap θ.unop (some (k, ⟨f, hf⟩)) with
              | none => (⟨fun _ => 0, _⟩ : LocBddFun _)
              | some (k', ⟨f', _⟩) => ⟨fun z => branchFun k' (SSet.toTop.map (SSet.stdSimplex.map f') z), _⟩).1 y) =
              branchFun k (SSet.toTop.map (SSet.stdSimplex.map f)
                (SSet.toTop.map (SSet.stdSimplex.map θ.unop) y))
            rw [hwm]
            change 0 = branchFun k (SSet.toTop.map (SSet.stdSimplex.map f)
              (SSet.toTop.map (SSet.stdSimplex.map θ.unop) y))
            have hcomp : SSet.toTop.map (SSet.stdSimplex.map f)
                (SSet.toTop.map (SSet.stdSimplex.map θ.unop) y) =
                SSet.toTop.map (SSet.stdSimplex.map (θ.unop ≫ f)) y := by
              have hmc : SSet.stdSimplex.map (θ.unop ≫ f) =
                  SSet.stdSimplex.map θ.unop ≫ SSet.stdSimplex.map f :=
                CategoryTheory.Functor.map_comp SSet.stdSimplex θ.unop f
              rw [hmc, CategoryTheory.Functor.map_comp]
              rfl
            rw [hcomp, map_const_zero_eq_v0 (θ.unop ≫ f) h1 y]
            simp [branchFun] }
  obtain ⟨t, ht, _⟩ := hglues WedgeK a
  let p0 : SSet.toTop.obj WedgeK :=
    SSet.toTop.map (SSet.yonedaEquiv.symm (none : WedgeK.obj (op (SimplexCategory.mk 0)))) pt0
  obtain ⟨U, hU, M, hM⟩ := t.2 p0
  let eM : WedgeK.obj (op (SimplexCategory.mk 1)) :=
    some (M + 1, ⟨𝟙 (SimplexCategory.mk 1), ⟨1, rfl⟩⟩)
  let φ : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ⟶ SSet.toTop.obj WedgeK :=
    SSet.toTop.map (SSet.yonedaEquiv.symm eM)
  have hφ_v0 : φ v0 = p0 := by
    let δ1 : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.δ 1
    have hδ1_zero : ¬ ∃ i, (δ1 ≫ 𝟙 (SimplexCategory.mk 1)).toOrderHom i = 1 := by
      rintro ⟨i, hi⟩
      fin_cases i
      exact absurd hi (by decide)
    have hδ1_v0 : SSet.toTop.map (SSet.stdSimplex.map δ1) pt0 = v0 :=
      map_const_zero_eq_v0 δ1 (by simpa using hδ1_zero) pt0
    have hwm : WedgeK.map δ1.op eM = none := by
      change wedgeMap δ1 eM = none
      dsimp only [wedgeMap, eM]
      simp only [hδ1_zero, ↓reduceDIte]
    have hyon : SSet.stdSimplex.map δ1 ≫ SSet.yonedaEquiv.symm eM =
        SSet.yonedaEquiv.symm (none : WedgeK.obj (op (SimplexCategory.mk 0))) := by
      rw [← hwm]
      exact SSet.stdSimplex.δ_comp_yonedaEquiv_symm (n := 0) (i := 1) eM
    calc φ v0 = φ (SSet.toTop.map (SSet.stdSimplex.map δ1) pt0) := by rw [hδ1_v0]
      _ = (SSet.toTop.map (SSet.stdSimplex.map δ1) ≫ φ) pt0 := rfl
      _ = SSet.toTop.map (SSet.stdSimplex.map δ1 ≫ SSet.yonedaEquiv.symm eM) pt0 := by
          rw [← CategoryTheory.Functor.map_comp]
      _ = p0 := by rw [hyon]
  have hpre : φ ⁻¹' U ∈ 𝓝 v0 := by
    rw [← hφ_v0] at hU
    exact φ.hom.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨y, hyU, hy_ne⟩ := v0_not_isolated (φ ⁻¹' U) hpre
  have ht_y : t.1 (φ y) = M + 1 := by
    have h1 := congr_fun (congr_arg Subtype.val (ht (SimplexCategory.mk 1) eM)) y
    change t.1 (φ y) = branchFun (M + 1) (SSet.toTop.map (SSet.stdSimplex.map (𝟙 _)) y) at h1
    have hmap_id : SSet.stdSimplex.map (𝟙 (SimplexCategory.mk 1)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id SSet.stdSimplex _
    rw [hmap_id, CategoryTheory.Functor.map_id] at h1
    change t.1 (φ y) = branchFun (M + 1) y at h1
    rw [h1]
    dsimp only [branchFun]
    rw [if_neg hy_ne]
  have hle : t.1 (φ y) ≤ M := hM (φ y) hyU
  omega
