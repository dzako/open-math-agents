import OMAStatements.S_mo_380555
import Mathlib

open OMA.S_mo_380555 CategoryTheory Limits

private abbrev OnePtNat.{u} : Type u := Option (ULift.{u} ℕ)

private def mkCovObj.{u} {X : TopCat.{u}} (E : Type u) [TopologicalSpace E]
    (p : E → X) (hp : Continuous p) (hcov : IsCoveringMap p) : Cov X :=
  ⟨Over.mk (TopCat.ofHom (X := TopCat.of E) (Y := X) ⟨p, hp⟩), hcov⟩

private lemma isCoveringMap_prod_fst.{u} (X D : Type u) [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D] :
    IsCoveringMap (Prod.fst : X × D → X) := by
  intro x
  have hdisc : DiscreteTopology ((Prod.fst : X × D → X) ⁻¹' {x}) := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [isOpen_induced_iff]
    refine ⟨Set.univ ×ˢ {d : D | (⟨(x, d), rfl⟩ : (Prod.fst : X × D → X) ⁻¹' {x}) ∈ s},
      isOpen_univ.prod (isOpen_discrete _), ?_⟩
    ext ⟨⟨y, d⟩, hy⟩
    have hxy : y = x := hy
    subst hxy
    simp
  let H : ((Prod.fst : X × D → X) ⁻¹' Set.univ) ≃ₜ
      (↑(Set.univ : Set X) × ((Prod.fst : X × D → X) ⁻¹' {x})) :=
    { toFun := fun ⟨⟨y, d⟩, _⟩ => (⟨y, trivial⟩, ⟨(x, d), rfl⟩)
      invFun := fun ⟨⟨y, _⟩, ⟨⟨_, d⟩, _⟩⟩ => ⟨(y, d), trivial⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨y, d⟩, hy⟩⟩ => by
        have hxy : y = x := hy
        subst hxy
        rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
        · refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
          exact continuous_snd.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_subtype_val.comp continuous_fst
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd) }
  exact ⟨hdisc, Set.univ, trivial, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private lemma disproof_aux.{u} :
    ¬ (∀ X : TopCat.{u},
        ∃ (_ : HasFiniteLimits (Cov X)), HasSubobjectClassifier (Cov X) ∧
          ∀ A : Cov X, (prod.functor.obj A).IsLeftAdjoint) := by
  intro hmain
  let onePtNatTop : TopologicalSpace OnePtNat.{u} :=
    { IsOpen := fun s => (none : OnePtNat.{u}) ∈ s → sᶜ.Finite
      isOpen_univ := fun _ => by simp
      isOpen_inter := fun s t hs ht hst => by
        rw [Set.compl_inter]
        exact (hs hst.1).union (ht hst.2)
      isOpen_sUnion := fun S hS hmem => by
        rcases Set.mem_sUnion.mp hmem with ⟨t, htS, hnt⟩
        exact (hS t htS hnt).subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem htS)) }
  let _ : TopologicalSpace (ULift.{u} ℕ) := ⊥
  have : DiscreteTopology (ULift.{u} ℕ) := ⟨rfl⟩
  let _ : TopologicalSpace (ULift.{u} Bool) := ⊥
  have : DiscreteTopology (ULift.{u} Bool) := ⟨rfl⟩
  let X : TopCat.{u} := TopCat.of OnePtNat.{u}
  rcases hmain X with ⟨hfin, _, _⟩
  let E₁ : Cov X := mkCovObj (OnePtNat.{u} × ULift.{u} ℕ) Prod.fst continuous_fst
    (isCoveringMap_prod_fst OnePtNat.{u} (ULift.{u} ℕ))
  let E₂ : Cov X := mkCovObj (OnePtNat.{u} × ULift.{u} Bool) Prod.fst continuous_fst
    (isCoveringMap_prod_fst OnePtNat.{u} (ULift.{u} Bool))
  let fFun : OnePtNat.{u} × ULift.{u} ℕ → OnePtNat.{u} × ULift.{u} Bool :=
    fun p => (p.1, ⟨false⟩)
  have hfCont : Continuous fFun := Continuous.prodMk continuous_fst continuous_const
  let gFun : OnePtNat.{u} × ULift.{u} ℕ → OnePtNat.{u} × ULift.{u} Bool :=
    fun p => match p.1 with
      | none => (none, ⟨true⟩)
      | some n => (some n, ⟨decide (p.2.down ≤ n.down)⟩)
  have hgCont : Continuous gFun := by
    have hfst : Continuous (Prod.fst ∘ gFun) := by
      have : Prod.fst ∘ gFun = Prod.fst := by
        ext ⟨x, k⟩
        cases x <;> rfl
      rw [this]
      exact continuous_fst
    have hsnd : Continuous (Prod.snd ∘ gFun) := by
      rw [continuous_def]
      intro s _
      rw [isOpen_prod_iff]
      intro x k hxk
      refine ⟨(fun y : OnePtNat.{u} => (gFun (y, k)).2) ⁻¹' s, {k}, ?_, isOpen_discrete _,
        hxk, rfl, ?_⟩
      · change (none : OnePtNat.{u}) ∈ _ → _
        intro hnone
        have htrue : (⟨true⟩ : ULift.{u} Bool) ∈ s := hnone
        have hsub : ((fun y : OnePtNat.{u} => (gFun (y, k)).2) ⁻¹' s)ᶜ ⊆
            (fun m : ℕ => (some ⟨m⟩ : OnePtNat.{u})) '' (Finset.range k.down : Set ℕ) := by
          intro y hy
          cases y with
          | none => exact False.elim (hy hnone)
          | some m =>
            by_cases hle : k.down ≤ m.down
            · exfalso
              apply hy
              show (⟨decide (k.down ≤ m.down)⟩ : ULift.{u} Bool) ∈ s
              simpa [hle] using htrue
            · refine ⟨m.down, ?_, rfl⟩
              simp only [Finset.coe_range, Set.mem_Iio]
              omega
        exact ((Finset.range k.down).finite_toSet.image _).subset hsub
      · rintro ⟨y, k'⟩ ⟨hy, hk'⟩
        have hk : k' = k := hk'
        subst hk
        exact hy
    exact Continuous.prodMk hfst hsnd
  let fHom : E₁ ⟶ E₂ := ObjectProperty.homMk (Over.homMk (TopCat.ofHom ⟨fFun, hfCont⟩) (by
    ext ⟨x, k⟩; rfl))
  let gHom : E₁ ⟶ E₂ := ObjectProperty.homMk (Over.homMk (TopCat.ofHom ⟨gFun, hgCont⟩) (by
    ext ⟨x, k⟩; cases x <;> rfl))
  let E : Cov X := equalizer fHom gHom
  let ι : E ⟶ E₁ := equalizer.ι fHom gHom
  have hnone_empty : ∀ e : E.obj.left, E.obj.hom e ≠ none := by
    intro e he
    have hcond : (ι ≫ fHom).hom.left e = (ι ≫ gHom).hom.left e := by
      rw [equalizer.condition fHom gHom]
    have hw : (ι.hom.left ≫ E₁.obj.hom) e = E.obj.hom e :=
      congrArg (fun m => m e) ι.hom.w
    have hfst_eq : (ι.hom.left e).1 = none := by
      rw [← he]
      exact hw
    have hfg : fFun (ι.hom.left e) = gFun (ι.hom.left e) := hcond
    rcases hp : ι.hom.left e with ⟨x, k⟩
    rw [hp] at hfst_eq hfg
    dsimp at hfst_eq
    subst hfst_eq
    dsimp [fFun, gFun] at hfg
    have hbf : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ := congrArg Prod.snd hfg
    exact Bool.noConfusion (congrArg ULift.down hbf)
  have hcov_const : ∀ n : ULift.{u} ℕ,
      IsCoveringMap (fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) := by
    intro n x
    have hdisc : DiscreteTopology ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {x}) :=
      Subsingleton.discreteTopology
    by_cases hx : x = some n
    · subst hx
      have hopen : IsOpen ({some n} : Set OnePtNat.{u}) := fun h => by
        simp only [Set.mem_singleton_iff, reduceCtorEq] at h
      have hpre_open : IsOpen ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}) := by
        have : (fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n} = Set.univ := by
          ext ⟨⟩; simp
        rw [this]
        exact isOpen_univ
      let H : ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}) ≃ₜ
          ({some n} : Set OnePtNat.{u}) ×
            ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}) :=
        { toFun := fun _ => (⟨some n, rfl⟩, ⟨PUnit.unit, rfl⟩)
          invFun := fun _ => ⟨PUnit.unit, rfl⟩
          left_inv := fun ⟨⟨⟩, _⟩ => rfl
          right_inv := fun ⟨⟨y, hy⟩, ⟨⟨⟩, _⟩⟩ => by
            have hy' : y = some n := hy
            subst hy'
            rfl
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      exact ⟨hdisc, {some n}, rfl, hopen, hpre_open, H, fun _ => rfl⟩
    · have hopen : IsOpen ({some n}ᶜ : Set OnePtNat.{u}) := fun _ => by
        rw [compl_compl]
        exact Set.finite_singleton (some n : OnePtNat.{u})
      have hpre : (fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}ᶜ = ∅ := by
        ext ⟨⟩; simp
      have hpre_open : IsOpen ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}ᶜ) := by
        rw [hpre]; exact isOpen_empty
      have : IsEmpty (({some n}ᶜ : Set OnePtNat.{u}) ×
          ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {x})) :=
        ⟨fun ⟨_, ⟨_, h⟩⟩ => hx h.symm⟩
      have : DiscreteTopology (({some n}ᶜ : Set OnePtNat.{u}) ×
          ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {x})) :=
        Subsingleton.discreteTopology
      have : DiscreteTopology ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}ᶜ) :=
        Subsingleton.discreteTopology
      let H : ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {some n}ᶜ) ≃ₜ
          ({some n}ᶜ : Set OnePtNat.{u}) ×
            ((fun _ : PUnit.{u + 1} => (some n : OnePtNat.{u})) ⁻¹' {x}) :=
        { toFun := fun ⟨_, h⟩ => False.elim (h rfl)
          invFun := fun ⟨_, ⟨_, h⟩⟩ => False.elim (hx h.symm)
          left_inv := fun ⟨_, h⟩ => False.elim (h rfl)
          right_inv := fun ⟨_, ⟨_, h⟩⟩ => False.elim (hx h.symm)
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      exact ⟨hdisc, {some n}ᶜ, hx, hopen, hpre_open, H, fun ⟨_, h⟩ => False.elim (h rfl)⟩
  have hsome_nonempty : ∀ n : ℕ, ∃ e : E.obj.left, E.obj.hom e = some ⟨n⟩ := by
    intro n
    let Pn : Cov X := mkCovObj PUnit.{u + 1} (fun _ => (some ⟨n⟩ : OnePtNat.{u})) continuous_const
      (hcov_const ⟨n⟩)
    let mHom : Pn ⟶ E₁ := ObjectProperty.homMk
      (Over.homMk (TopCat.ofHom ⟨fun _ => ((some ⟨n⟩ : OnePtNat.{u}), (⟨n + 1⟩ : ULift.{u} ℕ)),
        continuous_const⟩) (by ext ⟨⟩; rfl))
    have hm_eq : mHom ≫ fHom = mHom ≫ gHom := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      ext ⟨⟩
      have hfalse : decide (n + 1 ≤ n) = false := by simp
      show ((some ⟨n⟩ : OnePtNat.{u}), (⟨false⟩ : ULift.{u} Bool)) =
        ((some ⟨n⟩ : OnePtNat.{u}), (⟨decide (n + 1 ≤ n)⟩ : ULift.{u} Bool))
      rw [hfalse]
    let uHom : Pn ⟶ E := equalizer.lift mHom hm_eq
    refine ⟨uHom.hom.left PUnit.unit, ?_⟩
    exact congrArg (fun m => m PUnit.unit) uHom.hom.w
  rcases E.property (none : OnePtNat.{u}) with ⟨_, U, hnoneU, hUopen, _, H, _⟩
  have hfinU : Uᶜ.Finite := hUopen hnoneU
  have hex : ∃ n : ℕ, (some ⟨n⟩ : OnePtNat.{u}) ∈ U := by
    by_contra hall
    push Not at hall
    have hinf : (Set.range (fun n : ℕ => (some ⟨n⟩ : OnePtNat.{u}))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by injection h with h'; exact congrArg ULift.down h')
    exact hinf (hfinU.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
  rcases hex with ⟨n, hnU⟩
  rcases hsome_nonempty n with ⟨e, he⟩
  have heU : e ∈ E.obj.hom ⁻¹' U := by
    change E.obj.hom e ∈ U
    rw [he]
    exact hnU
  have hfib := (H ⟨e, heU⟩).2
  exact hnone_empty hfib.1 hfib.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380555.main) := disproof_aux
