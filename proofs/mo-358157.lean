import OMAStatements.S_mo_358157

/-!
# Proof of OMA.S_mo_358157.main

Given a continuous injection `i : X → Y` from a σ-compact space `X` into a Hausdorff space `Y`,
every closed subset `F ⊆ X` is a countable union of compact subsets `F ∩ compactCovering X n`,
so its image `i '' F` is a countable union of compact (hence closed, hence Borel) subsets of `Y`.
In particular `Set.range i = i '' Set.univ` is Borel in `Y`. Thus `{s : Set X | MeasurableSet (i '' s)}`
is a `σ`-algebra on `X` containing all closed (hence all open) sets, so it contains all Borel sets
of `X`. Hence `i` is a `MeasurableEmbedding`, and `Equiv.ofInjective i hi_inj` upgrades directly
to a measurable equivalence `X ≃ᵐ Set.range i`.
-/

namespace OMA.P_mo_358157

private lemma measurableSet_image_closed {X Y : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : X → Y} (hi_cont : Continuous i) {F : Set X} (hF : IsClosed F) :
    MeasurableSet (i '' F) := by
  have hcov : F = ⋃ n : ℕ, compactCovering X n ∩ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_compactCovering X ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨n, hn, hx⟩
    · rintro ⟨_, ⟨n, rfl⟩, _, hx⟩
      exact hx
  rw [hcov, Set.image_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  have hcomp : IsCompact (compactCovering X n ∩ F) :=
    (isCompact_compactCovering X n).inter_right hF
  exact (hcomp.image hi_cont).isClosed.measurableSet

private lemma measurableEmbedding_of_sigmaCompact {X Y : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : X → Y} (hi_cont : Continuous i) (hi_inj : Function.Injective i) :
    MeasurableEmbedding i := by
  have hrange : MeasurableSet (Set.range i) := by
    rw [← Set.image_univ]
    exact measurableSet_image_closed hi_cont isClosed_univ
  have himg_compl : ∀ t : Set X, i '' tᶜ = Set.range i \ i '' t := by
    intro t
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, fun ⟨x', hx', h⟩ => hx (hi_inj h ▸ hx')⟩
    · rintro ⟨⟨x, rfl⟩, hnot⟩
      exact ⟨x, fun hx => hnot ⟨x, hx, rfl⟩, rfl⟩
  have hborel : ‹MeasurableSpace X› = borel X :=
    BorelSpace.measurable_eq
  have hsub : ∀ s : Set X, @MeasurableSet X (borel X) s → MeasurableSet (i '' s) := by
    let m : MeasurableSpace X :=
      { MeasurableSet' := fun s => MeasurableSet (i '' s)
        measurableSet_empty := by simp
        measurableSet_compl := fun s hs => by
          rw [himg_compl s]
          exact hrange.diff hs
        measurableSet_iUnion := fun f hf => by
          rw [Set.image_iUnion]
          exact MeasurableSet.iUnion hf }
    have hle : borel X ≤ m := by
      refine MeasurableSpace.generateFrom_le ?_
      intro U hU
      change MeasurableSet (i '' U)
      have hUc : MeasurableSet (i '' Uᶜ) := measurableSet_image_closed hi_cont hU.isClosed_compl
      have himg : i '' U = Set.range i \ i '' Uᶜ := by
        simpa only [compl_compl] using himg_compl Uᶜ
      rw [himg]
      exact hrange.diff hUc
    intro s hs
    exact hle s hs
  refine ⟨hi_inj, hi_cont.measurable, ?_⟩
  intro s hs
  rw [hborel] at hs
  exact hsub s hs

end OMA.P_mo_358157

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi_cont hi_inj
  have hemb : MeasurableEmbedding i :=
    OMA.P_mo_358157.measurableEmbedding_of_sigmaCompact hi_cont hi_inj
  refine ⟨hemb, ?_⟩
  let eqv : X ≃ Set.range i := Equiv.ofInjective i hi_inj
  refine ⟨⟨eqv, ?_, ?_⟩, ?_⟩
  · have hcont : Continuous (eqv : X → Set.range i) := by
      have hfun : (eqv : X → Set.range i) = fun x => ⟨i x, Set.mem_range_self x⟩ := by
        ext x
        rfl
      rw [hfun]
      exact hi_cont.subtype_mk _
    exact hcont.measurable
  · intro s hs
    have hpre : eqv.symm ⁻¹' s = Subtype.val ⁻¹' (i '' s) := by
      ext ⟨y, x₀, rfl⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        refine ⟨eqv.symm ⟨i x₀, Set.mem_range_self x₀⟩, hx, ?_⟩
        have h := congrArg Subtype.val (eqv.apply_symm_apply ⟨i x₀, Set.mem_range_self x₀⟩)
        exact h
      · rintro ⟨x, hx, hix⟩
        have hsub : (⟨i x₀, Set.mem_range_self x₀⟩ : Set.range i) = eqv x := by
          ext
          exact hix.symm
        rw [hsub, eqv.symm_apply_apply]
        exact hx
    rw [hpre]
    exact (hemb.measurableSet_image.mpr hs).preimage continuous_subtype_val.measurable
  · intro x
    rfl
