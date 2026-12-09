import OMAStatements.S_mo_419317
import Mathlib

open CategoryTheory HomologicalComplex in
theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  haveI : ∀ i, Injective (K.homology i) := hK
  haveI : ∀ i, Projective (L.homology i) := hL
  let r : ∀ i, K.X i ⟶ K.homology i :=
    fun i => Injective.factorThru (K.homologyπ i) (K.iCycles i)
  have hr : ∀ i, K.iCycles i ≫ r i = K.homologyπ i := fun i => Injective.comp_factorThru _ _
  let s : ∀ i, L.homology i ⟶ L.cycles i :=
    fun i => Projective.factorThru (𝟙 _) (L.homologyπ i)
  have hs : ∀ i, s i ≫ L.homologyπ i = 𝟙 _ := fun i => Projective.factorThru_comp _ _
  have hdr : ∀ i j, K.d i j ≫ r j = 0 := by
    intro i j
    rw [← K.toCycles_i i j, Category.assoc, hr j, K.toCycles_comp_homologyπ]
  let f : K ⟶ L :=
    { f := fun i => r i ≫ (e i).hom ≫ s i ≫ L.iCycles i
      comm' := by
        intro i j _
        show (r i ≫ (e i).hom ≫ s i ≫ L.iCycles i) ≫ L.d i j =
          K.d i j ≫ (r j ≫ (e j).hom ≫ s j ≫ L.iCycles j)
        have h1 : (r i ≫ (e i).hom ≫ s i ≫ L.iCycles i) ≫ L.d i j = 0 := by
          simp only [Category.assoc, iCycles_d, Limits.comp_zero]
        have h2 : K.d i j ≫ (r j ≫ (e j).hom ≫ s j ≫ L.iCycles j) = 0 := by
          rw [← Category.assoc, hdr, Limits.zero_comp]
        rw [h1, h2] }
  have hcyc : ∀ i, cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ s i := by
    intro i
    rw [← cancel_mono (L.iCycles i), cyclesMap_i]
    show K.iCycles i ≫ (r i ≫ (e i).hom ≫ s i ≫ L.iCycles i) =
      (K.homologyπ i ≫ (e i).hom ≫ s i) ≫ L.iCycles i
    rw [← Category.assoc, hr i]
    simp only [Category.assoc]
  have hmap : ∀ i, homologyMap f i = (e i).hom := by
    intro i
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hcyc i]
    simp only [Category.assoc, hs i, Category.comp_id]
  refine ⟨f, ?_, hmap⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, hmap i]
  infer_instance
