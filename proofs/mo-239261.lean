import OMAStatements.S_mo_239261
import Mathlib

namespace OMA.P239261
open Function Manifold Set Filter Topology
open scoped ContDiff Manifold

lemma isOpenMap_of_submersion {E F HM HW M W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace HM] [TopologicalSpace HW]
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace W] [ChartedSpace HW W]
    (I : ModelWithCorners ℝ E HM) (J : ModelWithCorners ℝ F HW)
    [I.Boundaryless] [J.Boundaryless] (n : WithTop ℕ∞) (Φ : M → W)
    (h : ∀ x, IsSubmersionAt I J n Φ x) : IsOpenMap Φ := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  have hx := h x
  have hxs : x ∈ hx.domChart.source := hx.mem_domChart_source
  have hfxs : Φ x ∈ hx.codChart.source := hx.mem_codChart_source
  have ha : hx.domChart.extend I x ∈ (hx.domChart.extend I).target :=
    (hx.domChart.extend I).map_source (by rwa [hx.domChart.extend_source])
  have h1 : hx.domChart.extend I '' (U ∩ hx.domChart.source) ∈ 𝓝 (hx.domChart.extend I x) := by
    rw [← hx.domChart.map_extend_nhds_of_boundaryless hxs]
    exact image_mem_map (inter_mem (hU.mem_nhds hxU) (hx.domChart.open_source.mem_nhds hxs))
  have hπ : IsOpenMap (Prod.fst ∘ hx.equiv) :=
    isOpenMap_fst.comp hx.equiv.toHomeomorph.isOpenMap
  have h2 := hπ.image_mem_nhds h1
  have hπa : (Prod.fst ∘ hx.equiv) (hx.domChart.extend I x) = hx.codChart.extend J (Φ x) := by
    rw [← hx.writtenInCharts ha]
    simp only [Function.comp_apply, hx.domChart.extend_left_inv hxs]
  rw [hπa, ← hx.codChart.map_extend_nhds_of_boundaryless hfxs] at h2
  refine mem_of_superset (inter_mem h2 (hx.codChart.open_source.mem_nhds hfxs)) ?_
  rintro y ⟨hy, hys⟩
  obtain ⟨z, ⟨u, ⟨huU, hus⟩, rfl⟩, hz⟩ := hy
  have hut : hx.domChart.extend I u ∈ (hx.domChart.extend I).target :=
    (hx.domChart.extend I).map_source (by rwa [hx.domChart.extend_source])
  rw [← hx.writtenInCharts hut] at hz
  simp only [Function.comp_apply, hx.domChart.extend_left_inv hus] at hz
  have hΦu : Φ u ∈ hx.codChart.source := hx.source_subset_preimage_source hus
  have : Φ u = y := (hx.codChart.extend J).injOn (by rwa [hx.codChart.extend_source])
    (by rwa [hx.codChart.extend_source]) hz
  exact ⟨u, huU, this⟩

end OMA.P239261

open Function Manifold Set OMA.P239261 OMA.S_mo_239261 in
open scoped ContDiff Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_239261.main := by
  intro E F HM HW M W _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ _ I J _ _ _ _ Φ H _ _ hSub hOpen hDense
  have hall : ∀ x, IsSubmersionAt I J ∞ Φ x := fun x => hSub.isSubmersionAt x
  have heq : Φ ⁻¹' regularPrincipalValues (G := G) I J Φ H = Φ ⁻¹' principalLocus H := by
    ext x
    simp only [mem_preimage, regularPrincipalValues, mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨fun y _ => hall y, h⟩⟩
  rw [heq]
  exact ⟨hOpen.preimage hSub.contMDiff.continuous,
    hDense.preimage (isOpenMap_of_submersion I J ∞ Φ hall)⟩
