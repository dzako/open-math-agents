import OMAStatements.S_arxiv_2503_19734
import Mathlib

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace OMA.P_arxiv_2503_19734

open OMA.S_arxiv_2503_19734

theorem part_one (k : ℕ) (A : Set (sphere (0 : Space k) 1)) (hA : MeasurableSet A) :
    surface k A = k * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
  rw [surface, Measure.toSphere_apply' _ hA, finrank_euclideanSpace_fin]

theorem part_two (k : ℕ) (hk : 0 < k) (f : Space k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1)) *
        (∫⁻ u, f (r • (u : Space k)) ∂surface k) := by
  have : Nontrivial (Space k) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk)
  have : IsFiniteMeasure (surface k) := by unfold surface; infer_instance
  set h := homeomorphUnitSphereProd (Space k)
  set F : sphere (0 : Space k) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => f (h.symm p : Space k)
  have hF : Measurable F :=
    hf.comp (continuous_subtype_val.comp h.symm.continuous).measurable
  have hMP := (volume : Measure (Space k)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hMP
  have hG : Measurable fun r : ℝ => ∫⁻ u, f (r • (u : Space k)) ∂surface k := by
    have : Measurable (Function.uncurry fun (r : ℝ) (u : sphere (0 : Space k) 1) =>
        f (r • (u : Space k))) :=
      hf.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
    exact this.lintegral_prod_right'
  calc (∫⁻ x, f x)
      = ∫⁻ x in ({0}ᶜ : Set (Space k)), f x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (Space k)), f x ∂(volume.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (Space k)), F (h x) ∂(volume.comap Subtype.val) := by
        simp only [F, Homeomorph.symm_apply_apply]
    _ = ∫⁻ p, F p ∂((surface k).prod (Measure.volumeIoiPow (k - 1))) :=
        hMP.lintegral_comp_emb h.measurableEmbedding F
    _ = ∫⁻ r, ∫⁻ u, F (u, r) ∂surface k ∂(Measure.volumeIoiPow (k - 1)) :=
        lintegral_prod_symm' _ hF
    _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (k - 1)) *
          ∫⁻ u, f (r.1 • (u : Space k)) ∂surface k ∂(volume.comap Subtype.val) := by
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
        · rfl
        · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
        · exact hG.comp measurable_subtype_coe
    _ = _ := lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ u, f (r • (u : Space k)) ∂surface k)

theorem solution_main : type_of% @OMA.S_arxiv_2503_19734.main :=
  fun k hk f hf => ⟨fun A hA => part_one k A hA, part_two k hk f hf⟩

end OMA.P_arxiv_2503_19734

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main :=
  OMA.P_arxiv_2503_19734.solution_main
