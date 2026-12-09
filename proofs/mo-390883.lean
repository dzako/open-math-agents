import OMAStatements.S_mo_390883
import Mathlib

open MeasureTheory Filter
open scoped NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_390883.main := by
  open OMA.S_mo_390883 in
  intro Ω mΩ P _ X α hX hα
  let F := Filtration.natural (fun t ω => X ω t) (fun t => (hX t).stronglyMeasurable)
  let mPath := borel Path
  let mFull := mPath.comap X
  have hle (t : ℝ≥0) : F t ≤ mFull := by
    change (⨆ j ≤ t, (inferInstance : MeasurableSpace ℝ).comap (fun ω => X ω j)) ≤ mFull
    refine iSup₂_le fun j _ => ?_
    rw [show (fun ω => X ω j) = (fun p : Path => p j) ∘ X by rfl]
    rw [← MeasurableSpace.comap_comp]
    apply MeasurableSpace.comap_mono
    let : MeasurableSpace Path := mPath
    have : BorelSpace Path := ⟨rfl⟩
    have he : Continuous (fun p : Path => p j) := continuous_eval_const j
    exact he.measurable.comap_le
  let T : MeasurableSpace ℝ≥0 := inferInstance
  have hjoint : Measurable[T.prod mFull] (fun p : ℝ≥0 × Ω => α p.1 p.2) := by
    let : MeasurableSpace Ω := mFull
    apply measurable_of_tendsto_metrizable (f := fun n : ℕ => fun p : ℝ≥0 × Ω =>
      α (min p.1 n) p.2)
    · intro n
      let clip (p : ℝ≥0 × Ω) : Set.Iic (n : ℝ≥0) := ⟨min p.1 n,Set.mem_Iic.mpr (min_le_right _ _)⟩
      have hclip : Measurable clip := (measurable_fst.min measurable_const).subtype_mk
      have hsnd : @Measurable (ℝ≥0 × Ω) Ω (T.prod mFull) (F n) Prod.snd :=
        (show @Measurable _ _ (T.prod mFull) mFull Prod.snd from measurable_snd).mono
          le_rfl (hle n)
      exact (hα n).comp (hclip.prodMk hsnd)
    · apply tendsto_pi_nhds.mpr
      intro p
      obtain ⟨N,hN⟩ := exists_nat_ge p.1
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ≥0) ≤ n := by exact_mod_cast hn
      rw [min_eq_left (hN.trans hn')]
  let Z (p : ℝ≥0 × Ω) : ℝ≥0 × Path := (p.1,X p.2)
  have hcomap : (T.prod mPath).comap Z = T.prod mFull := by
    change (T.prod mPath).comap (Prod.map id X) = _
    rw [MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
  have hfactor_meas : Measurable[(T.prod mPath).comap Z] (fun p : ℝ≥0 × Ω => α p.1 p.2) :=
    hcomap.symm ▸ hjoint
  let : MeasurableSpace (ℝ≥0 × Path) := T.prod mPath
  obtain ⟨f,hf,he⟩ := hfactor_meas.exists_eq_measurable_comp
  exact Or.inl ⟨f,hf,fun t ω => congrFun he (t,ω)⟩
