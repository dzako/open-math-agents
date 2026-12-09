import OMAStatements.S_mo_384536

namespace OMA.S_mo_384536.Proof

open MeasureTheory ENNReal Set

private lemma good_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {γ δ : ℝ≥0∞} {K : Set X}
    (hγδ : γ ≤ δ) (h : Good μ f g γ K) : Good μ f g δ K :=
  ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hγδ⟩

private lemma continuousOn_insert_of_isCompact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : X → Y} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hf : ContinuousOn f K₀) (x₀ : X) : ContinuousOn f (insert x₀ K₀) := by
  by_cases hx₀ : x₀ ∈ K₀
  · rwa [insert_eq_of_mem hx₀]
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hxK
    · have hnhd : K₀ᶜ ∈ nhds x := hK₀.isClosed.isOpen_compl.mem_nhds hx₀
      rw [← continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds hnhd)]
      refine continuousWithinAt_singleton.mono ?_
      intro y hy
      rcases hy with ⟨rfl | hyK, hyc⟩
      · exact rfl
      · exact absurd hyK hyc
    · have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hxK)
      have hnhd : ({x₀}ᶜ : Set X) ∈ nhds x := isClosed_singleton.isOpen_compl.mem_nhds hne
      rw [← continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds hnhd)]
      refine (hf x hxK).mono ?_
      intro y hy
      rcases hy with ⟨rfl | hyK, hyc⟩
      · exact absurd rfl hyc
      · exact hyK

private lemma good_inter_edist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {δ ε : ℝ≥0∞} {K₀ : Set X}
    (hμ : μ {x | δ < edist (f x) (g x)} < δ) (hδtop : δ < ⊤)
    (hε : ε = δ - μ {x | δ < edist (f x) (g x)})
    (hK₀ : Good μ f g ε K₀) :
    Good μ f g δ (K₀ ∩ {x | edist (f x) (g x) ≤ δ}) := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀.1
  have hf_cont : Continuous (K₀.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp hK₀.2.1
  have hg_cont : Continuous (K₀.domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp hK₀.2.2.1
  have hcont : Continuous (fun x : K₀ => edist (K₀.domRestrict f x) (K₀.domRestrict g x)) :=
    hf_cont.edist hg_cont
  have hcomp_sub :
      IsCompact ((fun x : K₀ => edist (K₀.domRestrict f x) (K₀.domRestrict g x)) ⁻¹' Iic δ) :=
    (isClosed_Iic.preimage hcont).isCompact
  have himg :
      Subtype.val ''
          ((fun x : K₀ => edist (K₀.domRestrict f x) (K₀.domRestrict g x)) ⁻¹' Iic δ) =
        K₀ ∩ {x | edist (f x) (g x) ≤ δ} := by
    ext x
    constructor
    · rintro ⟨⟨y, hyK⟩, hy, rfl⟩
      exact ⟨hyK, hy⟩
    · rintro ⟨hxK, hx⟩
      exact ⟨⟨x, hxK⟩, hx, rfl⟩
  have hcomp : IsCompact (K₀ ∩ {x | edist (f x) (g x) ≤ δ}) := by
    rw [← himg]
    exact hcomp_sub.image continuous_subtype_val
  refine ⟨hcomp, hK₀.2.1.mono inter_subset_left, hK₀.2.2.1.mono inter_subset_left, ?_⟩
  have hcompl : (K₀ ∩ {x | edist (f x) (g x) ≤ δ})ᶜ ⊆
      K₀ᶜ ∪ {x | δ < edist (f x) (g x)} := by
    intro x hx
    by_cases hxK : x ∈ K₀
    · refine Or.inr ?_
      change δ < edist (f x) (g x)
      exact not_le.mp fun (h : edist (f x) (g x) ≤ δ) => hx ⟨hxK, h⟩
    · exact Or.inl hxK
  have hle : μ (K₀ ∩ {x | edist (f x) (g x) ≤ δ})ᶜ ≤
      μ K₀ᶜ + μ {x | δ < edist (f x) (g x)} :=
    (measure_mono hcompl).trans (measure_union_le _ _)
  have hfin : μ {x | δ < edist (f x) (g x)} ≠ ⊤ := ne_of_lt (hμ.trans hδtop)
  have hlt : μ K₀ᶜ + μ {x | δ < edist (f x) (g x)} <
      ε + μ {x | δ < edist (f x) (g x)} :=
    ENNReal.add_lt_add_right hfin hK₀.2.2.2
  rw [hε, tsub_add_cancel_of_le hμ.le] at hlt
  exact lt_of_le_of_lt hle hlt

private lemma main_proof :
    ∀ (X Y : Type*) [MetricSpace X] [LocallyCompactSpace X] [MetricSpace Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → Y),
      Measurable f → Measurable g →
      (let D (x : X) := edist (f x) (g x)
       let P := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
       let M := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
       let F := sInf {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
       ((∀ δ > 0, ∃ K, Good μ f g δ K) → P = (⨆ x, D x) ∧ M = F) ∧
       (∀ δ > 0, (¬ ∃ K, Good μ f g δ K) → P = 0 ∧ δ ≤ M)) := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  dsimp only
  set D : X → ℝ≥0∞ := fun x => edist (f x) (g x)
  set Pset : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
  set Mset : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
  set Fset : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
  set P := sInf Pset
  set M := sInf Mset
  set F := sInf Fset
  constructor
  · intro hgood
    constructor
    · apply le_antisymm
      · by_contra hlt
        rw [not_le] at hlt
        obtain ⟨γ, hSγ, hγP⟩ := exists_between hlt
        have hγ0 : 0 < γ := zero_le.trans_lt hSγ
        have hγmem : γ ∈ Pset := ⟨hγ0, fun K _ x _ => (le_iSup D x).trans hSγ.le⟩
        exact absurd (sInf_le hγmem) (not_le_of_gt hγP)
      · refine iSup_le fun x₀ => ?_
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨δ, hδmem, hδx⟩ := sInf_lt_iff.mp hlt
        obtain ⟨K₀, hK₀⟩ := hgood δ hδmem.1
        have hK : Good μ f g δ (insert x₀ K₀) :=
          ⟨hK₀.1.insert x₀, continuousOn_insert_of_isCompact hK₀.1 hK₀.2.1 x₀,
            continuousOn_insert_of_isCompact hK₀.1 hK₀.2.2.1 x₀,
            (measure_mono (compl_subset_compl.mpr (subset_insert x₀ K₀))).trans_lt hK₀.2.2.2⟩
        exact absurd (hδmem.2 (insert x₀ K₀) hK x₀ (mem_insert _ _)) (not_le_of_gt hδx)
    · apply le_antisymm
      · refine le_sInf fun δ hδ => ?_
        by_cases hδtop : δ = ⊤
        · rw [hδtop]
          exact le_top
        · have hδlt : δ < ⊤ := lt_top_iff_ne_top.mpr hδtop
          set ε := δ - μ {x | δ < D x}
          have hε : 0 < ε := tsub_pos_iff_lt.mpr hδ.2
          obtain ⟨K₀, hK₀⟩ := hgood ε hε
          have hK := good_inter_edist_le hδ.2 hδlt rfl hK₀
          exact sInf_le ⟨hδ.1, K₀ ∩ {x | D x ≤ δ}, hK, fun _ hx => hx.2⟩
      · refine le_sInf fun δ hδ => ?_
        rcases hδ with ⟨hδ0, K, hK, hKD⟩
        have hsub : {x | δ < D x} ⊆ Kᶜ := fun x hx hxK => absurd (hKD x hxK) (not_le_of_gt hx)
        exact sInf_le ⟨hδ0, (measure_mono hsub).trans_lt hK.2.2.2⟩
  · intro δ hδ0 hnone
    constructor
    · by_contra hne
      have hP0 : 0 < P := pos_iff_ne_zero.mpr hne
      obtain ⟨a, ha0, haP⟩ := exists_between hP0
      set γ := min δ a
      have hγ0 : 0 < γ := lt_min hδ0 ha0
      have hγmem : γ ∈ Pset :=
        ⟨hγ0, fun K hK => False.elim (hnone ⟨K, good_mono (min_le_left _ _) hK⟩)⟩
      exact absurd (sInf_le hγmem) (not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) haP))
    · refine le_sInf fun γ hγ => ?_
      by_contra hlt
      exact hnone ⟨_, good_mono (le_of_not_ge hlt) hγ.2.choose_spec.1⟩

end OMA.S_mo_384536.Proof

theorem OMA.solution : type_of% @OMA.S_mo_384536.main :=
  OMA.S_mo_384536.Proof.main_proof
