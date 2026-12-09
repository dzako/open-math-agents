import OMAStatements.S_arxiv_2111_11970
import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace OMA.P_arxiv_2111_11970

open Set Filter MeasureTheory Topology
open scoped ENNReal symmDiff Pointwise
open OMA.S_arxiv_2111_11970

theorem density_continuous {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (hcont : ∀ v : V, Continuous fun g => π g v) (v w : V) :
    Continuous (density π v w) := by
  unfold density
  exact ENNReal.continuous_ofReal.comp (((hcont v).inner continuous_const).norm.pow 2)

theorem density_one {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (hv : ‖v‖ = 1) :
    density π v v 1 = 1 := by
  unfold density
  rw [map_one]
  have h : (1 : V ≃ₗᵢ[ℂ] V) v = v := rfl
  rw [h, inner_self_eq_norm_sq_to_K, hv]
  simp

theorem mass_pos {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Measure G) [μ.IsOpenPosMeasure] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous fun g => π g v) (v : V) (hv : ‖v‖ = 1)
    (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) : 0 < mass μ π v v U := by
  have hc := density_continuous π hcont v v
  have hWo : IsOpen (U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2)))) :=
    hU.inter (isOpen_Ioi.preimage hc)
  have h1W : (1 : G) ∈ U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2))) := by
    refine ⟨h1, ?_⟩
    show ENNReal.ofReal (1 / 2) < density π v v 1
    rw [density_one π v hv]
    rw [ENNReal.ofReal_lt_one]
    norm_num
  have hpos := hWo.measure_pos μ ⟨1, h1W⟩
  have hle : ENNReal.ofReal (1 / 2) * μ (U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2))))
      ≤ mass μ π v v U := by
    unfold mass
    rw [withDensity_apply _ hU.measurableSet]
    calc ENNReal.ofReal (1 / 2) * μ (U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2))))
        = ∫⁻ _ in U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2))),
            ENNReal.ofReal (1 / 2) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ g in U ∩ (density π v v) ⁻¹' (Ioi (ENNReal.ofReal (1 / 2))),
            density π v v g ∂μ :=
          setLIntegral_mono hc.measurable (fun g hg => le_of_lt hg.2)
      _ ≤ ∫⁻ g in U, density π v v g ∂μ := lintegral_mono_set inter_subset_left
  have hne : ENNReal.ofReal (1 / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    norm_num
  exact lt_of_lt_of_le (ENNReal.mul_pos hne hpos.ne') hle

theorem main_aux {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous fun g => π g v)
    (hsq : ∀ v w, mass μ π v w univ ≠ ∞)
    (F : ℕ → Set G) (hopen : ∀ n, IsOpen (F n))
    (hcompact : ∀ n, IsCompact (closure (F n)))
    (hmono : Monotone F) (hone : (1 : G) ∈ F 0) (hcover : ⋃ n, F n = univ) :
    ∃ v₀ : V, ‖v₀‖ = 1 ∧
      (∀ v w, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
        mass μ π v w (F n) / mass μ π v₀ v₀ (F n) ≤ C) ∧
      (∀ v w (K : Set G), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
        ∀ᶠ n in atTop, ∀ a ∈ K, ∀ b ∈ K,
          mass μ π v w (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F n) ≤ ε) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv₀ : ‖(‖v‖⁻¹ : ℂ) • v‖ = 1 := norm_smul_inv_norm hv
  have hpos : 0 < mass μ π ((‖v‖⁻¹ : ℂ) • v) ((‖v‖⁻¹ : ℂ) • v) (F 0) :=
    mass_pos μ π hcont _ hv₀ (F 0) (hopen 0) hone
  have hden : ∀ n, mass μ π ((‖v‖⁻¹ : ℂ) • v) ((‖v‖⁻¹ : ℂ) • v) (F 0)
      ≤ mass μ π ((‖v‖⁻¹ : ℂ) • v) ((‖v‖⁻¹ : ℂ) • v) (F n) :=
    fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨(‖v‖⁻¹ : ℂ) • v, hv₀, ?_, ?_⟩
  · intro x y
    exact ⟨_, ENNReal.div_ne_top (hsq x y) hpos.ne',
      fun n => ENNReal.div_le_div (measure_mono (subset_univ _)) (hden n)⟩
  · intro x y K hK ε hε
    have htail : Tendsto (fun m => mass μ π x y (F m)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := mass μ π x y) (s := fun m => (F m)ᶜ)
        (fun i => ((hopen i).measurableSet.compl).nullMeasurableSet)
        (fun i j hij => compl_subset_compl.mpr (hmono hij))
        ⟨0, ne_top_of_le_ne_top (hsq x y) (measure_mono (subset_univ _))⟩
      have hI : (⋂ n, (F n)ᶜ) = ∅ := by
        rw [← compl_iUnion, hcover, compl_univ]
      rw [hI, measure_empty] at h
      exact h
    have hεc : 0 < ε * mass μ π ((‖v‖⁻¹ : ℂ) • v) ((‖v‖⁻¹ : ℂ) • v) (F 0) :=
      ENNReal.mul_pos hε.ne' hpos.ne'
    obtain ⟨m, hm⟩ := (htail.eventually (gt_mem_nhds hεc)).exists
    have hKc : IsCompact (K * closure (F m) * K⁻¹) := (hK.mul (hcompact m)).mul hK.inv
    obtain ⟨N, hN⟩ := hKc.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
      hmono.directed_le
    filter_upwards [eventually_ge_atTop (max N m)] with n hn a ha b hb
    have hsub : F n ∆ shifted (F n) a b ⊆ (F m)ᶜ := by
      intro g hg hgm
      have h1 : g ∈ F n := hmono (le_of_max_le_right hn) hgm
      have h2 : g ∈ shifted (F n) a b := by
        show b * g * a⁻¹ ∈ F n
        exact hmono (le_of_max_le_left hn)
          (hN ⟨_, ⟨b, hb, g, subset_closure hgm, rfl⟩, a⁻¹, inv_mem_inv.mpr ha, rfl⟩)
      rw [mem_symmDiff] at hg
      tauto
    calc _ ≤ mass μ π x y (F m)ᶜ / mass μ π ((‖v‖⁻¹ : ℂ) • v) ((‖v‖⁻¹ : ℂ) • v) (F 0) :=
          ENNReal.div_le_div (measure_mono hsub) (hden n)
      _ ≤ ε := ENNReal.div_le_of_le_mul hm.le

theorem solution_main : type_of% @OMA.S_arxiv_2111_11970.main := by
  intros
  apply main_aux <;> assumption

end OMA.P_arxiv_2111_11970

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main :=
  OMA.P_arxiv_2111_11970.solution_main
