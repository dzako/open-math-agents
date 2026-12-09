import OMAStatements.S_mo_268729
import Mathlib

/-!
# Proof of OMA.S_mo_268729.main

Establishes the finite 21-point algebraic characterization of realizable ordering
probabilities on `Fin 3`:
- (`⇐`) Realizes any 21-point stochastic weight table `w : Fin 3 → Fin 21 → ℝ` via
  weighted Dirac sums `atomicMeasure (fun j => (j : ℝ)) (w i)` and evaluates the
  product measure of `orderEvent pi` via `Measure.pi_eq`.
- (`⇒`) Proves the finite-dimensional barycenter theorem `integral_mem_convexHull` by
  induction on `Module.finrank ℝ W` using Hahn-Banach separation on the simplex interior
  in the span, then applies Carathéodory's theorem to compress each marginal sequentially
  to at most 7 support points, and order-compresses the union of at most 21 support points
  into `Fin 21`.
-/

namespace OMA.P_mo_268729

open MeasureTheory Filter Topology OMA.S_mo_268729
open scoped BigOperators ENNReal

section Barycenter

private lemma integral_mem_convexHull_aux :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (f : Ω → E) (hf_int : Integrable f ν)
      (W : Submodule ℝ E) (hW_span : Submodule.span ℝ (Set.range f) ≤ W)
      (h0 : (0 : E) ∈ Set.range f)
      (hk : Module.finrank ℝ W ≤ k),
      ∫ ω, f ω ∂ν ∈ convexHull ℝ (Set.range f) := by
  classical
  intro k
  induction k with
  | zero =>
    intro E _ _ _ Ω _ ν _ f _ W hW_span h0 hk
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hf0 : ∀ ω, f ω = 0 := fun ω => by
      have : f ω ∈ W := hW_span (Submodule.subset_span ⟨ω, rfl⟩)
      rw [hW0, Submodule.mem_bot] at this
      exact this
    have hint0 : ∫ ω, f ω ∂ν = 0 := by simp [hf0]
    rw [hint0]
    exact subset_convexHull ℝ (Set.range f) h0
  | succ k ih =>
    intro E _ _ _ Ω _ ν _ f hf_int W hW_span h0 hk
    by_cases hmem : ∫ ω, f ω ∂ν ∈ convexHull ℝ (Set.range f)
    · exact hmem
    let W₀ : Submodule ℝ E := Submodule.span ℝ (Set.range f)
    have hle_k : Module.finrank ℝ W₀ ≤ k + 1 :=
      (Submodule.finrank_mono hW_span).trans hk
    by_cases hdim0 : Module.finrank ℝ W₀ = 0
    · have hW0 : W₀ = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      have hf0 : ∀ ω, f ω = 0 := fun ω => by
        have : f ω ∈ W₀ := Submodule.subset_span ⟨ω, rfl⟩
        rw [hW0, Submodule.mem_bot] at this
        exact this
      have hint0 : ∫ ω, f ω ∂ν = 0 := by simp [hf0]
      rw [hint0]
      exact subset_convexHull ℝ (Set.range f) h0
    have hdim_pos : 0 < Module.finrank ℝ W₀ := Nat.pos_of_ne_zero hdim0
    let fW : Ω → W₀ := fun ω => ⟨f ω, Submodule.subset_span ⟨ω, rfl⟩⟩
    obtain ⟨q, hq⟩ := W₀.subtype.exists_leftInverse_of_injective W₀.ker_subtype
    let qL : E →L[ℝ] W₀ := ⟨q, q.continuous_of_finiteDimensional⟩
    let iL : W₀ →L[ℝ] E := ⟨W₀.subtype, W₀.subtype.continuous_of_finiteDimensional⟩
    have hfW_q : ∀ ω, q (f ω) = fW ω := fun ω => LinearMap.congr_fun hq (fW ω)
    have hfW_eq : fW = fun ω => qL (f ω) := funext fun ω => (hfW_q ω).symm
    have hfW_int : Integrable fW ν := by
      rw [hfW_eq]
      exact qL.integrable_comp hf_int
    have hi_int : iL (∫ ω, fW ω ∂ν) = ∫ ω, f ω ∂ν := by
      rw [← iL.integral_comp_comm hfW_int]
      simp [iL, fW]
    let S' : Set W₀ := Set.range fW
    have h0' : (0 : W₀) ∈ S' := by
      rcases h0 with ⟨ω₀, hω₀⟩
      exact ⟨ω₀, Subtype.ext hω₀⟩
    have hS'_span : Submodule.span ℝ S' = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : (y : E) ∈ Submodule.span ℝ (Set.range f) := y.2
      have hmap : y ∈ Submodule.map q (Submodule.span ℝ (Set.range f)) :=
        ⟨y.1, hy, LinearMap.congr_fun hq y⟩
      rw [Submodule.map_span] at hmap
      have himg : q '' Set.range f = S' := by
        ext z
        simp only [Set.mem_image, Set.mem_range, S']
        constructor
        · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
          exact ⟨ω, (hfW_q ω).symm⟩
        · rintro ⟨ω, rfl⟩
          exact ⟨f ω, ⟨ω, rfl⟩, hfW_q ω⟩
      rwa [himg] at hmap
    obtain ⟨B, hBS', hB_span, hB_li⟩ := exists_linearIndependent ℝ S'
    have hB_top : Submodule.span ℝ (Set.range ((↑) : B → W₀)) = ⊤ := by
      rw [Subtype.range_coe, hB_span, hS'_span]
    let b₀ : Module.Basis B ℝ W₀ :=
      (Module.Basis.span hB_li).map ((LinearEquiv.ofEq _ _ hB_top).trans Submodule.topEquiv)
    letI : Fintype B := IsNoetherian.fintypeBasisIndex b₀
    let d : ℕ := Fintype.card B
    let b : Module.Basis (Fin d) ℝ W₀ := b₀.reindex (Fintype.equivFin B)
    have hb_mem : ∀ i : Fin d, b i ∈ S' := fun i => by
      have hi : b i ∈ B := by
        dsimp [b, b₀]
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.span_apply]
        exact ((Fintype.equivFin B).symm i).2
      exact hBS' hi
    let U : Set W₀ := { y : W₀ | (∀ i : Fin d, 0 < b.repr y i) ∧ ∑ i : Fin d, b.repr y i < 1 }
    have hcont_repr : ∀ i : Fin d, Continuous fun y : W₀ => b.repr y i := fun i => by
      have h : (fun y : W₀ => b.repr y i) = fun y : W₀ => b.equivFun y i := funext fun _ => rfl
      rw [h]
      exact (continuous_apply i).comp b.equivFun.toLinearMap.continuous_of_finiteDimensional
    have hU_open : IsOpen U := by
      have h1 : IsOpen { y : W₀ | ∀ i : Fin d, 0 < b.repr y i } := by
        have heq : { y : W₀ | ∀ i : Fin d, 0 < b.repr y i } =
            ⋂ i : Fin d, { y : W₀ | 0 < b.repr y i } := by
          ext y
          simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont_repr i)
      have h2 : IsOpen { y : W₀ | ∑ i : Fin d, b.repr y i < 1 } := by
        refine isOpen_lt ?_ continuous_const
        exact continuous_finsetSum _ fun i _ => hcont_repr i
      exact h1.inter h2
    let y₀ : W₀ := (1 / (d + 1 : ℝ)) • ∑ i : Fin d, b i
    have hy₀_repr : ∀ i : Fin d, b.repr y₀ i = 1 / (d + 1 : ℝ) := fun i => by
      dsimp [y₀]
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, map_sum, Finset.sum_apply']
      simp [Module.Basis.repr_self, smul_eq_mul]
    have hy₀_U : y₀ ∈ U := by
      refine ⟨fun i => ?_, ?_⟩
      · rw [hy₀_repr]
        positivity
      · simp_rw [hy₀_repr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hd0 : (0 : ℝ) < d + 1 := by positivity
        rw [mul_one_div, div_lt_one hd0]
        linarith
    have hU_sub : U ⊆ convexHull ℝ S' := by
      intro y hyU
      let pts : Option (Fin d) → W₀ := fun
        | none => 0
        | some i => b i
      let wt : Option (Fin d) → ℝ := fun
        | none => 1 - ∑ i : Fin d, b.repr y i
        | some i => b.repr y i
      have hwt_nonneg : ∀ j ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ wt j := by
        rintro (i | i) _
        · exact sub_nonneg.mpr hyU.2.le
        · exact (hyU.1 i).le
      have hwt_sum : ∑ j ∈ (Finset.univ : Finset (Option (Fin d))), wt j = 1 := by
        rw [Fintype.sum_option]
        dsimp [wt]
        ring
      have hpts_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin d))), pts j ∈ S' := by
        rintro (i | i) _
        · exact h0'
        · exact hb_mem i
      have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Option (Fin d)))
        hwt_nonneg (by rw [hwt_sum]; exact zero_lt_one) hpts_mem
      rw [Finset.centerMass_eq_of_sum_1 _ pts hwt_sum, Fintype.sum_option] at hcm
      have hy_eq : ∑ i : Fin d, wt (some i) • pts (some i) + wt none • pts none = y := by
        dsimp [wt, pts]
        rw [smul_zero, add_zero]
        exact b.sum_repr y
      rwa [add_comm, hy_eq] at hcm
    have hy₀_int : y₀ ∈ interior (convexHull ℝ S') :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU_open.mem_nhds hy₀_U) hU_sub)
    let mW : W₀ := ∫ ω, fW ω ∂ν
    have hmW_not_in : mW ∉ convexHull ℝ S' := by
      intro hmW
      have himg : iL.toLinearMap '' convexHull ℝ S' = convexHull ℝ (iL.toLinearMap '' S') :=
        LinearMap.image_convexHull _ _
      have himg_S : iL.toLinearMap '' S' = Set.range f := by
        ext z
        simp only [Set.mem_image, S', Set.mem_range, iL]
        constructor
        · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
          exact ⟨ω, rfl⟩
        · rintro ⟨ω, rfl⟩
          exact ⟨fW ω, ⟨ω, rfl⟩, rfl⟩
      have hin : ∫ ω, f ω ∂ν ∈ convexHull ℝ (Set.range f) := by
        rw [← hi_int, ← himg_S, ← himg]
        exact ⟨mW, hmW, rfl⟩
      exact hmem hin
    have hmW_not_int : mW ∉ interior (convexHull ℝ S') :=
      fun h => hmW_not_in (interior_subset h)
    obtain ⟨ℓ, hℓ_lt⟩ := geometric_hahn_banach_open_point
      (convex_convexHull ℝ S').interior isOpen_interior hmW_not_int
    have hℓ_le : ∀ z ∈ convexHull ℝ S', ℓ z ≤ ℓ mW := by
      intro z hz
      have hseq : ∀ n : ℕ, ℓ ((1 - 1 / (n + 2 : ℝ)) • z + (1 / (n + 2 : ℝ)) • y₀) ≤ ℓ mW := by
        intro n
        let s : ℝ := 1 / (n + 2 : ℝ)
        have hs_pos : 0 < s := by positivity
        have hs_lt : s < 1 := by
          dsimp [s]
          rw [div_lt_one (by positivity : (0 : ℝ) < n + 2)]
          linarith
        let φ : W₀ ≃ₜ W₀ :=
          (Homeomorph.smulOfNeZero s hs_pos.ne').trans (Homeomorph.addLeft ((1 - s) • z))
        have hφ_open : IsOpen (φ '' U) := φ.isOpen_image.mpr hU_open
        have hφ_sub : φ '' U ⊆ convexHull ℝ S' := by
          rintro _ ⟨u, hu, rfl⟩
          dsimp [φ]
          exact convex_convexHull ℝ S' hz (hU_sub hu) (sub_nonneg.mpr hs_lt.le) hs_pos.le
            (by rw [Units.val_mk0]; ring)
        have hpt_int : (1 - s) • z + s • y₀ ∈ interior (convexHull ℝ S') :=
          mem_interior_iff_mem_nhds.mpr
            (Filter.mem_of_superset (hφ_open.mem_nhds ⟨y₀, hy₀_U, rfl⟩) hφ_sub)
        exact (hℓ_lt _ hpt_int).le
      have htend : Tendsto (fun n : ℕ =>
          ℓ ((1 - 1 / (n + 2 : ℝ)) • z + (1 / (n + 2 : ℝ)) • y₀)) atTop (nhds (ℓ z)) := by
        have h0lim : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h1 : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) • z + (1 / (n + 2 : ℝ)) • y₀)
            atTop (nhds ((1 - (0 : ℝ)) • z + (0 : ℝ) • y₀)) :=
          ((tendsto_const_nhds.sub h0lim).smul tendsto_const_nhds).add
            (h0lim.smul tendsto_const_nhds)
        have h1' : (1 - (0 : ℝ)) • z + (0 : ℝ) • y₀ = z := by simp
        rw [h1'] at h1
        exact ℓ.continuous.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Eventually.of_forall hseq)
    have hℓ_int_eq : ∫ ω, (ℓ mW - ℓ (fW ω)) ∂ν = 0 := by
      have hint_ℓ : Integrable (fun ω => ℓ (fW ω)) ν := ℓ.integrable_comp hfW_int
      have huniv : ν.real Set.univ = 1 := by simp [Measure.real_def]
      rw [integral_sub (integrable_const _) hint_ℓ, integral_const, huniv, smul_eq_mul,
        one_mul, ℓ.integral_comp_comm hfW_int, sub_self]
    have hae_eq : ∀ᵐ ω ∂ν, ℓ (fW ω) = ℓ mW := by
      have h0_ae := (integral_eq_zero_iff_of_nonneg
        (fun ω => sub_nonneg.mpr (hℓ_le _ (subset_convexHull ℝ S' ⟨ω, rfl⟩)))
        ((integrable_const _).sub (ℓ.integrable_comp hfW_int))).mp hℓ_int_eq
      filter_upwards [h0_ae] with ω hω
      simp only [Pi.zero_apply] at hω
      linarith
    let S₀ : Set Ω := { ω | ℓ (fW ω) = ℓ mW }
    have hS₀_compl : ν S₀ᶜ = 0 := ae_iff.mp hae_eq
    have hS₀_ne : S₀.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h1 : ν Set.univ = 1 := measure_univ
      rw [← Set.compl_empty, ← hemp, hS₀_compl] at h1
      exact zero_ne_one h1
    obtain ⟨ω₀, hω₀⟩ := hS₀_ne
    let g : Ω → E := fun ω => if ω ∈ S₀ then f ω else f ω₀
    have hg_ae : g =ᵐ[ν] f := by
      filter_upwards [hae_eq] with ω hω
      simp [g, S₀, hω]
    have hg_int : Integrable g ν := hf_int.congr hg_ae.symm
    have hg_int_eq : ∫ ω, g ω ∂ν = ∫ ω, f ω ∂ν := integral_congr_ae hg_ae
    have hg_range : Set.range g ⊆ Set.range f := by
      rintro _ ⟨ω, rfl⟩
      dsimp [g]
      split_ifs <;> exact ⟨_, rfl⟩
    let h : Ω → E := fun ω => g ω - f ω₀
    have hh_int : Integrable h ν := hg_int.sub (integrable_const _)
    have hh0 : (0 : E) ∈ Set.range h := ⟨ω₀, by simp [h, g, hω₀]⟩
    let K : Submodule ℝ W₀ := LinearMap.ker ℓ.toLinearMap
    let W' : Submodule ℝ E := Submodule.map W₀.subtype K
    have hW'_span : Submodule.span ℝ (Set.range h) ≤ W' := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ω, rfl⟩
      have hmemK : (if ω ∈ S₀ then fW ω else fW ω₀) - fW ω₀ ∈ K := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        dsimp [S₀] at hω₀ ⊢
        split_ifs with hω
        · rw [hω, hω₀, sub_self]
        · rw [sub_self]
      refine ⟨_, hmemK, ?_⟩
      dsimp [h, g, fW]
      split_ifs <;> simp
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hy_mem : y₀ ∈ K := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy_mem
      have hy_lt : ℓ y₀ < ℓ mW := hℓ_lt y₀ hy₀_int
      have hmW_mem : mW ∈ K := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmW_mem
      linarith
    have hW'_dim : Module.finrank ℝ W' ≤ k := by
      have heq : Module.finrank ℝ W' = Module.finrank ℝ K :=
        (Submodule.equivMapOfInjective W₀.subtype W₀.injective_subtype K).symm.finrank_eq
      rw [heq]
      have hlt : Module.finrank ℝ K < Module.finrank ℝ W₀ := Submodule.finrank_lt hK_ne_top
      exact Nat.le_of_lt_succ (hlt.trans_le hle_k)
    have hh_hull := ih ν h hh_int W' hW'_span hh0 hW'_dim
    have hshift : ∫ ω, g ω ∂ν ∈ convexHull ℝ (Set.range g) := by
      have himg_hull := (AffineEquiv.vaddConst ℝ (f ω₀)).toAffineMap.image_convexHull (Set.range h)
      have himg_set : (fun z : E => z + f ω₀) '' Set.range h = Set.range g := by
        ext z
        simp only [Set.mem_image, Set.mem_range, h]
        constructor
        · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
          exact ⟨ω, (sub_add_cancel _ _).symm⟩
        · rintro ⟨ω, rfl⟩
          exact ⟨g ω - f ω₀, ⟨ω, rfl⟩, sub_add_cancel _ _⟩
      have hint_h : ∫ ω, h ω ∂ν = (∫ ω, g ω ∂ν) - f ω₀ := by
        dsimp [h]
        have huniv : ν.real Set.univ = 1 := by simp [Measure.real_def]
        rw [integral_sub hg_int (integrable_const _), integral_const, huniv, one_smul]
      have hadd_in : (∫ ω, h ω ∂ν) + f ω₀ ∈ (fun z : E => z + f ω₀) '' convexHull ℝ (Set.range h) :=
        ⟨∫ ω, h ω ∂ν, hh_hull, rfl⟩
      rw [hint_h, sub_add_cancel] at hadd_in
      change _ ∈ (AffineEquiv.vaddConst ℝ (f ω₀)).toAffineMap '' convexHull ℝ (Set.range h) at hadd_in
      rw [himg_hull] at hadd_in
      change _ ∈ convexHull ℝ ((fun z : E => z + f ω₀) '' Set.range h) at hadd_in
      rwa [himg_set] at hadd_in
    rw [← hg_int_eq]
    exact convexHull_mono hg_range hshift

private lemma integral_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (f : Ω → E) (hf_int : Integrable f ν) :
    ∫ ω, f ω ∂ν ∈ convexHull ℝ (Set.range f) := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun x _ => h.false x
    have h1 : ν Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  let g : Ω → E := fun ω => f ω - f ω₀
  have hg_int : Integrable g ν := hf_int.sub (integrable_const _)
  have hg_hull : ∫ ω, g ω ∂ν ∈ convexHull ℝ (Set.range g) :=
    integral_mem_convexHull_aux (Module.finrank ℝ E) ν g hg_int ⊤ le_top ⟨ω₀, sub_self _⟩
      (finrank_top ℝ E).le
  have himg_hull := (AffineEquiv.vaddConst ℝ (f ω₀)).toAffineMap.image_convexHull (Set.range g)
  have himg_set : (fun z : E => z + f ω₀) '' Set.range g = Set.range f := by
    ext z
    simp only [Set.mem_image, Set.mem_range, g]
    constructor
    · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
      exact ⟨ω, (sub_add_cancel _ _).symm⟩
    · rintro ⟨ω, rfl⟩
      exact ⟨f ω - f ω₀, ⟨ω, rfl⟩, sub_add_cancel _ _⟩
  have hint_g : ∫ ω, g ω ∂ν = (∫ ω, f ω ∂ν) - f ω₀ := by
    dsimp [g]
    have huniv : ν.real Set.univ = 1 := by simp [Measure.real_def]
    rw [integral_sub hf_int (integrable_const _), integral_const, huniv, one_smul]
  have hadd_in : (∫ ω, g ω ∂ν) + f ω₀ ∈ (fun z : E => z + f ω₀) '' convexHull ℝ (Set.range g) :=
    ⟨∫ ω, g ω ∂ν, hg_hull, rfl⟩
  rw [hint_g, sub_add_cancel] at hadd_in
  change _ ∈ (AffineEquiv.vaddConst ℝ (f ω₀)).toAffineMap '' convexHull ℝ (Set.range g) at hadd_in
  rw [himg_hull] at hadd_in
  change _ ∈ convexHull ℝ ((fun z : E => z + f ω₀) '' Set.range g) at hadd_in
  rwa [himg_set] at hadd_in

private lemma integral_eq_finset_convex_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (f : Ω → E) (hf_int : Integrable f ν) :
    ∃ (pts : Fin (Module.finrank ℝ E + 1) → Ω) (wt : Fin (Module.finrank ℝ E + 1) → ℝ),
      (∀ j, 0 ≤ wt j) ∧ (∑ j, wt j = 1) ∧
        ∑ j, wt j • f (pts j) = ∫ ω, f ω ∂ν := by
  classical
  have hm := integral_mem_convexHull ν f hf_int
  rw [convexHull_eq_union] at hm
  simp only [Set.mem_iUnion, exists_prop] at hm
  obtain ⟨t, ht_sub, ht_ind, ht_mem⟩ := hm
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at ht_mem
    exact ht_mem
  have ht_card : t.card ≤ Module.finrank ℝ E + 1 := by
    simpa [Fintype.card_coe] using
      ht_ind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  rw [Finset.mem_convexHull] at ht_mem
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := ht_mem
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_eq
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  have hx₀ : ∃ ω₀ : Ω, f ω₀ = ht_ne.choose := ht_sub ht_ne.choose_spec
  let pts : Fin (Module.finrank ℝ E + 1) → Ω := fun k =>
    if hk : k.1 < t.card then
      Classical.choose (ht_sub (e ⟨k.1, hk⟩).2)
    else
      hx₀.choose
  let wt : Fin (Module.finrank ℝ E + 1) → ℝ := fun k =>
    if hk : k.1 < t.card then w (e ⟨k.1, hk⟩).1 else 0
  refine ⟨pts, wt, ?_, ?_, ?_⟩
  · intro k
    dsimp [wt]
    split_ifs with hk
    · exact hw_nonneg _ (e ⟨k.1, hk⟩).2
    · exact le_rfl
  · have hsum1 : ∑ k : Fin (Module.finrank ℝ E + 1), wt k = ∑ i : Fin t.card, w (e i).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin (Module.finrank ℝ E + 1) => k.1 < t.card)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ E + 1) => ¬ k.1 < t.card),
          wt k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : ¬ k.1 < t.card := (Finset.mem_filter.mp hk).2
        simp [wt, hnk]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ht_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        fun k hk => by
          have hk' : k.1 < t.card := (Finset.mem_filter.mp hk).2
          simp [wt, hk']
    have hsum2 : ∑ i : Fin t.card, w (e i).1 = ∑ z ∈ t, w z := by
      rw [Fintype.sum_equiv e _ (fun z : t => w z.1) (fun _ => rfl)]
      exact Finset.sum_coe_sort t w
    rw [hsum1, hsum2, hw_sum]
  · have hsum1 : ∑ k : Fin (Module.finrank ℝ E + 1), wt k • f (pts k) =
        ∑ i : Fin t.card, w (e i).1 • (e i).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin (Module.finrank ℝ E + 1) => k.1 < t.card)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ E + 1) => ¬ k.1 < t.card),
          wt k • f (pts k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : ¬ k.1 < t.card := (Finset.mem_filter.mp hk).2
        simp [wt, hnk]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ht_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        fun k hk => by
          have hk' : k.1 < t.card := (Finset.mem_filter.mp hk).2
          simp only [wt, pts, hk', dite_true]
          rw [Classical.choose_spec (ht_sub (e ⟨k.1, hk'⟩).2)]
    have hsum2 : ∑ i : Fin t.card, w (e i).1 • (e i).1 = ∑ z ∈ t, w z • z := by
      rw [Fintype.sum_equiv e _ (fun z : t => w z.1 • z.1) (fun _ => rfl)]
      exact Finset.sum_coe_sort t fun z => w z • z
    rw [hsum1, hsum2]
    exact hw_eq

end Barycenter

section Atomic

private noncomputable def atomicMeasure {N : ℕ} (pts : Fin N → ℝ) (wt : Fin N → ℝ) :
    Measure ℝ :=
  ∑ j : Fin N, ENNReal.ofReal (wt j) • Measure.dirac (pts j)

open Classical in
private lemma atomicMeasure_apply {N : ℕ} (pts : Fin N → ℝ) (wt : Fin N → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    atomicMeasure pts wt S =
      ∑ j : Fin N, ENNReal.ofReal (wt j) * (if pts j ∈ S then 1 else 0) := by
  dsimp [atomicMeasure]
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_apply]
  by_cases h : pts j ∈ S <;> simp [h]

private lemma isProbabilityMeasure_atomic {N : ℕ} (pts : Fin N → ℝ) (wt : Fin N → ℝ)
    (hwt0 : ∀ j, 0 ≤ wt j) (hwt1 : ∑ j, wt j = 1) :
    IsProbabilityMeasure (atomicMeasure pts wt) := by
  refine ⟨?_⟩
  rw [atomicMeasure_apply pts wt MeasurableSet.univ]
  simp only [Set.mem_univ, ↓reduceIte, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hwt0 j), hwt1, ENNReal.ofReal_one]

private lemma integral_atomic {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (pts : Fin N → ℝ) (wt : Fin N → ℝ) (hwt0 : ∀ j, 0 ≤ wt j)
    (f : ℝ → E) (hf_sm : StronglyMeasurable f) :
    ∫ x, f x ∂(atomicMeasure pts wt) = ∑ j : Fin N, wt j • f (pts j) := by
  dsimp [atomicMeasure]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable f (ENNReal.ofReal (wt j) • Measure.dirac (pts j)) := fun j _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp : ‖f (pts j)‖ₑ < ⊤)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac' f (pts j) hf_sm, ENNReal.toReal_ofReal (hwt0 j)]

private lemma measurableSet_orderEvent (π : Ranking) : MeasurableSet (orderEvent π) := by
  have hopen : IsOpen (orderEvent π) := by
    have h1 : IsOpen {x : Fin 3 → ℝ | x (π 0) < x (π 1)} :=
      isOpen_lt (continuous_apply _) (continuous_apply _)
    have h2 : IsOpen {x : Fin 3 → ℝ | x (π 1) < x (π 2)} :=
      isOpen_lt (continuous_apply _) (continuous_apply _)
    exact h1.inter h2
  exact hopen.measurableSet

open Classical in
private lemma pi_atomicMeasure_apply {N : ℕ} (pts : Fin 3 → Fin N → ℝ) (wt : Fin 3 → Fin N → ℝ)
    (hwt0 : ∀ i j, 0 ≤ wt i j) (hwt1 : ∀ i, ∑ j, wt i j = 1)
    {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) :
    Measure.pi (fun i => atomicMeasure (pts i) (wt i)) S =
      ENNReal.ofReal (∑ a : Fin 3 → Fin N,
        if (fun i => pts i (a i)) ∈ S then ∏ i : Fin 3, wt i (a i) else 0) := by
  classical
  have : ∀ i, IsProbabilityMeasure (atomicMeasure (pts i) (wt i)) :=
    fun i => isProbabilityMeasure_atomic (pts i) (wt i) (hwt0 i) (hwt1 i)
  let ν : Measure (Fin 3 → ℝ) :=
    ∑ a : Fin 3 → Fin N, ENNReal.ofReal (∏ i : Fin 3, wt i (a i)) •
      Measure.dirac (fun i => pts i (a i))
  have hpi : Measure.pi (fun i => atomicMeasure (pts i) (wt i)) = ν := by
    refine Measure.pi_eq fun s hs => ?_
    dsimp [ν]
    rw [Measure.finsetSum_apply]
    have hlhs : ∀ a : Fin 3 → Fin N,
        (ENNReal.ofReal (∏ i : Fin 3, wt i (a i)) •
          Measure.dirac (fun i => pts i (a i))) (Set.univ.pi s) =
          ∏ i : Fin 3, ENNReal.ofReal (wt i (a i)) * (if pts i (a i) ∈ s i then 1 else 0) := by
      intro a
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hwt0 i (a i))]
      by_cases ha : (fun i => pts i (a i)) ∈ Set.univ.pi s
      · have hi : ∀ i, pts i (a i) ∈ s i := fun i => ha i (Set.mem_univ i)
        simp [ha, hi]
      · simp only [Set.mem_univ_pi, not_forall] at ha
        obtain ⟨i₀, hi₀⟩ := ha
        rw [Set.indicator_of_notMem (by simpa [Set.mem_univ_pi] using ⟨i₀, hi₀⟩), mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀, mul_zero])).symm
    simp_rw [hlhs]
    rw [← Fintype.prod_sum fun (i : Fin 3) (j : Fin N) =>
      ENNReal.ofReal (wt i j) * (if pts i j ∈ s i then 1 else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    convert (atomicMeasure_apply (pts i) (wt i) (hs i)).symm
  rw [hpi]
  dsimp [ν]
  rw [Measure.finsetSum_apply]
  have hsum : ∀ a : Fin 3 → Fin N,
      (ENNReal.ofReal (∏ i : Fin 3, wt i (a i)) • Measure.dirac (fun i => pts i (a i))) S =
        ENNReal.ofReal (if (fun i => pts i (a i)) ∈ S then ∏ i : Fin 3, wt i (a i) else 0) := by
    intro a
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_apply]
    by_cases ha : (fun i => pts i (a i)) ∈ S <;> simp [ha]
  simp_rw [hsum]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  intro a _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hwt0 i (a i)
  · exact le_rfl

end Atomic

section MarginalReplacement

private lemma replace_marginal (μ : Fin 3 → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (i₀ : Fin 3) :
    ∃ (pts : Fin 7 → ℝ) (wt : Fin 7 → ℝ),
      (∀ j, 0 ≤ wt j) ∧ (∑ j, wt j = 1) ∧
      ∀ π : Ranking,
        Measure.pi (Function.update μ i₀ (atomicMeasure pts wt)) (orderEvent π) =
          Measure.pi μ (orderEvent π) := by
  classical
  have : ∀ i, IsProbabilityMeasure (μ i) := hμ
  let μ_rest : Fin 2 → Measure ℝ := fun k => μ (i₀.succAbove k)
  have : IsProbabilityMeasure (Measure.pi μ_rest) := inferInstance
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀
  let S : Ranking → Set (ℝ × (Fin 2 → ℝ)) := fun π => e.symm ⁻¹' orderEvent π
  have hS_meas : ∀ π, MeasurableSet (S π) :=
    fun π => (measurableSet_orderEvent π).preimage e.symm.measurable
  let Φ : ℝ → (Ranking → ℝ) := fun x π =>
    (Measure.pi μ_rest (Prod.mk x ⁻¹' S π)).toReal
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_lambda _ fun π => ?_
    exact (measurable_measure_prodMk_left (hS_meas π)).ennreal_toReal
  have hΦ_bound : ∀ x, ‖Φ x‖ ≤ (1 : ℝ) := fun x => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro π
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hle : Measure.pi μ_rest (Prod.mk x ⁻¹' S π) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hΦ_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable Φ ν := fun ν _ =>
    (integrable_const (1 : ℝ)).mono' hΦ_meas.aestronglyMeasurable (Eventually.of_forall hΦ_bound)
  have hpi_formula : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (π : Ranking),
      Measure.pi (Function.update μ i₀ ν) (orderEvent π) = ENNReal.ofReal (∫ x, Φ x π ∂ν) := by
    intro ν _ π
    let μ' : Fin 3 → Measure ℝ := Function.update μ i₀ ν
    have : ∀ i, IsProbabilityMeasure (μ' i) := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp [μ', *]
      · simp [μ', Function.update_of_ne hi, hμ i]
    have hmp := measurePreserving_piFinSuccAbove μ' i₀
    have h_rest_eq : (fun k : Fin 2 => μ' (i₀.succAbove k)) = μ_rest := by
      funext k
      exact Function.update_of_ne (Fin.succAbove_ne i₀ k) ν μ
    have hpi_map : Measure.pi μ' (orderEvent π) =
        (ν.prod (Measure.pi μ_rest)) (S π) := by
      have hpre : orderEvent π = e ⁻¹' S π := by
        ext x
        simp [S]
      rw [hpre]
      dsimp [e]
      rw [hmp.measure_preimage (hS_meas π).nullMeasurableSet]
      have hupd : μ' i₀ = ν := Function.update_self i₀ ν μ
      rw [hupd, h_rest_eq]
    rw [hpi_map, Measure.prod_apply (hS_meas π)]
    have hbound_ae : ∀ x, Measure.pi μ_rest (Prod.mk x ⁻¹' S π) ≠ ⊤ :=
      fun x => measure_ne_top _ _
    have hΦπ_int : Integrable (fun x => Φ x π) ν := by
      exact (ContinuousLinearMap.proj (R := ℝ) π : (Ranking → ℝ) →L[ℝ] ℝ).integrable_comp
        (hΦ_int ν)
    have heq_ofReal : (fun x => Measure.pi μ_rest (Prod.mk x ⁻¹' S π)) =
        fun x => ENNReal.ofReal (Φ x π) := by
      funext x
      exact (ENNReal.ofReal_toReal (hbound_ae x)).symm
    rw [heq_ofReal, ← ofReal_integral_eq_lintegral_ofReal hΦπ_int
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  obtain ⟨pts, wt, hwt0, hwt1, hcombo⟩ :=
    integral_eq_finset_convex_combo (μ i₀) Φ (hΦ_int (μ i₀))
  have hfinrank : Module.finrank ℝ (Ranking → ℝ) + 1 = 7 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ Ranking)]
    have hcard : Fintype.card Ranking = 6 := by decide
    rw [hcard]
  have hfinrank_cast : Fintype.card Ranking + 1 = 7 := by decide
  let pts7 : Fin 7 → ℝ := fun j => pts ⟨j.1, by omega⟩
  let wt7 : Fin 7 → ℝ := fun j => wt ⟨j.1, by omega⟩
  have hwt7_0 : ∀ j, 0 ≤ wt7 j := fun j => hwt0 _
  have hwt7_1 : ∑ j : Fin 7, wt7 j = 1 := by
    have heq : Finset.univ.sum wt7 = ∑ j : Fin (Module.finrank ℝ (Ranking → ℝ) + 1), wt j := by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [heq, hwt1]
  have hcombo7 : ∑ j : Fin 7, wt7 j • Φ (pts7 j) = ∫ x, Φ x ∂(μ i₀) := by
    have heq : (∑ j : Fin 7, wt7 j • Φ (pts7 j)) =
        ∑ j : Fin (Module.finrank ℝ (Ranking → ℝ) + 1), wt j • Φ (pts j) := by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [heq, hcombo]
  refine ⟨pts7, wt7, hwt7_0, hwt7_1, fun π => ?_⟩
  let ν_new := atomicMeasure pts7 wt7
  have : IsProbabilityMeasure ν_new := isProbabilityMeasure_atomic pts7 wt7 hwt7_0 hwt7_1
  rw [hpi_formula ν_new π]
  have hupd_self : Function.update μ i₀ (μ i₀) = μ := Function.update_eq_self i₀ μ
  have hpi_orig := hpi_formula (μ i₀) π
  rw [hupd_self] at hpi_orig
  rw [hpi_orig]
  congr 1
  have hint_new : (∫ x, Φ x π ∂ν_new) = (∫ x, Φ x ∂ν_new) π := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) π : (Ranking → ℝ) →L[ℝ] ℝ).integral_comp_comm
      (hΦ_int ν_new)
  have hint_old : (∫ x, Φ x π ∂(μ i₀)) = (∫ x, Φ x ∂(μ i₀)) π := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) π : (Ranking → ℝ) →L[ℝ] ℝ).integral_comp_comm
      (hΦ_int (μ i₀))
  rw [hint_new, hint_old, integral_atomic pts7 wt7 hwt7_0 Φ hΦ_meas.stronglyMeasurable, hcombo7]

end MarginalReplacement

section Compression

open Classical in
private lemma compress_aux (p : Ranking → ℝ) (pts : Fin 3 → Fin 7 → ℝ) (wt : Fin 3 → Fin 7 → ℝ)
    (hwt0 : ∀ i j, 0 ≤ wt i j) (hwt1 : ∀ i, ∑ j, wt i j = 1)
    (hp_discrete : ∀ π : Ranking,
      ∑ a : Fin 3 → Fin 7,
        (if (fun i => pts i (a i)) ∈ orderEvent π then ∏ i : Fin 3, wt i (a i) else 0) = p π)
    (U : Finset ℝ) (hU_le : U.card ≤ 21) (iso : Fin U.card ≃o U)
    (hmem : ∀ i j, pts i j ∈ U) :
    ∃ w : Fin 3 → Fin 21 → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, Finset.univ.sum (w i) = 1) ∧
      ∀ π : Ranking, orderingPolynomial w π = p π := by
  classical
  let w : Fin 3 → Fin 21 → ℝ := fun i k =>
    if hk : k.1 < U.card then
      ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => pts i j = (iso ⟨k.1, hk⟩).1), wt i j
    else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i k
    dsimp [w]
    split_ifs
    · exact Finset.sum_nonneg fun j _ => hwt0 i j
    · exact le_rfl
  · intro i
    have hsplit : ∑ k : Fin 21, w i k = ∑ r : Fin U.card,
        ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => pts i j = (iso r).1), wt i j := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin 21 => k.1 < U.card)]
      have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin 21 => ¬ k.1 < U.card), w i k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : ¬ k.1 < U.card := (Finset.mem_filter.mp hk).2
        simp [w, hnk]
      rw [hz, add_zero]
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 hU_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
        fun k hk => by
          have hk' : k.1 < U.card := (Finset.mem_filter.mp hk).2
          simp [w, hk']
    rw [hsplit]
    have hpart : ∑ r : Fin U.card,
        ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => pts i j = (iso r).1), wt i j =
        ∑ j : Fin 7, wt i j := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨iso.symm ⟨pts i j, hmem i j⟩, by simp⟩
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj₁ hj₂
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hiso : iso r₁ = iso r₂ := Subtype.ext (h1.symm.trans h2)
        exact hne (iso.injective hiso)
    rw [hpart, hwt1 i]
  · intro π
    rw [← hp_discrete π]
    dsimp [orderingPolynomial]
    let r_pos : Fin 3 → Fin 7 → Fin U.card := fun i j => iso.symm ⟨pts i j, hmem i j⟩
    let pos : Fin 3 → Fin 7 → Fin 21 := fun i j =>
      ⟨(r_pos i j).1, Nat.lt_of_lt_of_le (r_pos i j).2 hU_le⟩
    have hpos_val : ∀ i j, (pos i j).1 < U.card := fun i j => by
      dsimp [pos]
      exact (r_pos i j).2
    have hpos_iso : ∀ i j, (iso ⟨(pos i j).1, hpos_val i j⟩).1 = pts i j := fun i j => by
      have hfin : (⟨(pos i j).1, hpos_val i j⟩ : Fin U.card) = r_pos i j := Fin.ext rfl
      rw [hfin]
      exact congr_arg Subtype.val (iso.apply_symm_apply ⟨pts i j, hmem i j⟩)
    have hpos_eq_iff : ∀ i j (k : Fin 21) (hk : k.1 < U.card),
        pos i j = k ↔ pts i j = (iso ⟨k.1, hk⟩).1 := fun i j k hk => by
      constructor
      · intro h
        have hmk : (⟨(pos i j).1, hpos_val i j⟩ : Fin U.card) = ⟨k.1, hk⟩ :=
          Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) h)
        rw [← hpos_iso i j, hmk]
      · intro h
        have hinj : r_pos i j = ⟨k.1, hk⟩ := by
          dsimp [r_pos]
          rw [OrderIso.symm_apply_eq]
          exact Subtype.ext h
        have hval : (pos i j).1 = k.1 := congr_arg (Fin.val : Fin U.card → ℕ) hinj
        exact Fin.ext hval
    have hord : ∀ a : Fin 3 → Fin 7,
        ((fun i => pos i (a i)) (π 0) < (fun i => pos i (a i)) (π 1) ∧
         (fun i => pos i (a i)) (π 1) < (fun i => pos i (a i)) (π 2)) ↔
        (fun i => pts i (a i)) ∈ orderEvent π := by
      intro a
      simp only [orderEvent, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h01', h12'⟩
        have h01'' := iso.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp h01'))
        have h12'' := iso.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp h12'))
        rw [Subtype.mk_lt_mk, hpos_iso, hpos_iso] at h01'' h12''
        exact ⟨h01'', h12''⟩
      · rintro ⟨h01', h12'⟩
        have h01'' : iso ⟨(pos (π 0) (a (π 0))).1, hpos_val _ _⟩ <
            iso ⟨(pos (π 1) (a (π 1))).1, hpos_val _ _⟩ := by
          rw [Subtype.mk_lt_mk, hpos_iso, hpos_iso]
          exact h01'
        have h12'' : iso ⟨(pos (π 1) (a (π 1))).1, hpos_val _ _⟩ <
            iso ⟨(pos (π 2) (a (π 2))).1, hpos_val _ _⟩ := by
          rw [Subtype.mk_lt_mk, hpos_iso, hpos_iso]
          exact h12'
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp (iso.strictMono.lt_iff_lt.mp h01'')),
          Fin.lt_def.mpr (Fin.lt_def.mp (iso.strictMono.lt_iff_lt.mp h12''))⟩
    have hfib_sum : ∀ b : Fin 3 → Fin 21,
        (if b (π 0) < b (π 1) ∧ b (π 1) < b (π 2) then ∏ i : Fin 3, w i (b i) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 7 => (fun i => pos i (a i)) = b),
          (if (fun i => pts i (a i)) ∈ orderEvent π then ∏ i : Fin 3, wt i (a i) else 0) := by
      intro b
      have hw_fib : ∀ i : Fin 3, w i (b i) =
          ∑ j : Fin 7, (if pos i j = b i then wt i j else 0) := fun i => by
        rw [← Finset.sum_filter]
        dsimp [w]
        split_ifs with hlt
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp [hpos_eq_iff i j (b i) hlt]
        · symm
          refine Finset.sum_eq_zero fun j hj => ?_
          exfalso
          have h := (Finset.mem_filter.mp hj).2
          exact hlt (h ▸ hpos_val i j)
      have hprod_eq : ∏ i : Fin 3, w i (b i) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 7 => (fun i => pos i (a i)) = b),
            ∏ i : Fin 3, wt i (a i) := by
        simp_rw [hw_fib]
        rw [Fintype.prod_sum fun (i : Fin 3) (j : Fin 7) => if pos i j = b i then wt i j else 0]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hab : (fun i => pos i (a i)) = b
        · have hab_pt : ∀ i, pos i (a i) = b i := congr_fun hab
          simp [hab_pt]
        · have hex : ∃ i, pos i (a i) ≠ b i := by
            by_contra h
            push Not at h
            exact hab (funext h)
          obtain ⟨i₀, hi₀⟩ := hex
          rw [if_neg hab]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
      have hif_eq : ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 7 => (fun i => pos i (a i)) = b),
          (if (fun i => pts i (a i)) ∈ orderEvent π then ∏ i : Fin 3, wt i (a i) else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 7 => (fun i => pos i (a i)) = b),
            (if b (π 0) < b (π 1) ∧ b (π 1) < b (π 2) then ∏ i : Fin 3, wt i (a i) else 0) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hab_pt : ∀ i, pos i (a i) = b i := congr_fun (Finset.mem_filter.mp ha).2
        by_cases h1 : b (π 0) < b (π 1) ∧ b (π 1) < b (π 2)
        · have h2 : (fun i => pts i (a i)) ∈ orderEvent π := (hord a).mp (by simpa [hab_pt] using h1)
          simp [h1, h2]
        · have h2 : (fun i => pts i (a i)) ∉ orderEvent π := fun h2' =>
            h1 (by simpa [hab_pt] using (hord a).mpr h2')
          simp [h1, h2]
      rw [hif_eq]
      split_ifs
      · exact hprod_eq
      · simp
    simp_rw [hfib_sum]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

end Compression

end OMA.P_mo_268729

open MeasureTheory OMA.S_mo_268729 OMA.P_mo_268729
open scoped BigOperators ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_268729.main := by
  classical
  intro p hp0 hpsum
  constructor
  · rintro ⟨μ, hμ, hp_eq⟩
    obtain ⟨pts0, wt0, h00, h01, hrep0⟩ := replace_marginal μ hμ 0
    let μ1 := Function.update μ 0 (atomicMeasure pts0 wt0)
    have hμ1 : ∀ i, IsProbabilityMeasure (μ1 i) := fun i => by
      by_cases hi : i = 0
      · subst hi; simp [μ1, isProbabilityMeasure_atomic pts0 wt0 h00 h01]
      · simp [μ1, Function.update_of_ne hi, hμ i]
    obtain ⟨pts1, wt1, h10, h11, hrep1⟩ := replace_marginal μ1 hμ1 1
    let μ2 := Function.update μ1 1 (atomicMeasure pts1 wt1)
    have hμ2 : ∀ i, IsProbabilityMeasure (μ2 i) := fun i => by
      by_cases hi : i = 1
      · subst hi; simp [μ2, isProbabilityMeasure_atomic pts1 wt1 h10 h11]
      · simp [μ2, Function.update_of_ne hi, hμ1 i]
    obtain ⟨pts2, wt2, h20, h21, hrep2⟩ := replace_marginal μ2 hμ2 2
    let μ3 := Function.update μ2 2 (atomicMeasure pts2 wt2)
    let pts : Fin 3 → Fin 7 → ℝ := fun
      | 0 => pts0
      | 1 => pts1
      | 2 => pts2
    let wt : Fin 3 → Fin 7 → ℝ := fun
      | 0 => wt0
      | 1 => wt1
      | 2 => wt2
    have hwt0 : ∀ i j, 0 ≤ wt i j := fun
      | 0, j => h00 j
      | 1, j => h10 j
      | 2, j => h20 j
    have hwt1 : ∀ i, ∑ j, wt i j = 1 := fun
      | 0 => h01
      | 1 => h11
      | 2 => h21
    have hμ3_eq : μ3 = fun i => atomicMeasure (pts i) (wt i) := by
      funext i
      fin_cases i <;> simp [μ3, μ2, μ1, pts, wt, Function.update_of_ne]
    have hp_discrete : ∀ π : Ranking,
        ∑ a : Fin 3 → Fin 7,
          (if (fun i => pts i (a i)) ∈ orderEvent π then ∏ i : Fin 3, wt i (a i) else 0) = p π := by
      intro π
      have heq := (hrep2 π).trans ((hrep1 π).trans ((hrep0 π).trans (hp_eq π)))
      change Measure.pi μ3 (orderEvent π) = ENNReal.ofReal (p π) at heq
      rw [hμ3_eq, pi_atomicMeasure_apply pts wt hwt0 hwt1 (measurableSet_orderEvent π)] at heq
      have hnonneg : 0 ≤ ∑ a : Fin 3 → Fin 7,
          if (fun i => pts i (a i)) ∈ orderEvent π then ∏ i : Fin 3, wt i (a i) else 0 := by
        refine Finset.sum_nonneg fun a _ => ?_
        split_ifs
        · exact Finset.prod_nonneg fun i _ => hwt0 i (a i)
        · exact le_rfl
      exact (ENNReal.ofReal_eq_ofReal_iff hnonneg (hp0 π)).mp heq
    let U : Finset ℝ := Finset.univ.image fun ij : Fin 3 × Fin 7 => pts ij.1 ij.2
    have hU_le : U.card ≤ 21 := by
      calc
        U.card ≤ (Finset.univ : Finset (Fin 3 × Fin 7)).card := Finset.card_image_le
        _ = 21 := by decide
    exact compress_aux p pts wt hwt0 hwt1 hp_discrete U hU_le (U.orderIsoOfFin rfl)
      fun i j => Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  · rintro ⟨w, hw0, hw1, hw_eq⟩
    refine ⟨fun i => atomicMeasure (fun j : Fin 21 => (j : ℝ)) (w i),
      fun i => isProbabilityMeasure_atomic _ _ (hw0 i) (hw1 i), fun π => ?_⟩
    rw [pi_atomicMeasure_apply _ _ hw0 hw1 (measurableSet_orderEvent π)]
    congr 1
    rw [← hw_eq π]
    dsimp [orderingPolynomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : (fun i : Fin 3 => ((a i : ℕ) : ℝ)) ∈ orderEvent π ↔
        a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) := by
      simp only [orderEvent, Set.mem_ofPred_eq, Nat.cast_lt, Fin.lt_def]
    by_cases h1 : a (π 0) < a (π 1) ∧ a (π 1) < a (π 2)
    · simp [h1, hiff.mpr h1]
    · simp [h1, mt hiff.mp h1]
