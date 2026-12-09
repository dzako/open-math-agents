import OMAStatements.S_mo_221017
import Mathlib

/-!
# Proof for MathOverflow 221017: Finite-support minimizers of moment problems

Proves `OMA.S_mo_221017.main` via moment polytopes in `V := (Fin k → ℝ) × ℝ`:
1. `K := convexHull ℝ (Set.range Φ)` is compact by Carathéodory (`convexHull_eq_union`)
   and compactness of `X^(k+2) × Δ^(k+1)`.
2. Every probability measure `μ` has moment vector `m μ ∈ K` via
   `geometric_hahn_banach_point_closed`.
3. Minimizing `v.2` over `F := K ∩ {v | ∀ i, v.1 i ≤ 0}` yields `v* ∉ interior K`.
4. Either `affineSpan ℝ S < ⊤` or `geometric_hahn_banach_open_point` exposes a proper
   face `S₀ = S ∩ {z | L z = L v*}` containing `v*` in its convex hull; in both
   cases Carathéodory represents `v*` with at most `k + 1` points of `S`.
-/

open MeasureTheory

namespace OMA.P_mo_221017

private lemma sum_fin_attach {V M : Type*} [AddCommMonoid M]
    {t : Finset V} {m : ℕ} (htm : t.card ≤ m) (e : t ≃ Fin t.card) (φ : t → M) :
    (∑ j : Fin m, if h : j.val < t.card then φ (e.symm ⟨j.val, h⟩) else 0) =
      ∑ p ∈ t.attach, φ p := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < t.card)
  rw [← Finset.sum_sdiff (Finset.subset_univ s)]
  have hzero :
      (∑ j ∈ Finset.univ \ s, if h : j.val < t.card then φ (e.symm ⟨j.val, h⟩) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : ¬ j.val < t.card := fun hlt =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp [hnot]
  rw [hzero, zero_add]
  refine Finset.sum_bij (fun j hj => e.symm ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun j hj => Finset.mem_attach _ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := congrArg Fin.val (e.symm.injective heq)
    ext
    exact h1
  · intro p _
    refine ⟨Fin.castLE htm (e p),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e p).isLt⟩, ?_⟩
    simp
  · intro j hj
    simp [(Finset.mem_filter.mp hj).2]

private lemma pad_convex_combo {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {Φ : X → V} (x_def : X) {m : ℕ} {t : Finset V} {y : V}
    (htS : (t : Set V) ⊆ Set.range Φ) (htm : t.card ≤ m)
    (hy : y ∈ convexHull ℝ (t : Set V)) :
    ∃ (xs : Fin m → X) (w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∑ j, w j • Φ (xs j) = y) := by
  classical
  rw [Finset.mem_convexHull] at hy
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_eq⟩ := hy
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum] at hw₀_eq
  let e : t ≃ Fin t.card := t.equivFin
  have hmem : ∀ p : t, ∃ x : X, Φ x = (p : V) := fun p => htS p.2
  let xs : Fin m → X := fun j =>
    if h : j.val < t.card then Classical.choose (hmem (e.symm ⟨j.val, h⟩)) else x_def
  let w : Fin m → ℝ := fun j =>
    if h : j.val < t.card then w₀ (e.symm ⟨j.val, h⟩) else 0
  refine ⟨xs, w, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j.val < t.card
    · simp only [w, dif_pos h]
      exact hw₀_nonneg _ (e.symm ⟨j.val, h⟩).2
    · simp [w, h]
  · calc
      ∑ j : Fin m, w j
        = ∑ j : Fin m, if h : j.val < t.card then w₀ (e.symm ⟨j.val, h⟩) else 0 := rfl
      _ = ∑ p ∈ t.attach, w₀ p := sum_fin_attach htm e (fun p : t => w₀ p)
      _ = ∑ p ∈ t, w₀ p := Finset.sum_attach t w₀
      _ = 1 := hw₀_sum
  · have hterm : ∀ j : Fin m,
        w j • Φ (xs j) =
          if h : j.val < t.card then w₀ (e.symm ⟨j.val, h⟩) • (e.symm ⟨j.val, h⟩ : V) else 0 := by
      intro j
      by_cases h : j.val < t.card
      · simp only [w, xs, dif_pos h]
        rw [Classical.choose_spec (hmem (e.symm ⟨j.val, h⟩))]
      · simp [w, h]
    simp_rw [hterm]
    calc
      (∑ j : Fin m,
          if h : j.val < t.card then w₀ (e.symm ⟨j.val, h⟩) • (e.symm ⟨j.val, h⟩ : V) else 0)
        = ∑ p ∈ t.attach, w₀ p • (p : V) :=
          sum_fin_attach htm e (fun p : t => w₀ p • (p : V))
      _ = ∑ p ∈ t, w₀ p • p := Finset.sum_attach t (fun p => w₀ p • p)
      _ = y := hw₀_eq

private lemma isCompact_convexHull_range {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : ℕ} {Φ : X → (Fin k → ℝ) × ℝ} (hΦ : Continuous Φ) (x_def : X) :
    IsCompact (convexHull ℝ (Set.range Φ)) := by
  let V := (Fin k → ℝ) × ℝ
  let m := k + 2
  let W : Set (Fin m → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}
  have hWclosed : IsClosed W := by
    have h1eq : {w : Fin m → ℝ | ∀ j, 0 ≤ w j} =
        ⋂ j : Fin m, (fun w : Fin m → ℝ => w j) ⁻¹' Set.Ici (0 : ℝ) := by
      ext; simp
    have h1 : IsClosed {w : Fin m → ℝ | ∀ j, 0 ≤ w j} := by
      rw [h1eq]
      exact isClosed_iInter fun j => isClosed_Ici.preimage (continuous_apply j)
    have h2 : IsClosed {w : Fin m → ℝ | ∑ j : Fin m, w j = 1} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  have hWsub : W ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro w hw j _
    refine ⟨hw.1 j, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
  have hWcomp : IsCompact W :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hWclosed hWsub
  let eval : (Fin m → X) × (Fin m → ℝ) → V := fun p => ∑ j, p.2 j • Φ (p.1 j)
  have heval : Continuous eval :=
    continuous_finsetSum _ fun j _ =>
      (continuous_apply j |>.comp continuous_snd).smul
        (hΦ.comp ((continuous_apply j).comp continuous_fst))
  have himg : eval '' (Set.univ ×ˢ W) = convexHull ℝ (Set.range Φ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨xs, w⟩, ⟨_, hw⟩, rfl⟩
      exact (convex_convexHull ℝ (Set.range Φ)).sum_mem
        (fun j _ => hw.1 j) hw.2 (fun j _ => subset_convexHull ℝ _ ⟨xs j, rfl⟩)
    · intro y hy
      rw [convexHull_eq_union] at hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨t, htS, ht_ind, hyt⟩ := hy
      have hcard : t.card ≤ m := by
        have h1 : t.card ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) + 1 := by
          simpa [Fintype.card_coe] using ht_ind.card_le_finrank_succ
        have h2 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) ≤
            Module.finrank ℝ V := Submodule.finrank_le _
        have hV : Module.finrank ℝ V = k + 1 := by
          simp [V, Module.finrank_prod]
        omega
      obtain ⟨xs, w, hw0, hw1, hweq⟩ := pad_convex_combo x_def htS hcard hyt
      exact ⟨⟨xs, w⟩, ⟨trivial, hw0, hw1⟩, hweq⟩
  rw [← himg]
  exact (isCompact_univ.prod hWcomp).image heval

end OMA.P_mo_221017

/-- Proves existence of a `(k+1)`-point optimal atomic feasible law in `OMA.S_mo_221017.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg ⟨μ₀, hμ₀_prob, hμ₀_feas⟩
  classical
  have hneX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := hμ₀_prob.measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  let x_def : X := Classical.arbitrary X
  let V := (Fin k → ℝ) × ℝ
  let Φ : X → V := fun x => (fun i => g i x, f x)
  have hΦ : Continuous Φ := Continuous.prodMk (continuous_pi hg) hf
  let S : Set V := Set.range Φ
  let K : Set V := convexHull ℝ S
  have hKconv : Convex ℝ K := convex_convexHull ℝ S
  have hKcomp : IsCompact K := OMA.P_mo_221017.isCompact_convexHull_range hΦ x_def
  let m : Measure X → V := fun μ => (fun i => ∫ x, g i x ∂μ, ∫ x, f x ∂μ)
  have hm_mem : ∀ (μ : Measure X) [IsProbabilityMeasure μ], m μ ∈ K := by
    intro μ _
    by_contra hnot
    obtain ⟨L, u, hL_lt, hL_gt⟩ :=
      geometric_hahn_banach_point_closed hKconv hKcomp.isClosed hnot
    let e_i : Fin k → V := fun i => (Pi.single i 1, 0)
    let e_last : V := (0, 1)
    have hdecomp : ∀ (v : V), v = (∑ i : Fin k, v.1 i • e_i i) + v.2 • e_last := by
      intro ⟨v₁, v₂⟩
      ext j
      · rw [Prod.fst_add, Prod.fst_sum]
        change v₁ j = (∑ c : Fin k, v₁ c • (Pi.single c 1 : Fin k → ℝ)) j + v₂ * 0
        simp [Finset.sum_apply, Pi.single_apply]
      · rw [Prod.snd_add, Prod.snd_sum]
        change v₂ = (∑ x : Fin k, v₁ x * 0) + v₂ * 1
        simp
    have hL_eval : ∀ (v : V), L v = (∑ i : Fin k, v.1 i * L (e_i i)) + v.2 * L e_last := by
      intro v
      conv_lhs => rw [hdecomp v]
      simp [map_add, map_sum, map_smul, smul_eq_mul]
    have hint_g : ∀ i : Fin k, Integrable (g i) μ := fun i =>
      integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ (hg i).continuousOn)
    have hint_f : Integrable f μ :=
      integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ hf.continuousOn)
    have hint_L : Integrable (fun x => L (Φ x)) μ :=
      integrableOn_univ.mp
        (ContinuousOn.integrableOn_compact isCompact_univ (L.continuous.comp hΦ).continuousOn)
    have hL_int : L (m μ) = ∫ x, L (Φ x) ∂μ := by
      rw [hL_eval (m μ)]
      dsimp only [m]
      have hterm : ∀ i : Fin k, (∫ x, g i x ∂μ) * L (e_i i) = ∫ x, g i x * L (e_i i) ∂μ :=
        fun i => (integral_mul_const _ _).symm
      simp_rw [hterm]
      rw [← integral_finsetSum Finset.univ (fun i _ => (hint_g i).mul_const _)]
      rw [← integral_mul_const _ f, ← integral_add]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hL_eval (Φ x)]
      · exact integrable_finsetSum _ fun i _ => (hint_g i).mul_const _
      · exact hint_f.mul_const _
    have hu_le : u ≤ ∫ x, L (Φ x) ∂μ := by
      have hint_u : Integrable (fun _ : X => u) μ := integrable_const u
      have hle_pt : (fun _ : X => u) ≤ fun x => L (Φ x) := fun x =>
        le_of_lt (hL_gt (Φ x) (subset_convexHull ℝ S ⟨x, rfl⟩))
      have hmono := integral_mono hint_u hint_L hle_pt
      simpa [integral_const, measure_univ, smul_eq_mul] using hmono
    linarith
  let F : Set V := K ∩ {v : V | ∀ i : Fin k, v.1 i ≤ 0}
  have hFclosed : IsClosed F := by
    have h1eq : {v : V | ∀ i : Fin k, v.1 i ≤ 0} =
        ⋂ i : Fin k, (fun v : V => v.1 i) ⁻¹' Set.Iic (0 : ℝ) := by
      ext; simp
    dsimp only [F]
    rw [h1eq]
    exact hKcomp.isClosed.inter
      (isClosed_iInter fun i => isClosed_Iic.preimage ((continuous_apply i).comp continuous_fst))
  have hFcomp : IsCompact F := hKcomp.of_isClosed_subset hFclosed Set.inter_subset_left
  have hFne : F.Nonempty := ⟨m μ₀, hm_mem μ₀, hμ₀_feas⟩
  obtain ⟨v_star, hv_star_F, hv_star_min⟩ :=
    hFcomp.exists_isMinOn hFne continuous_snd.continuousOn
  have hv_star_K : v_star ∈ K := hv_star_F.1
  have hv_star_not_int : v_star ∉ interior K := by
    intro hint
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v_star hint
    let v' : V := (v_star.1, v_star.2 - ε / 2)
    have hv'dist : dist v' v_star < ε := by
      have hsub : dist v' v_star = ε / 2 := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        dsimp [v']
        rw [show v_star.2 - ε / 2 - v_star.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hv'F : v' ∈ F := ⟨interior_subset (hball hv'dist), hv_star_F.2⟩
    have hv'min := hv_star_min hv'F
    dsimp [v'] at hv'min
    linarith
  have hV_finrank : Module.finrank ℝ V = k + 1 := by
    simp [V, Module.finrank_prod]
  have hcard_le : ∃ t : Finset V, (t : Set V) ⊆ S ∧ t.card ≤ k + 1 ∧ v_star ∈ convexHull ℝ (t : Set V) := by
    by_cases hspan : affineSpan ℝ S = ⊤
    · have hint_ne : (interior K).Nonempty :=
        interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
      obtain ⟨y₀, hy₀⟩ := hint_ne
      obtain ⟨L, hL_lt⟩ :=
        geometric_hahn_banach_open_point hKconv.interior isOpen_interior hv_star_not_int
      have hK_le : ∀ z ∈ K, L z ≤ L v_star := by
        have hcl : closure (interior K) = K := by
          rw [hKconv.closure_interior_eq_closure_of_nonempty_interior ⟨y₀, hy₀⟩,
            hKcomp.isClosed.closure_eq]
        intro z hz
        rw [← hcl] at hz
        have hsub : closure (interior K) ⊆ L ⁻¹' Set.Iic (L v_star) :=
          (isClosed_Iic.preimage L.continuous).closure_subset_iff.mpr
            fun a ha => le_of_lt (hL_lt a ha)
        exact hsub hz
      let S₀ : Set V := S ∩ {z | L z = L v_star}
      have hv_star_S₀ : v_star ∈ convexHull ℝ S₀ := by
        have hv_mem := hv_star_K
        rw [mem_convexHull_iff_exists_fintype] at hv_mem
        obtain ⟨ι, _, w, z, hw0, hw1, hzS, hzeq⟩ := hv_mem
        let t' : Finset ι := Finset.univ.filter fun i => 0 < w i
        have hdiff_zero : ∑ i : ι, w i * (L v_star - L (z i)) = 0 := by
          have hLsum : L v_star = ∑ i : ι, w i * L (z i) := by
            rw [← hzeq, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
          calc
            ∑ i : ι, w i * (L v_star - L (z i))
              = (∑ i : ι, w i) * L v_star - ∑ i : ι, w i * L (z i) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = 1 * L v_star - L v_star := by rw [hw1, ← hLsum]
            _ = 0 := by ring
        have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * (L v_star - L (z i)) := fun i _ =>
          mul_nonneg (hw0 i) (sub_nonneg.mpr (hK_le (z i) (subset_convexHull ℝ S (hzS i))))
        have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
        have hzS₀ : ∀ i ∈ t', z i ∈ S₀ := by
          intro i hi
          have hpos : 0 < w i := (Finset.mem_filter.mp hi).2
          have hmul0 := hall i (Finset.mem_univ i)
          have hsub0 : L v_star - L (z i) = 0 := (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
          exact ⟨hzS i, (sub_eq_zero.mp hsub0).symm⟩
        have hw1' : ∑ i ∈ t', w i = 1 := by
          rw [← hw1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hpos
          · rfl
          · exact (le_antisymm (not_lt.mp hpos) (hw0 i)).symm
        have hzeq' : ∑ i ∈ t', w i • z i = v_star := by
          rw [← hzeq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hpos
          · rfl
          · have : w i = 0 := le_antisymm (not_lt.mp hpos) (hw0 i)
            simp [this]
        rw [← hzeq']
        exact (convex_convexHull ℝ S₀).sum_mem
          (fun i _ => hw0 i) hw1' (fun i hi => subset_convexHull ℝ S₀ (hzS₀ i hi))
      rw [convexHull_eq_union] at hv_star_S₀
      simp only [Set.mem_iUnion] at hv_star_S₀
      obtain ⟨t, htS₀, ht_ind, hyt⟩ := hv_star_S₀
      have hker_lt : LinearMap.ker (L : V →ₗ[ℝ] ℝ) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hy_mem : y₀ - v_star ∈ LinearMap.ker (L : V →ₗ[ℝ] ℝ) := by
          rw [htop]; trivial
        rw [LinearMap.mem_ker, map_sub] at hy_mem
        change L y₀ - L v_star = 0 at hy_mem
        have := hL_lt y₀ hy₀
        linarith
      have hle_ker : vectorSpan ℝ (Set.range (Subtype.val : t → V)) ≤ LinearMap.ker (L : V →ₗ[ℝ] ℝ) := by
        have hrange : Set.range (Subtype.val : t → V) = (t : Set V) := by ext; simp
        rw [hrange, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change L (a - b) = 0
        rw [map_sub, (htS₀ ha).2, (htS₀ hb).2, sub_self]
      have hfin_lt : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) < k + 1 := by
        rw [← hV_finrank]
        exact (Submodule.finrank_mono hle_ker).trans_lt
          ((Submodule.finrank_lt_finrank_of_lt hker_lt).trans_eq (finrank_top ℝ V))
      have hcard : t.card ≤ k + 1 := by
        have h1 : t.card ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) + 1 := by
          simpa [Fintype.card_coe] using ht_ind.card_le_finrank_succ
        omega
      exact ⟨t, htS₀.trans Set.inter_subset_left, hcard, hyt⟩
    · have hv_mem : v_star ∈ convexHull ℝ S := hv_star_K
      rw [convexHull_eq_union] at hv_mem
      simp only [Set.mem_iUnion] at hv_mem
      obtain ⟨t, htS, ht_ind, hyt⟩ := hv_mem
      have hdir_lt : (affineSpan ℝ S).direction < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hspan
        rw [eq_top_iff]
        intro v _
        have hmem : v -ᵥ Φ x_def ∈ (affineSpan ℝ S).direction := by rw [htop]; trivial
        simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ S ⟨x_def, rfl⟩)
      have hle_dir : vectorSpan ℝ (Set.range (Subtype.val : t → V)) ≤ (affineSpan ℝ S).direction := by
        have hrange : Set.range (Subtype.val : t → V) = (t : Set V) := by ext; simp
        rw [hrange, direction_affineSpan]
        exact vectorSpan_mono ℝ htS
      have hfin_lt : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) < k + 1 := by
        rw [← hV_finrank]
        exact (Submodule.finrank_mono hle_dir).trans_lt
          ((Submodule.finrank_lt_finrank_of_lt hdir_lt).trans_eq (finrank_top ℝ V))
      have hcard : t.card ≤ k + 1 := by
        have h1 : t.card ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range (Subtype.val : t → V))) + 1 := by
          simpa [Fintype.card_coe] using ht_ind.card_le_finrank_succ
        omega
      exact ⟨t, htS, hcard, hyt⟩
  obtain ⟨t, htS, hcard, hyt⟩ := hcard_le
  obtain ⟨x, w, hw0, hw1, hweq⟩ := OMA.P_mo_221017.pad_convex_combo x_def htS hcard hyt
  refine ⟨x, w, hw0, hw1, ?_, ?_⟩
  · intro i
    have hcoord := congrArg (fun v : V => v.1 i) hweq
    change (∑ j, w j • Φ (x j)).1 i = v_star.1 i at hcoord
    rw [Prod.fst_sum, Finset.sum_apply] at hcoord
    change (∑ j, w j * g i (x j)) = v_star.1 i at hcoord
    rw [hcoord]
    exact hv_star_F.2 i
  · rintro μ ⟨hμ_prob, hμ_feas⟩
    have hmF : m μ ∈ F := ⟨hm_mem μ, hμ_feas⟩
    have hle := hv_star_min hmF
    have hcoord := congrArg Prod.snd hweq
    rw [Prod.snd_sum] at hcoord
    change (∑ j, w j * f (x j)) = v_star.2 at hcoord
    rw [hcoord]
    exact hle
