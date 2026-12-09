import OMAStatements.S_mo_262185

/-!
# Proof of OMA.S_mo_262185.main

Let `B⁰ = Subgroup.connectedComponentOfOne B`. Using a coordinate chart of `B` at `1`, we find a
compact symmetric neighborhood `K ⊆ B⁰` of `1`. An open symmetric neighborhood `U ⊆ K` generates
a clopen subgroup `Subgroup.closure U ⊆ B⁰`, which therefore equals `B⁰`. Every element of
`Subgroup.closure U` lies in some compact power `K ^ n`, so `B⁰ = ⋃ n : ℕ, K ^ n` is
`σ`-compact. Since `ψ` is continuous, surjective, and `B ⧸ B⁰` is countable, `C` is covered by
the countably many compact (hence closed in `T2Space C`) translates
`ψ (Quotient.out q) • (ψ '' (K ^ n))`. Because `C` is a connected locally compact Hausdorff space
(hence a Baire space), some translate has nonempty interior, so `ψ '' B⁰` is a subgroup with
nonempty interior, hence clopen in `C`, hence all of `C`.
-/

namespace OMA.P_mo_262185

open scoped Manifold ContDiff Pointwise

private lemma exists_compact_symm_nhd_in_cc {d : ℕ} {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] :
    ∃ K : Set B, IsCompact K ∧ (1 : B) ∈ K ∧ K⁻¹ = K ∧ K ⊆ connectedComponent (1 : B) ∧
      (1 : B) ∈ interior K := by
  let φ := chartAt (EuclideanSpace ℝ (Fin d)) (1 : B)
  have h1_src : (1 : B) ∈ φ.source := mem_chart_source _ 1
  have h1_tgt : φ (1 : B) ∈ φ.target := φ.map_source h1_src
  have hnhd : φ.target ∈ nhds (φ (1 : B)) := φ.open_target.mem_nhds h1_tgt
  obtain ⟨r, hr0, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhd
  let K₀ : Set B := φ.symm '' Metric.closedBall (φ (1 : B)) r
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (φ (1 : B)) r).image_of_continuousOn
      (φ.continuousOn_symm.mono hr_sub)
  have h1_K₀ : (1 : B) ∈ K₀ := by
    refine ⟨φ (1 : B), Metric.mem_closedBall_self hr0.le, ?_⟩
    exact φ.left_inv h1_src
  have hK₀_conn : IsPreconnected K₀ :=
    (convex_closedBall (φ (1 : B)) r).isPreconnected.image φ.symm
      (φ.continuousOn_symm.mono hr_sub)
  have hK₀_cc : K₀ ⊆ connectedComponent (1 : B) :=
    hK₀_conn.subset_connectedComponent h1_K₀
  let U₀ : Set B := φ.source ∩ φ ⁻¹' Metric.ball (φ (1 : B)) r
  have hU₀_open : IsOpen U₀ :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have h1_U₀ : (1 : B) ∈ U₀ := ⟨h1_src, Metric.mem_ball_self hr0⟩
  have hU₀_sub : U₀ ⊆ K₀ := by
    intro x hx
    refine ⟨φ x, Metric.ball_subset_closedBall hx.2, ?_⟩
    exact φ.left_inv hx.1
  let K : Set B := K₀ ∪ K₀⁻¹
  refine ⟨K, hK₀_comp.union hK₀_comp.inv, Or.inl h1_K₀, ?_, ?_, ?_⟩
  · ext x
    simp [K, Set.mem_inv, or_comm]
  · intro x hx
    rcases hx with hx | hx
    · exact hK₀_cc hx
    · have hxinv : x⁻¹ ∈ Subgroup.connectedComponentOfOne B := hK₀_cc hx
      have hinv : x ∈ Subgroup.connectedComponentOfOne B := by
        simpa using (Subgroup.connectedComponentOfOne B).inv_mem hxinv
      exact hinv
  · exact interior_mono (hU₀_sub.trans Set.subset_union_left)
      (mem_interior.mpr ⟨U₀, Set.Subset.rfl, hU₀_open, h1_U₀⟩)

private lemma set_pow_compact {B : Type*} [Monoid B] [TopologicalSpace B] [ContinuousMul B]
    {K : Set B} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    exact (set_pow_compact hK n).mul hK

private lemma set_pow_inv_mem {B : Type*} [Group B] {K : Set B} (hinv : K⁻¹ = K) :
    ∀ (n : ℕ) {x : B}, x ∈ K ^ n → x⁻¹ ∈ K ^ n
  | 0, x, hx => by
    simp only [pow_zero, Set.mem_one] at hx ⊢
    simp [hx]
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [mul_inv_rev, pow_succ']
    have hb' : b⁻¹ ∈ K := by
      rw [← hinv]
      exact Set.inv_mem_inv.mpr hb
    exact Set.mul_mem_mul hb' (set_pow_inv_mem hinv n ha)

private lemma subgroup_isOpen_of_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) {U : Set G} (hU : IsOpen U) (hUne : U.Nonempty)
    (hsub : U ⊆ (H : Set G)) : IsOpen (H : Set G) := by
  rcases hUne with ⟨u₀, hu₀⟩
  rw [isOpen_iff_forall_mem_open]
  intro h hh
  refine ⟨(fun x => h * u₀⁻¹ * x) '' U, ?_, ?_, ⟨u₀, hu₀, by simp⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact H.mul_mem (H.mul_mem hh (H.inv_mem (hsub hu₀))) (hsub hu)
  · exact (Homeomorph.mulLeft (h * u₀⁻¹)).isOpen_image.mpr hU

private lemma set_pow_subset_cc {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {K : Set B} (hK : K ⊆ connectedComponent (1 : B)) :
    ∀ n : ℕ, K ^ n ⊆ connectedComponent (1 : B)
  | 0 => by
    intro x hx
    simp only [pow_zero, Set.mem_one] at hx
    subst hx
    exact mem_connectedComponent
  | n + 1 => by
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (Subgroup.connectedComponentOfOne B).mul_mem (set_pow_subset_cc hK n ha) (hK hb)

private lemma cc_eq_iUnion_pow {d : ℕ} {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] :
    ∃ K : ℕ → Set B, (∀ n, IsCompact (K n)) ∧ connectedComponent (1 : B) = ⋃ n : ℕ, K n := by
  obtain ⟨K, hK_comp, h1K, hK_inv, hK_cc, h1_int⟩ := exists_compact_symm_nhd_in_cc (d := d) (B := B)
  let U : Set B := interior K ∩ (interior K)⁻¹
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior.inv
  have h1U : (1 : B) ∈ U := ⟨h1_int, by simp [h1_int]⟩
  have hU_sub : U ⊆ K := Set.inter_subset_left.trans interior_subset
  let H : Subgroup B := Subgroup.closure U
  have hH_open : IsOpen (H : Set B) :=
    subgroup_isOpen_of_subset H hU_open ⟨1, h1U⟩ Subgroup.subset_closure
  have hH_closed : IsClosed (H : Set B) := Subgroup.isClosed_of_isOpen H hH_open
  have hH_sub_pow : (H : Set B) ⊆ ⋃ n : ℕ, K ^ n := by
    intro x hx
    change x ∈ H at hx
    induction hx using Subgroup.closure_induction with
    | mem u hu => exact Set.mem_iUnion.mpr ⟨1, by simpa using hU_sub hu⟩
    | one => exact Set.mem_iUnion.mpr ⟨0, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases Set.mem_iUnion.mp ihx with ⟨a, ha⟩
      rcases Set.mem_iUnion.mp ihy with ⟨b, hb⟩
      refine Set.mem_iUnion.mpr ⟨a + b, ?_⟩
      rw [pow_add]
      exact Set.mul_mem_mul ha hb
    | inv x _ ihx =>
      rcases Set.mem_iUnion.mp ihx with ⟨a, ha⟩
      exact Set.mem_iUnion.mpr ⟨a, set_pow_inv_mem hK_inv a ha⟩
  have hcc_sub_H : connectedComponent (1 : B) ⊆ (H : Set B) := by
    have hpre : IsPreconnected (connectedComponent (1 : B)) := isPreconnected_connectedComponent
    intro x hx
    by_contra hxH
    rcases hpre (H : Set B) (H : Set B)ᶜ hH_open hH_closed.isOpen_compl
      (fun z _ => Classical.em (z ∈ (H : Set B)))
      ⟨1, mem_connectedComponent, H.one_mem⟩ ⟨x, hx, hxH⟩ with ⟨y, _, hyH, hyHc⟩
    exact hyHc hyH
  refine ⟨fun n => K ^ n, fun n => set_pow_compact hK_comp n, ?_⟩
  refine Set.Subset.antisymm (hcc_sub_H.trans hH_sub_pow) ?_
  exact Set.iUnion_subset fun n => set_pow_subset_cc hK_cc n

end OMA.P_mo_262185

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  obtain ⟨K, hK_comp, hcc_eq⟩ := OMA.P_mo_262185.cc_eq_iUnion_pow (d := d) (B := B)
  have hcont : Continuous ψ := hψ.continuous
  let B0 : Subgroup B := Subgroup.connectedComponentOfOne B
  let F : (B ⧸ B0) × ℕ → Set C :=
    fun qn => (fun c => ψ (Quotient.out qn.1) * c) '' (ψ '' K qn.2)
  have hF_closed : ∀ qn, IsClosed (F qn) := by
    intro qn
    have hcomp : IsCompact (F qn) :=
      ((hK_comp qn.2).image hcont).image (continuous_const.mul continuous_id)
    exact hcomp.isClosed
  have hcover : (⋃ qn : (B ⧸ B0) × ℕ, F qn) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun c => ?_
    obtain ⟨b, rfl⟩ := hsurj c
    let q : B ⧸ B0 := QuotientGroup.mk b
    have hq_mem : (Quotient.out q)⁻¹ * b ∈ (B0 : Set B) := by
      have hmk : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
      have hdiv : QuotientGroup.mk (Quotient.out q) = QuotientGroup.mk b := hmk
      rw [QuotientGroup.eq] at hdiv
      exact hdiv
    have hcc_mem : (Quotient.out q)⁻¹ * b ∈ ⋃ n : ℕ, K n := by
      rw [← hcc_eq]
      exact hq_mem
    rcases Set.mem_iUnion.mp hcc_mem with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨(q, n), ψ ((Quotient.out q)⁻¹ * b), ⟨_, hn, rfl⟩, ?_⟩
    dsimp only
    rw [← map_mul, mul_inv_cancel_left]
  have : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  have hnonempty_int : ∃ qn, (interior (F qn)).Nonempty := by
    by_contra hall
    push Not at hall
    have hnowhere : ∀ qn, Dense (F qn)ᶜ := by
      intro qn
      refine dense_iff_inter_open.mpr fun U hU hUne => ?_
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hsub : U ⊆ F qn := by
        intro u hu
        by_contra hu_not
        have hu_int : u ∈ U ∩ (F qn)ᶜ := ⟨hu, hu_not⟩
        rw [hdisj] at hu_int
        exact hu_int
      rcases hUne with ⟨u₀, hu₀⟩
      have hu_mem : u₀ ∈ interior (F qn) := interior_maximal hsub hU hu₀
      rw [hall qn] at hu_mem
      exact hu_mem
    have hdense := dense_iInter_of_isOpen (fun qn => (hF_closed qn).isOpen_compl) hnowhere
    have hinter_empty : (⋂ qn, (F qn)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hcover, Set.compl_univ]
    have hcl := hdense.closure_eq
    rw [hinter_empty, closure_empty] at hcl
    have h1 : (1 : C) ∈ (∅ : Set C) := hcl ▸ Set.mem_univ (1 : C)
    exact h1
  rcases hnonempty_int with ⟨⟨q₀, n₀⟩, y, hy⟩
  let H : Subgroup C := Subgroup.map ψ B0
  have hH_sub : (H : Set C) = ψ '' connectedComponent (1 : B) := rfl
  have hH_int : (interior (H : Set C)).Nonempty := by
    let ht_homeo : Homeomorph C C := Homeomorph.mulLeft (ψ (Quotient.out q₀))⁻¹
    have ht_img : ht_homeo '' F (q₀, n₀) = ψ '' K n₀ := by
      ext z
      constructor
      · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩
        simpa [ht_homeo] using hc
      · intro hz
        refine ⟨ψ (Quotient.out q₀) * z, ⟨z, hz, rfl⟩, ?_⟩
        simp [ht_homeo]
    have hKn_sub : ψ '' K n₀ ⊆ (H : Set C) := by
      rw [hH_sub]
      refine Set.image_mono ?_
      rw [hcc_eq]
      exact Set.subset_iUnion K n₀
    have hy' : ht_homeo y ∈ interior (ψ '' K n₀) := by
      rw [← ht_img, ← ht_homeo.image_interior]
      exact ⟨y, hy, rfl⟩
    exact ⟨ht_homeo y, interior_mono hKn_sub hy'⟩
  have hH_open : IsOpen (H : Set C) :=
    OMA.P_mo_262185.subgroup_isOpen_of_subset H isOpen_interior hH_int interior_subset
  have hH_closed : IsClosed (H : Set C) := Subgroup.isClosed_of_isOpen H hH_open
  have hH_univ : (H : Set C) = Set.univ :=
    IsClopen.eq_univ ⟨hH_closed, hH_open⟩ ⟨1, H.one_mem⟩
  rwa [← hH_sub]
