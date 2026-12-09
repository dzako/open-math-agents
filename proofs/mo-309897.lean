import OMAStatements.S_mo_309897

namespace Mo309897Proof

noncomputable section

open Filter Topology Set
open OMA.S_mo_309897

/-! ### Stereographic circle embedding `ℝ → S¹ \ {(1, 0)}` -/

private def stereo (x : ℝ) : ℝ × ℝ :=
  ((x ^ 2 - 1) / (x ^ 2 + 1), 2 * x / (x ^ 2 + 1))

private def invStereo (p : ℝ × ℝ) : ℝ :=
  p.2 / (1 - p.1)

private lemma continuous_stereo : Continuous stereo := by
  unfold stereo
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_pow 2).sub continuous_const).div
      ((continuous_pow 2).add continuous_const) (fun x => by positivity)
  · exact (continuous_const.mul continuous_id).div
      ((continuous_pow 2).add continuous_const) (fun x => by positivity)

private lemma stereo_mem_circle (x : ℝ) : (stereo x).1 ^ 2 + (stereo x).2 ^ 2 = 1 := by
  unfold stereo
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma stereo_fst_lt_one (x : ℝ) : (stereo x).1 < 1 := by
  unfold stereo
  have hden : 0 < x ^ 2 + 1 := by positivity
  rw [div_lt_one hden]
  linarith

private lemma stereo_ne_pole (x : ℝ) : stereo x ≠ (1, 0) := by
  intro h
  have := congr_arg Prod.fst h
  linarith [stereo_fst_lt_one x]

private lemma invStereo_stereo (x : ℝ) : invStereo (stereo x) = x := by
  unfold invStereo stereo
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  have hsub : 1 - (x ^ 2 - 1) / (x ^ 2 + 1) = 2 / (x ^ 2 + 1) := by
    field_simp [hden]
    ring
  rw [hsub]
  field_simp [hden]

private lemma stereo_mem_box (x : ℝ) : stereo x ∈ (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1) := by
  have hcirc := stereo_mem_circle x
  have h1 : (stereo x).1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (stereo x).2]
  have h2 : (stereo x).2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (stereo x).1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma tendsto_stereo_atTop_abs :
    Tendsto stereo (comap (fun x : ℝ => |x|) atTop) (𝓝 (1, 0)) := by
  rw [nhds_prod_eq]
  refine Filter.Tendsto.prodMk ?_ ?_
  · have h1 : Tendsto (fun x : ℝ => 1 - 2 / (x ^ 2 + 1)) (comap (fun x : ℝ => |x|) atTop) (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hsq : Tendsto (fun x : ℝ => x ^ 2 + 1) (comap (fun x : ℝ => |x|) atTop) atTop := by
        have habs : Tendsto (fun x : ℝ => |x|) (comap (fun x : ℝ => |x|) atTop) atTop :=
          tendsto_comap
        have hsq' : Tendsto (fun t : ℝ => t ^ 2 + 1) atTop atTop :=
          Filter.Tendsto.atTop_add (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) tendsto_const_nhds
        exact (hsq'.comp habs).congr (fun x => by simp [sq_abs])
      exact tendsto_const_nhds.div_atTop hsq
    rw [sub_zero] at h1
    refine h1.congr (fun x => ?_)
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨2 / ε + 1, fun r hr x hxr => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < x ^ 2 + 1)]
    have hax : 2 / ε + 1 ≤ |x| := hxr.symm ▸ hr
    have hax_pos : 0 < |x| := by
      have : 0 < 2 / ε := by positivity
      linarith
    have hle : 2 * |x| / (x ^ 2 + 1) < 2 / |x| := by
      rw [div_lt_div_iff₀ (by positivity) hax_pos]
      have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith
    have hlt : 2 / |x| < ε := by
      rw [div_lt_iff₀ hax_pos]
      have h1 : 2 / ε < |x| := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    linarith

private lemma tendsto_abs_invStereo_circle {α : Type*} {l : Filter α} {g : α → ℝ × ℝ}
    (hcirc : ∀ᶠ q in l, (g q).1 ^ 2 + (g q).2 ^ 2 = 1)
    (hlt : ∀ᶠ q in l, (g q).1 < 1)
    (htend : Tendsto g l (𝓝 (1, 0))) :
    Tendsto (fun q => |invStereo (g q)|) l atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hR_ge : M ≤ R := by linarith [le_max_left M 0]
  have hfst : Tendsto (fun q => (g q).1) l (𝓝 1) := continuous_fst.continuousAt.tendsto.comp htend
  have hnear : ∀ᶠ q in l, (R ^ 2 - 1) / (R ^ 2 + 1) < (g q).1 := by
    refine hfst.eventually (lt_mem_nhds ?_)
    have hden : 0 < R ^ 2 + 1 := by positivity
    rw [div_lt_one hden]
    linarith
  filter_upwards [hcirc, hlt, hnear] with q hq_circ hq_lt hq_near
  have h1m : 0 < 1 - (g q).1 := sub_pos.mpr hq_lt
  have hsq : invStereo (g q) ^ 2 = (1 + (g q).1) / (1 - (g q).1) := by
    unfold invStereo
    rw [div_pow]
    have h2 : (g q).2 ^ 2 = (1 - (g q).1) * (1 + (g q).1) := by linarith
    rw [h2]
    field_simp [h1m.ne']
  have hR_sq : R ^ 2 ≤ (1 + (g q).1) / (1 - (g q).1) := by
    rw [le_div_iff₀ h1m]
    have hden : 0 < R ^ 2 + 1 := by positivity
    have h1 := (div_lt_iff₀ hden).mp hq_near
    nlinarith
  have habs_sq : R ^ 2 ≤ |invStereo (g q)| ^ 2 := by
    rw [sq_abs, hsq]
    exact hR_sq
  have habs_ge : R ≤ |invStereo (g q)| := by nlinarith [abs_nonneg (invStereo (g q))]
  linarith

/-! ### Continuous extension from a dense open set in an extremally disconnected space -/

private lemma dense_compl_of_interior_empty {X : Type*} [TopologicalSpace X]
    {W : Set X} (hW : interior W = ∅) : Dense Wᶜ := by
  rw [dense_iff_closure_eq, closure_compl, hW, compl_empty]

private lemma interior_union_empty {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAc : IsClosed A) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  set U := interior (A ∪ B)
  have hU_open : IsOpen U := isOpen_interior
  have hU_sub : U ⊆ A ∪ B := interior_subset
  have hU_ne : U.Nonempty := ⟨x, hx⟩
  -- U \ A is open; if empty then U ⊆ A so U ⊆ interior A = ∅, contradiction
  by_cases hUA : (U \ A).Nonempty
  · have hopen : IsOpen (U \ A) := hU_open.sdiff hAc
    have hsub : U \ A ⊆ B := by
      intro y hy
      rcases hU_sub hy.1 with hA | hB
      · exact absurd hA hy.2
      · exact hB
    have hsub_int : U \ A ⊆ interior B := interior_maximal hsub hopen
    rw [hBi] at hsub_int
    obtain ⟨y, hy⟩ := hUA
    exact hsub_int hy
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hUA
    have hsub_int : U ⊆ interior A := interior_maximal hUA hU_open
    rw [hAi] at hsub_int
    exact hsub_int hx

private lemma exists_continuous_extension_of_extremallyDisconnected
    {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {W : Set X} (hWc : IsClosed W) (hWi : interior W = ∅)
    {φ : X → ℝ × ℝ} (hφ_cont : ContinuousOn φ Wᶜ)
    (hφ_box : ∀ x ∈ Wᶜ, φ x ∈ (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)) :
    ∃ Φ : X → ℝ × ℝ, Continuous Φ ∧ ∀ x ∈ Wᶜ, Φ x = φ x := by
  set K : Set (ℝ × ℝ) := (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU_open : IsOpen Wᶜ := hWc.isOpen_compl
  have hU_dense : Dense Wᶜ := dense_compl_of_interior_empty hWi
  have hlim : ∀ p : X, ∃ y : ℝ × ℝ, Tendsto φ (𝓝[Wᶜ] p) (𝓝 y) := by
    intro p
    have hne_p : NeBot (𝓝[Wᶜ] p) := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense p)
    have hmemK : ∀ᶠ x in 𝓝[Wᶜ] p, φ x ∈ K :=
      eventually_nhdsWithin_of_forall hφ_box
    have hleK : map φ (𝓝[Wᶜ] p) ≤ 𝓟 K := Filter.le_principal_iff.mpr hmemK
    obtain ⟨y, _, hy_clust⟩ := hK_compact.exists_clusterPt hleK
    refine ⟨y, ?_⟩
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV_open, hyV, hnot_ev⟩ := hnot
    have hfreq : ∃ᶠ x in 𝓝[Wᶜ] p, φ x ∈ K \ V := by
      have hfreq' : ∃ᶠ x in 𝓝[Wᶜ] p, φ x ∉ V := Filter.not_eventually.mp hnot_ev
      exact hfreq'.and_eventually hmemK |>.mono (fun x hx => ⟨hx.2, hx.1⟩)
    have hKV_compact : IsCompact (K \ V) := hK_compact.diff hV_open
    have hinf_neBot : NeBot (map φ (𝓝[Wᶜ] p) ⊓ 𝓟 (K \ V)) := by
      rw [← Filter.frequently_mem_iff_neBot]
      exact hfreq
    obtain ⟨z, hzKV, hz_clust⟩ := hKV_compact.exists_clusterPt
      (f := map φ (𝓝[Wᶜ] p) ⊓ 𝓟 (K \ V)) inf_le_right
    have hz_clust' : ClusterPt z (map φ (𝓝[Wᶜ] p)) := hz_clust.mono inf_le_left
    have hyz : y ≠ z := fun heq => hzKV.2 (heq ▸ hyV)
    obtain ⟨U1, U2, hU1_open, hU2_open, hyU1, hzU2, hdisj⟩ := t2_separation hyz
    -- Pull back U1, U2 to open sets in X via φ on Wᶜ
    set A1 : Set X := Wᶜ ∩ φ ⁻¹' U1
    set A2 : Set X := Wᶜ ∩ φ ⁻¹' U2
    have hA1_open : IsOpen A1 := hφ_cont.isOpen_inter_preimage hU_open hU1_open
    have hA2_open : IsOpen A2 := hφ_cont.isOpen_inter_preimage hU_open hU2_open
    have hA_disj : Disjoint A1 A2 := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hdisj hx1.2 hx2.2
    -- In an extremally disconnected space, disjoint open sets have disjoint closures
    have hcl_disj : Disjoint (closure A1) (closure A2) := by
      have h1 : Disjoint (closure A1) A2 := hA_disj.closure_left hA2_open
      exact h1.closure_right (ExtremallyDisconnected.open_closure A1 hA1_open)
    have hp1 : p ∈ closure A1 := by
      rw [mem_closure_iff_nhds]
      intro N hN
      have hN' : N ∈ 𝓝[Wᶜ] p := nhdsWithin_le_nhds hN
      have hU1' : U1 ∈ 𝓝 y := hU1_open.mem_nhds hyU1
      have hne := hy_clust.neBot.nonempty_of_mem
        (Filter.inter_mem (Filter.mem_inf_of_left hU1')
          (Filter.mem_inf_of_right (Filter.image_mem_map (Filter.inter_mem hN' self_mem_nhdsWithin))))
      obtain ⟨_, h1, x, ⟨hxN, hxW⟩, rfl⟩ := hne
      exact ⟨x, hxN, hxW, h1⟩
    have hp2 : p ∈ closure A2 := by
      rw [mem_closure_iff_nhds]
      intro N hN
      have hN' : N ∈ 𝓝[Wᶜ] p := nhdsWithin_le_nhds hN
      have hU2' : U2 ∈ 𝓝 z := hU2_open.mem_nhds hzU2
      have hne := hz_clust'.neBot.nonempty_of_mem
        (Filter.inter_mem (Filter.mem_inf_of_left hU2')
          (Filter.mem_inf_of_right (Filter.image_mem_map (Filter.inter_mem hN' self_mem_nhdsWithin))))
      obtain ⟨_, h2, x, ⟨hxN, hxW⟩, rfl⟩ := hne
      exact ⟨x, hxN, hxW, h2⟩
    exact Set.disjoint_left.mp hcl_disj hp1 hp2
  choose Φ hΦ using hlim
  have hΦ_eq : ∀ x ∈ Wᶜ, Φ x = φ x := by
    intro x hx
    have h1 : Tendsto φ (𝓝[Wᶜ] x) (𝓝 (Φ x)) := hΦ x
    have h2 : Tendsto φ (𝓝[Wᶜ] x) (𝓝 (φ x)) := hφ_cont x hx
    have : NeBot (𝓝[Wᶜ] x) := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense x)
    exact tendsto_nhds_unique h1 h2
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, tendsto_nhds]
    intro V hV_open hpV
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (Φ p) hpV
    set U : Set (ℝ × ℝ) := Metric.ball (Φ p) (ε / 2)
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hpU : Φ p ∈ U := Metric.mem_ball_self (half_pos hε_pos)
    have hU_sub : closure U ⊆ V :=
      (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (half_lt_self hε_pos))).trans hball
    have hev : ∀ᶠ x in 𝓝[Wᶜ] p, φ x ∈ U := (hΦ p).eventually (hU_open.mem_nhds hpU)
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
    obtain ⟨N, hN_sub, hN_open, hpN⟩ := hev
    refine Filter.mem_of_superset (hN_open.mem_nhds hpN) (fun q hqN => ?_)
    have hq_cl : Φ q ∈ closure U := by
      have : NeBot (𝓝[Wᶜ] q) := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense q)
      refine mem_closure_of_tendsto (hΦ q) ?_
      rw [eventually_nhdsWithin_iff]
      exact Filter.mem_of_superset (hN_open.mem_nhds hqN) (fun x hxN hxW => hN_sub x hxN hxW)
    exact hU_sub hq_cl
  exact ⟨Φ, hΦ_cont, hΦ_eq⟩

/-! ### Existence and uniqueness of self-adjoint extensions -/

private lemma hasUniqueExtension_of_continuousOn
    {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {W : Set X} (hWc : IsClosed W) (hWi : interior W = ∅)
    {φ : X → ℝ} (hφ_cont : ContinuousOn φ Wᶜ) :
    HasUniqueExtension W φ := by
  have hU_dense : Dense Wᶜ := dense_compl_of_interior_empty hWi
  have hcomp_cont : ContinuousOn (fun x => stereo (φ x)) Wᶜ :=
    continuous_stereo.comp_continuousOn hφ_cont
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := exists_continuous_extension_of_extremallyDisconnected
    hWc hWi hcomp_cont (fun x _ => stereo_mem_box (φ x))
  -- Φ takes values on the unit circle everywhere by density of Wᶜ
  have hΦ_circ : ∀ p : X, (Φ p).1 ^ 2 + (Φ p).2 ^ 2 = 1 := by
    have hclosed : IsClosed {p : X | (Φ p).1 ^ 2 + (Φ p).2 ^ 2 = 1} :=
      isClosed_eq ((continuous_fst.comp hΦ_cont).pow 2 |>.add ((continuous_snd.comp hΦ_cont).pow 2))
        continuous_const
    intro p
    have hsub : Wᶜ ⊆ {p : X | (Φ p).1 ^ 2 + (Φ p).2 ^ 2 = 1} := fun x hx => by
      change (Φ x).1 ^ 2 + (Φ x).2 ^ 2 = 1
      rw [hΦ_eq x hx]
      exact stereo_mem_circle (φ x)
    have hcl := closure_minimal hsub hclosed
    rw [hU_dense.closure_eq] at hcl
    exact hcl (mem_univ p)
  have hΦ_fst_le : ∀ p : X, (Φ p).1 ≤ 1 := by
    intro p
    have := hΦ_circ p
    nlinarith [sq_nonneg (Φ p).2]
  have hΦ_fst_lt : ∀ p : X, Φ p ≠ (1, 0) → (Φ p).1 < 1 := by
    intro p hne
    refine lt_of_le_of_ne (hΦ_fst_le p) (fun heq => hne ?_)
    have hcirc := hΦ_circ p
    rw [heq] at hcirc
    have h2 : (Φ p).2 = 0 := by nlinarith
    exact Prod.ext heq h2
  set Z : Set X := {p : X | Φ p = (1, 0)}
  let h : X → ℝ := fun p => invStereo (Φ p)
  have hZ_closed : IsClosed Z := isClosed_eq hΦ_cont continuous_const
  have hZ_sub : Z ⊆ W := by
    intro x hx
    by_contra hxW
    have heq : Φ x = stereo (φ x) := hΦ_eq x hxW
    exact stereo_ne_pole (φ x) (heq.symm.trans hx)
  have hZ_int : interior Z = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have : x ∈ interior W := interior_mono hZ_sub hx
    rw [hWi] at this
    exact this
  have hh_cont : ContinuousOn h Zᶜ := by
    unfold h invStereo
    refine (continuous_snd.comp hΦ_cont).continuousOn.div
      (continuousOn_const.sub (continuous_fst.comp hΦ_cont).continuousOn) (fun p hp => ?_)
    have hlt : (Φ p).1 < 1 := hΦ_fst_lt p hp
    linarith
  have hh_tendsto : ∀ p ∈ Z, Tendsto (fun q => |h q|) (𝓝[Zᶜ] p) atTop := by
    intro p hp
    refine tendsto_abs_invStereo_circle
      (Filter.Eventually.of_forall hΦ_circ)
      (eventually_nhdsWithin_of_forall (fun q hq => hΦ_fst_lt q hq))
      ?_
    have hp_eq : Φ p = (1, 0) := hp
    rw [← hp_eq]
    exact hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh_ext : ExtendsOn W φ Z h :=
    ⟨⟨hZ_closed, hZ_int, hh_cont, hh_tendsto⟩, hZ_sub, fun x hx => by
      change invStereo (Φ x) = φ x
      rw [hΦ_eq x hx, invStereo_stereo]⟩
  refine ⟨Z, h, hh_ext, ?_⟩
  -- Uniqueness: any other extension (Z', h') gives a continuous map Φ' agreeing with Φ on Wᶜ
  rintro Z' h' ⟨⟨hZ'_cl, _, hh'_cont, hh'_tendsto⟩, hZ'_sub, hh'_eq⟩
  let Φ' : X → ℝ × ℝ := fun p => by
    classical
    exact if p ∈ Z' then (1, 0) else stereo (h' p)
  have hΦ'_cont : Continuous Φ' := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ Z'
    · rw [ContinuousAt]
      have hΦ'p : Φ' p = (1, 0) := by simp [Φ', hp]
      rw [hΦ'p, tendsto_nhds]
      intro V hV_open h10V
      have hst : Tendsto (fun q => stereo (h' q)) (𝓝[Z'ᶜ] p) (𝓝 (1, 0)) :=
        tendsto_stereo_atTop_abs.comp (tendsto_comap_iff.mpr (hh'_tendsto p hp))
      have hev : ∀ᶠ q in 𝓝[Z'ᶜ] p, stereo (h' q) ∈ V := hst.eventually (hV_open.mem_nhds h10V)
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with q hq
      by_cases hqZ : q ∈ Z'
      · simp [Φ', hqZ, h10V]
      · simp [Φ', hqZ, hq hqZ]
    · have hopen : Z'ᶜ ∈ 𝓝 p := hZ'_cl.isOpen_compl.mem_nhds hp
      have heq_ev : Φ' =ᶠ[𝓝 p] fun q => stereo (h' q) := by
        filter_upwards [hopen] with q hq
        have hq' : q ∉ Z' := hq
        simp [Φ', hq']
      have hc : ContinuousAt (fun q => stereo (h' q)) p :=
        (continuous_stereo.comp_continuousOn hh'_cont).continuousAt hopen
      exact hc.congr heq_ev.symm
  have hΦ'_eq_Φ : Φ' = Φ := by
    refine hΦ'_cont.ext_on hU_dense hΦ_cont (fun x hx => ?_)
    have hxZ' : x ∉ Z' := fun h => hx (hZ'_sub h)
    have h1 : Φ' x = stereo (h' x) := by simp [Φ', hxZ']
    rw [h1, hh'_eq x hx, hΦ_eq x hx]
  have hZ'_eq : Z' = Z := by
    ext p
    have hval := congr_fun hΦ'_eq_Φ p
    constructor
    · intro hp
      have : Φ' p = (1, 0) := by simp [Φ', hp]
      exact hval.symm.trans this
    · intro hp
      by_contra hpZ'
      have : Φ' p = stereo (h' p) := by simp [Φ', hpZ']
      exact stereo_ne_pole (h' p) (this.symm.trans (hval.trans hp))
  refine ⟨hZ'_eq, fun x hxZ => ?_⟩
  have hxZ' : x ∉ Z' := hZ'_eq ▸ hxZ
  have hval := congr_fun hΦ'_eq_Φ x
  have h1 : Φ' x = stereo (h' x) := by simp [Φ', hxZ']
  change h' x = invStereo (Φ x)
  rw [← hval, h1, invStereo_stereo]

private lemma main_proof :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [ExtremallyDisconnected X], IsHyperstonean X →
      ∀ (Zf Zg : Set X) (f g : X → ℝ), IsSelfAdjointFn Zf f → IsSelfAdjointFn Zg g →
      HasUniqueExtension (Zf ∪ Zg) (fun x => f x + g x) ∧
        HasUniqueExtension (Zf ∪ Zg) (fun x => f x * g x) := by
  intro X _ _ _ _ _ Zf Zg f g ⟨hZfc, hZfi, hf_cont, _⟩ ⟨hZgc, hZgi, hg_cont, _⟩
  have hWc : IsClosed (Zf ∪ Zg) := hZfc.union hZgc
  have hWi : interior (Zf ∪ Zg) = ∅ := interior_union_empty hZfc hZfi hZgi
  have hf_sub : (Zf ∪ Zg)ᶜ ⊆ Zfᶜ := compl_subset_compl.mpr subset_union_left
  have hg_sub : (Zf ∪ Zg)ᶜ ⊆ Zgᶜ := compl_subset_compl.mpr subset_union_right
  exact ⟨hasUniqueExtension_of_continuousOn hWc hWi ((hf_cont.mono hf_sub).add (hg_cont.mono hg_sub)),
    hasUniqueExtension_of_continuousOn hWc hWi ((hf_cont.mono hf_sub).mul (hg_cont.mono hg_sub))⟩

end

end Mo309897Proof

theorem OMA.solution : type_of% @OMA.S_mo_309897.main :=
  Mo309897Proof.main_proof
