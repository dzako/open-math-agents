import OMAStatements.S_mo_496114

/-!
# Disproof of MathOverflow 496114 ("Is there such a thing as a symplectic length?")

We disprove `OMA.S_mo_496114.main` by taking `k = 1`, the compact symplectic 2-torus
`T² = AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` equipped with a 4-chart translation atlas,
and the smooth embedded path `c(t) = (1/8 + t/4, 1/4)` for `t ∈ [0, 1]`.

For every `0 < r < 1/8`, setting `λ = 1 / (6 * r)`, the linear symplectic stretch
`p ↦ (1/4 + λ * p_x, 1/4 + p_y / λ)` maps `stdBall 1 r` into `(0, 1/2) × (0, 1/2)`,
covering `c([0, 1])` with a single symplectic ball of volume at most `(2 * r)^2`.
Hence `sInf (coverSums 1 c) = 0`.
-/

namespace OMA.P_mo_496114

open scoped Manifold ContDiff Classical
open OMA.S_mo_496114

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev T1 : Type := AddCircle (1 : ℝ)
private abbrev T2 : Type := T1 × T1

private noncomputable def mkT1 (t : ℝ) : T1 := (t : T1)

private noncomputable def I (a : ℝ) : Set ℝ := Set.Ioo (a - 1 / 2) (a + 1 / 2)

private lemma mkT1_eq_iff (x y : ℝ) : mkT1 x = mkT1 y ↔ ∃ k : ℤ, x - y = k := by
  unfold mkT1
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    rw [Int.cast_neg]
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith

private lemma mkT1_injOn (a : ℝ) : Set.InjOn mkT1 (I a) := by
  intro x hx y hy hxy
  rw [mkT1_eq_iff] at hxy
  rcases hxy with ⟨k, hk⟩
  have hlt1 : (-1 : ℝ) < x - y := by
    rcases hx with ⟨hx1, _⟩
    rcases hy with ⟨_, hy2⟩
    linarith
  have hlt2 : x - y < 1 := by
    rcases hx with ⟨_, hx2⟩
    rcases hy with ⟨hy1, _⟩
    linarith
  rw [hk] at hlt1 hlt2
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have : k < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  rw [hk0, Int.cast_zero] at hk
  linarith

private lemma isOpen_mkT1_image {s : Set ℝ} (hs : IsOpen s) : IsOpen (mkT1 '' s) := by
  let R := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))
  change IsOpen (Quotient.mk R '' s)
  rw [isOpen_coinduced]
  have hpre : Quotient.mk R ⁻¹' (Quotient.mk R '' s) =
      ⋃ k : ℤ, (fun y : ℝ => y - (k : ℝ)) ⁻¹' s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have h' : mkT1 x = mkT1 y := hxy
      rw [mkT1_eq_iff] at h'
      rcases h' with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have heq : y - ((-k : ℤ) : ℝ) = x := by
        rw [Int.cast_neg]
        linarith
      rwa [heq]
    · rintro ⟨k, hk⟩
      refine ⟨y - (k : ℝ), hk, ?_⟩
      change mkT1 (y - (k : ℝ)) = mkT1 y
      rw [mkT1_eq_iff]
      exact ⟨-k, by rw [Int.cast_neg]; ring⟩
  change IsOpen (Quotient.mk R ⁻¹' (Quotient.mk R '' s))
  rw [hpre]
  exact isOpen_iUnion fun k => hs.preimage (continuous_sub_right (k : ℝ))

private noncomputable def inv1 (a : ℝ) (u : T1) : ℝ :=
  if h : u ∈ mkT1 '' I a then Classical.choose h else 0

private lemma inv1_mkT1 {a t : ℝ} (ht : t ∈ I a) : inv1 a (mkT1 t) = t := by
  have hex : mkT1 t ∈ mkT1 '' I a := ⟨t, ht, rfl⟩
  have hdef : inv1 a (mkT1 t) = Classical.choose hex := dif_pos hex
  rw [hdef]
  exact mkT1_injOn a (Classical.choose_spec hex).1 ht (Classical.choose_spec hex).2

private noncomputable def chart1 (a : ℝ) : OpenPartialHomeomorph T1 ℝ where
  toFun := inv1 a
  invFun := mkT1
  source := mkT1 '' (I a)
  target := I a
  map_source' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [inv1_mkT1 ht]
    exact ht
  map_target' t ht := ⟨t, ht, rfl⟩
  left_inv' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [inv1_mkT1 ht]
  right_inv' t ht := inv1_mkT1 ht
  open_source := isOpen_mkT1_image isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_iff]
    rintro x ⟨t, htI, rfl⟩ V hV hxV
    rw [inv1_mkT1 htI] at hxV
    refine ⟨mkT1 '' (V ∩ I a), isOpen_mkT1_image (hV.inter isOpen_Ioo), ⟨t, ⟨hxV, htI⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨s, ⟨hsV, hsI⟩, rfl⟩, _⟩
    rw [Set.mem_preimage, inv1_mkT1 hsI]
    exact hsV
  continuousOn_invFun := continuous_quotient_mk'.continuousOn

private noncomputable def toE1 (p : ℝ × ℝ) : E 1 :=
  fun q => if q.2 then p.2 else p.1

private noncomputable def ofE1 (v : E 1) : ℝ × ℝ :=
  (v (0, false), v (0, true))

private noncomputable def e1LinearEquiv : (ℝ × ℝ) ≃L[ℝ] E 1 where
  toFun := toE1
  invFun := ofE1
  left_inv p := by ext <;> rfl
  right_inv v := by
    ext ⟨i, b⟩
    fin_cases i
    cases b <;> rfl
  map_add' p q := by
    ext ⟨i, b⟩
    cases b <;> rfl
  map_smul' r p := by
    ext ⟨i, b⟩
    cases b <;> rfl
  continuous_toFun := by
    refine continuous_pi fun q => ?_
    cases hb : q.2
    · simpa [toE1, hb] using (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
    · simpa [toE1, hb] using (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
  continuous_invFun :=
    (continuous_apply (0, false)).prodMk (continuous_apply (0, true))

private noncomputable def pairChart (a b : ℝ) : OpenPartialHomeomorph T2 (E 1) :=
  ((chart1 a).prod (chart1 b)).trans e1LinearEquiv.toHomeomorph.toOpenPartialHomeomorph

private lemma mem_Ioo_half_sub {a t : ℝ} (ha : a = 0 ∨ a = 1 / 2)
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) : t ∈ I a := by
  rcases ht with ⟨ht0, ht1⟩
  rcases ha with rfl | rfl <;> simp only [I, Set.mem_Ioo] <;> constructor <;> linarith

private lemma pairChart_apply_mkT1 {a b x y : ℝ} (hx : x ∈ I a) (hy : y ∈ I b) :
    pairChart a b (mkT1 x, mkT1 y) = toE1 (x, y) := by
  simp only [pairChart, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  change toE1 (inv1 a (mkT1 x), inv1 b (mkT1 y)) = toE1 (x, y)
  rw [inv1_mkT1 hx, inv1_mkT1 hy]

private lemma pairChart_symm_apply (a b : ℝ) (x : E 1) :
    (pairChart a b).symm x = (mkT1 (x (0, false)), mkT1 (x (0, true))) :=
  rfl

private lemma pairChart_apply_Ioo {a b x y : ℝ} (ha : a = 0 ∨ a = 1 / 2)
    (hb : b = 0 ∨ b = 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    pairChart a b (mkT1 x, mkT1 y) = toE1 (x, y) :=
  pairChart_apply_mkT1 (mem_Ioo_half_sub ha hx) (mem_Ioo_half_sub hb hy)

private lemma mem_pairChart_source_Ioo {a b x y : ℝ} (ha : a = 0 ∨ a = 1 / 2)
    (hb : b = 0 ∨ b = 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (mkT1 x, mkT1 y) ∈ (pairChart a b).source := by
  have hxI : x ∈ I a := mem_Ioo_half_sub ha hx
  have hyI : y ∈ I b := mem_Ioo_half_sub hb hy
  simp only [pairChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_univ, and_true, Set.mem_prod]
  exact ⟨⟨x, hxI, rfl⟩, ⟨y, hyI, rfl⟩⟩

private noncomputable def pickCenter (u : T1) : ℝ :=
  if u ∈ mkT1 '' I 0 then 0 else 1 / 2

private lemma mem_chart1_pickCenter (u : T1) : u ∈ (chart1 (pickCenter u)).source := by
  by_cases hu : u ∈ mkT1 '' I 0
  · simp only [pickCenter, hu, ↓reduceIte]
    exact hu
  · simp only [pickCenter, hu, ↓reduceIte]
    change u ∈ mkT1 '' I (1 / 2)
    have hq : ∃ r : ℝ, mkT1 r = u := Quotient.exists_rep u
    rcases hq with ⟨r, rfl⟩
    let k : ℤ := ⌊r⌋
    let r' : ℝ := r - k
    have hr0 : 0 ≤ r' := sub_nonneg.mpr (Int.floor_le r)
    have hr1 : r' < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
    have hr'_ne : mkT1 r' = mkT1 r := by
      rw [mkT1_eq_iff]
      exact ⟨-k, by rw [Int.cast_neg]; ring⟩
    have hr'pos : 0 < r' := by
      by_contra hle
      have h0 : r' = 0 := le_antisymm (not_lt.mp hle) hr0
      apply hu
      refine ⟨0, ?_, ?_⟩
      · simp [I]
      · rw [← hr'_ne, h0]
    refine ⟨r', ?_, hr'_ne⟩
    simp only [I, Set.mem_Ioo]
    constructor <;> linarith

private lemma pickCenter_eq_zero_or_half (u : T1) : pickCenter u = 0 ∨ pickCenter u = 1 / 2 := by
  by_cases hu : u ∈ mkT1 '' I 0
  · left; simp [pickCenter, hu]
  · right; simp [pickCenter, hu]

private noncomputable local instance instChartedSpaceT2 : ChartedSpace (E 1) T2 where
  atlas := {e | ∃ a b : ℝ, (a = 0 ∨ a = 1 / 2) ∧ (b = 0 ∨ b = 1 / 2) ∧ e = pairChart a b}
  chartAt p := pairChart (pickCenter p.1) (pickCenter p.2)
  mem_chart_source p := by
    simp only [pairChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, and_true, Set.mem_prod]
    exact ⟨mem_chart1_pickCenter p.1, mem_chart1_pickCenter p.2⟩
  chart_mem_atlas p :=
    ⟨pickCenter p.1, pickCenter p.2, pickCenter_eq_zero_or_half p.1,
      pickCenter_eq_zero_or_half p.2, rfl⟩

private lemma transition_isSymplecticOn (a b a' b' : ℝ) :
    IsSymplecticOn (fun x => pairChart a' b' ((pairChart a b).symm x))
      ((pairChart a b).symm.trans (pairChart a' b')).source := by
  have hloc : ∀ x ∈ ((pairChart a b).symm.trans (pairChart a' b')).source,
      ∃ c : E 1, (fun y => pairChart a' b' ((pairChart a b).symm y)) =ᶠ[nhds x] (fun y => y + c) := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    rcases hx with ⟨hx_t, hx_s'⟩
    simp only [pairChart, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, ContinuousLinearEquiv.coe_symm_toHomeomorph,
      Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, OpenPartialHomeomorph.prod_target,
      Set.mem_prod] at hx_t
    have hx1I : x (0, false) ∈ I a := hx_t.1
    have hx2I : x (0, true) ∈ I b := hx_t.2
    rw [Set.mem_preimage, pairChart_symm_apply] at hx_s'
    simp only [pairChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, and_true, Set.mem_prod] at hx_s'
    change mkT1 (x (0, false)) ∈ mkT1 '' I a' ∧ mkT1 (x (0, true)) ∈ mkT1 '' I b' at hx_s'
    rcases hx_s' with ⟨hxs1, hxs2⟩
    rcases hxs1 with ⟨y1, hy1I, hy1_eq⟩
    rcases hxs2 with ⟨y2, hy2I, hy2_eq⟩
    have hk1 : ∃ k1 : ℤ, y1 - x (0, false) = k1 := (mkT1_eq_iff _ _).mp hy1_eq
    have hk2 : ∃ k2 : ℤ, y2 - x (0, true) = k2 := (mkT1_eq_iff _ _).mp hy2_eq
    rcases hk1 with ⟨k1, hk1⟩
    rcases hk2 with ⟨k2, hk2⟩
    refine ⟨toE1 (k1, k2), ?_⟩
    have hU : IsOpen {z : E 1 | z (0, false) ∈ I a ∧ z (0, true) ∈ I b ∧
        z (0, false) + (k1 : ℝ) ∈ I a' ∧ z (0, true) + (k2 : ℝ) ∈ I b'} := by
      refine (isOpen_Ioo.preimage (continuous_apply (0, false))).inter ?_
      refine (isOpen_Ioo.preimage (continuous_apply (0, true))).inter ?_
      refine (isOpen_Ioo.preimage ((continuous_apply (0, false)).add continuous_const)).inter ?_
      exact isOpen_Ioo.preimage ((continuous_apply (0, true)).add continuous_const)
    have hxU : x ∈ {z : E 1 | z (0, false) ∈ I a ∧ z (0, true) ∈ I b ∧
        z (0, false) + (k1 : ℝ) ∈ I a' ∧ z (0, true) + (k2 : ℝ) ∈ I b'} := by
      refine ⟨hx1I, hx2I, ?_, ?_⟩
      · convert hy1I using 1; linarith
      · convert hy2I using 1; linarith
    refine Filter.eventually_of_mem (hU.mem_nhds hxU) ?_
    rintro z ⟨_, _, hz1a', hz2b'⟩
    have h1 : mkT1 (z (0, false)) = mkT1 (z (0, false) + k1) := by
      rw [mkT1_eq_iff]; exact ⟨-k1, by rw [Int.cast_neg]; ring⟩
    have h2 : mkT1 (z (0, true)) = mkT1 (z (0, true) + k2) := by
      rw [mkT1_eq_iff]; exact ⟨-k2, by rw [Int.cast_neg]; ring⟩
    dsimp only
    rw [pairChart_symm_apply, h1, h2, pairChart_apply_mkT1 hz1a' hz2b']
    ext ⟨i, s⟩
    fin_cases i
    cases s <;> simp [toE1]
  refine ⟨fun x hx => ?_, fun x hx u v => ?_⟩
  · rcases hloc x hx with ⟨c, hfc⟩
    have hcd : ContDiffAt ℝ ∞ (fun y : E 1 => y + c) x :=
      contDiffAt_id.add contDiffAt_const
    exact (hcd.congr_of_eventuallyEq hfc).contDiffWithinAt
  · rcases hloc x hx with ⟨c, hfc⟩
    have hadd : HasFDerivAt (fun y : E 1 => y + c) (ContinuousLinearMap.id ℝ (E 1)) x :=
      (hasFDerivAt_id x).add_const c
    have hfd : fderiv ℝ (fun y : E 1 => pairChart a' b' ((pairChart a b).symm y)) x =
        ContinuousLinearMap.id ℝ (E 1) := by
      rw [hfc.fderiv_eq, hadd.fderiv]
    rw [hfd]
    rfl

private noncomputable def pathC (t : ℝ) : T2 :=
  (mkT1 (1 / 8 + t / 4), mkT1 (1 / 4))

private lemma pathC_mem_Ioo {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 8 + t / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rcases ht with ⟨ht0, ht1⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma pathC_nonconstant :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, pathC s ≠ pathC t := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro h
  have h1 : mkT1 (1 / 8 + (0 : ℝ) / 4) = mkT1 (1 / 8 + (1 : ℝ) / 4) := congrArg Prod.fst h
  rw [mkT1_eq_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hlt1 : (-1 : ℝ) < (k : ℝ) := by linarith
  have hlt2 : (k : ℝ) < 1 := by linarith
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have : k < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  rw [hk0, Int.cast_zero] at hk
  linarith

private lemma pathC_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E 1) ∞ pathC (Set.Icc 0 1) := by
  intro t ht
  rcases pathC_mem_Ioo ht with ⟨hx, hy⟩
  have hchart_mem : chartAt (E 1) (pathC t) ∈ atlas (E 1) T2 := chart_mem_atlas (E 1) (pathC t)
  rcases hchart_mem with ⟨a, b, ha, hb, hchart_eq⟩
  have hopen : IsOpen {s : ℝ | 1 / 8 + s / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (continuous_const.add (continuous_id.div_const 4))
  have hpre : {s : ℝ | 1 / 8 + s / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2)} ∈ nhds t :=
    hopen.mem_nhds hx
  refine ⟨?_, ?_⟩
  · apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.prodMk ?_ continuousAt_const
    exact continuous_quotient_mk'.continuousAt.comp
      (continuousAt_const.add (continuousAt_id.div_const 4))
  · have heq : (fun s => (chartAt (E 1) (pathC t)) (pathC s)) =ᶠ[nhds t]
        (fun s => toE1 (1 / 8 + s / 4, 1 / 4)) := by
      refine Filter.eventually_of_mem hpre ?_
      intro s hs
      dsimp only
      rw [hchart_eq]
      exact pairChart_apply_Ioo ha hb hs hy
    have hcd : ContDiffAt ℝ ∞ (fun s : ℝ => toE1 (1 / 8 + s / 4, 1 / 4)) t := by
      have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => (1 / 8 + s / 4, (1 / 4 : ℝ))) t :=
        ((contDiffAt_const (c := (1 / 8 : ℝ))).add (contDiffAt_id.div_const 4)).prodMk
          (contDiffAt_const (c := (1 / 4 : ℝ)))
      exact e1LinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp t h1
    have hcd' : ContDiffWithinAt ℝ ∞
        ((chartAt (E 1) (pathC t)) ∘ pathC)
        (Set.Icc 0 1) t :=
      (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
    simpa [ContDiffWithinAtProp, chartAt_self_eq, extChartAt_model_space_eq_id] using hcd'

private noncomputable def stretch (r : ℝ) (p : E 1) : ℝ × ℝ :=
  (1 / 4 + (1 / (6 * r)) * p (0, false), 1 / 4 + (6 * r) * p (0, true))

private noncomputable def stretchMap (r : ℝ) (p : E 1) : T2 :=
  (mkT1 (stretch r p).1, mkT1 (stretch r p).2)

private lemma stretch_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 8)
    {p : E 1} (hp : p ∈ stdBall 1 r) :
    (stretch r p).1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (stretch r p).2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hsum : p (0, false) ^ 2 + p (0, true) ^ 2 < r ^ 2 := by
    have h0 : ∑ j : Fin 1 × Bool, p j ^ 2 = p (0, false) ^ 2 + p (0, true) ^ 2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]
      ring
    rwa [← h0]
  have hp1_sq : p (0, false) ^ 2 < r ^ 2 := by linarith [sq_nonneg (p (0, true))]
  have hp2_sq : p (0, true) ^ 2 < r ^ 2 := by linarith [sq_nonneg (p (0, false))]
  have hp1_abs : |p (0, false)| < r := by
    rw [← abs_of_pos hr0]
    exact sq_lt_sq.mp hp1_sq
  have hp2_abs : |p (0, true)| < r := by
    rw [← abs_of_pos hr0]
    exact sq_lt_sq.mp hp2_sq
  have h1 : |1 / (6 * r) * p (0, false)| < 1 / 6 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 / (6 * r)) * |p (0, false)| < (1 / (6 * r)) * r := by gcongr
      _ = 1 / 6 := by field_simp
  have h2 : |6 * r * p (0, true)| < 1 / 8 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hrr : 6 * r * |p (0, true)| < 6 * r * r := by gcongr
    have hsq : 6 * r * r < 1 / 8 := by nlinarith
    linarith
  rcases abs_lt.mp h1 with ⟨h1l, h1r⟩
  rcases abs_lt.mp h2 with ⟨h2l, h2r⟩
  simp only [stretch, Set.mem_Ioo]
  constructor <;> constructor <;> linarith

private lemma stretchMap_isSymplecticBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 8) :
    IsSymplecticBall r (stretchMap r) := by
  refine ⟨hr0, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have hpI := stretch_mem_Ioo hr0 hr1 hp
    have hqI := stretch_mem_Ioo hr0 hr1 hq
    have h1 : (stretch r p).1 = (stretch r q).1 := by
      have hm : mkT1 (stretch r p).1 = mkT1 (stretch r q).1 := congrArg Prod.fst hpq
      exact mkT1_injOn 0 (mem_Ioo_half_sub (Or.inl rfl) hpI.1)
        (mem_Ioo_half_sub (Or.inl rfl) hqI.1) hm
    have h2 : (stretch r p).2 = (stretch r q).2 := by
      have hm : mkT1 (stretch r p).2 = mkT1 (stretch r q).2 := congrArg Prod.snd hpq
      exact mkT1_injOn 0 (mem_Ioo_half_sub (Or.inl rfl) hpI.2)
        (mem_Ioo_half_sub (Or.inl rfl) hqI.2) hm
    simp only [stretch] at h1 h2
    have hx : p (0, false) = q (0, false) := by
      have hsub : 1 / (6 * r) * p (0, false) = 1 / (6 * r) * q (0, false) := by linarith
      exact mul_left_cancel₀ (by positivity) hsub
    have hy : p (0, true) = q (0, true) := by
      have hsub : 6 * r * p (0, true) = 6 * r * q (0, true) := by linarith
      exact mul_left_cancel₀ (by positivity) hsub
    ext ⟨i, b⟩
    fin_cases i
    cases b <;> assumption
  · refine Continuous.continuousOn ?_
    refine Continuous.prodMk ?_ ?_
    · exact continuous_quotient_mk'.comp
        (continuous_const.add (continuous_const.mul (continuous_apply (0, false))))
    · exact continuous_quotient_mk'.comp
        (continuous_const.add (continuous_const.mul (continuous_apply (0, true))))
  · intro e he
    rcases he with ⟨a, b, ha, hb, rfl⟩
    let L : E 1 →L[ℝ] E 1 :=
      (ContinuousLinearMap.proj (0, false)).smulRight (toE1 (1 / (6 * r), 0)) +
      (ContinuousLinearMap.proj (0, true)).smulRight (toE1 (0, 6 * r))
    let c0 : E 1 := toE1 (1 / 4, 1 / 4)
    have haff : ∀ p : E 1, toE1 (stretch r p) = L p + c0 := by
      intro p
      ext ⟨i, s⟩
      fin_cases i
      cases s <;> simp [L, c0, toE1, stretch] <;> ring
    have hpre_sub : stdBall 1 r ∩ stretchMap r ⁻¹' (pairChart a b).source = stdBall 1 r := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
      intro hp
      have hpI := stretch_mem_Ioo hr0 hr1 hp
      exact mem_pairChart_source_Ioo ha hb hpI.1 hpI.2
    rw [hpre_sub]
    have hopen : IsOpen (stdBall 1 r) :=
      isOpen_lt (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2) continuous_const
    have hcongr : Set.EqOn (fun p => pairChart a b (stretchMap r p))
        (fun p => L p + c0) (stdBall 1 r) := by
      intro p hp
      have hpI := stretch_mem_Ioo hr0 hr1 hp
      dsimp only
      rw [← haff p]
      exact pairChart_apply_Ioo ha hb hpI.1 hpI.2
    refine ⟨?_, ?_⟩
    · have hcd : ContDiffOn ℝ ∞ (fun p : E 1 => L p + c0) (stdBall 1 r) :=
        (L.contDiff.add contDiff_const).contDiffOn
      exact hcd.congr hcongr
    · intro x hx u v
      have hfd1 : fderiv ℝ (fun p => pairChart a b (stretchMap r p)) x =
          fderiv ℝ (fun p : E 1 => L p + c0) x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hopen.mem_nhds hx) hcongr)
      have hfd2 : fderiv ℝ (fun p : E 1 => L p + c0) x = L :=
        (L.hasFDerivAt.add_const c0).fderiv
      rw [hfd1, hfd2]
      have hL : ∀ w : E 1, (L w) (0, false) = 1 / (6 * r) * w (0, false) ∧
          (L w) (0, true) = 6 * r * w (0, true) := by
        intro w
        constructor <;> simp [L, toE1] <;> ring
      simp only [form, Fin.sum_univ_one]
      rw [(hL u).1, (hL u).2, (hL v).1, (hL v).2]
      field_simp

private lemma pathC_subset_stretchMap {r : ℝ} (hr0 : 0 < r) :
    pathC '' Set.Icc 0 1 ⊆ stretchMap r '' stdBall 1 r := by
  rintro _ ⟨t, ht, rfl⟩
  let p : E 1 := toE1 (6 * r * (t / 4 - 1 / 8), 0)
  refine ⟨p, ?_, ?_⟩
  · have hsum : ∑ j : Fin 1 × Bool, p j ^ 2 = (6 * r * (t / 4 - 1 / 8)) ^ 2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]
      simp [p, toE1]
    rw [stdBall, Set.mem_ofPred_eq, hsum]
    rcases ht with ⟨ht0, ht1⟩
    have hbd : |t / 4 - 1 / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |6 * r * (t / 4 - 1 / 8)| ≤ 3 / 4 * r := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 6 * r * |t / 4 - 1 / 8| ≤ 6 * r * (1 / 8) := by gcongr
        _ = 3 / 4 * r := by ring
    have hlt : |6 * r * (t / 4 - 1 / 8)| < r := by linarith
    have hsq : |6 * r * (t / 4 - 1 / 8)| ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (6 * r * (t / 4 - 1 / 8))]) hlt
    rwa [sq_abs] at hsq
  · simp only [stretchMap, stretch, p, toE1, Bool.false_eq_true, ↓reduceIte]
    have hx : 1 / 4 + 1 / (6 * r) * (6 * r * (t / 4 - 1 / 8)) = 1 / 8 + t / 4 := by
      field_simp
      ring
    have hy : 1 / 4 + 6 * r * 0 = (1 / 4 : ℝ) := by ring
    rw [hx, hy]
    rfl

private lemma volume_stdBall_le {r : ℝ} (hr0 : 0 < r) :
    (MeasureTheory.volume (stdBall 1 r)).toReal ≤ 4 * r ^ 2 := by
  let box : Set (E 1) := Set.pi Set.univ (fun _ : Fin 1 × Bool => Set.Icc (-r) r)
  have hsub : stdBall 1 r ⊆ box := by
    intro p hp j _
    have hsq : p j ^ 2 ≤ ∑ i : Fin 1 × Bool, p i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ j)
    have hpj : p j ^ 2 < r ^ 2 := lt_of_le_of_lt hsq hp
    have habs : |p j| < r := by
      rw [← abs_of_pos hr0]
      exact sq_lt_sq.mp hpj
    exact abs_le.mp habs.le
  have hvol_box : MeasureTheory.volume box = (ENNReal.ofReal (2 * r)) ^ 2 := by
    have hv : MeasureTheory.volume box = ∏ _j : Fin 1 × Bool, MeasureTheory.volume (Set.Icc (-r) r) :=
      MeasureTheory.volume_pi_pi (fun _ : Fin 1 × Bool => Set.Icc (-r) r)
    rw [hv]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hle : MeasureTheory.volume (stdBall 1 r) ≤ (ENNReal.ofReal (2 * r)) ^ 2 :=
    (MeasureTheory.measure_mono hsub).trans hvol_box.le
  have htoReal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at htoReal
  linarith

end OMA.P_mo_496114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro hmain
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let instCS := OMA.P_mo_496114.instChartedSpaceT2
  have hpos := hmain 1 zero_lt_one OMA.P_mo_496114.T2
    (fun e he e' he' => by
      rcases he with ⟨a, b, _, _, rfl⟩
      rcases he' with ⟨a', b', _, _, rfl⟩
      exact OMA.P_mo_496114.transition_isSymplecticOn a b a' b')
    OMA.P_mo_496114.pathC OMA.P_mo_496114.pathC_smooth OMA.P_mo_496114.pathC_nonconstant
  set L0 := sInf (OMA.S_mo_496114.coverSums 1 OMA.P_mo_496114.pathC)
  let r : ℝ := min (1 / 16) (L0 / 4)
  have hr0 : 0 < r := lt_min (by norm_num) (by linarith)
  have hr1 : r < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hrL : 2 * r < L0 := by
    have hle : r ≤ L0 / 4 := min_le_right _ _
    linarith
  let L : ℝ :=
    ∑ i : Fin 1, (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 ((fun _ : Fin 1 => r) i))).toReal ^
      ((2 * (1 : ℕ) : ℝ)⁻¹)
  have hLmem : L ∈ OMA.S_mo_496114.coverSums 1 OMA.P_mo_496114.pathC := by
    refine ⟨1, fun _ => r, fun _ => OMA.P_mo_496114.stretchMap r, ?_, ?_, rfl⟩
    · intro _; exact OMA.P_mo_496114.stretchMap_isSymplecticBall hr0 hr1
    · rw [Set.iUnion_const]
      exact OMA.P_mo_496114.pathC_subset_stretchMap hr0
  have hbdd : BddBelow (OMA.S_mo_496114.coverSums 1 OMA.P_mo_496114.pathC) := by
    refine ⟨0, ?_⟩
    rintro x ⟨N, r', φ', _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hL0_le : L0 ≤ L := csInf_le hbdd hLmem
  have hL_le : L ≤ 2 * r := by
    have hvol := OMA.P_mo_496114.volume_stdBall_le hr0
    have hpow : (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ^ ((2 : ℝ)⁻¹) ≤
        (4 * r ^ 2) ^ ((2 : ℝ)⁻¹) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (by norm_num)
    have h4 : (4 * r ^ 2) ^ ((2 : ℝ)⁻¹) = 2 * r := by
      have hsq : 4 * r ^ 2 = (2 * r) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast (2 * r) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    simpa [L, h4] using hpow
  linarith
