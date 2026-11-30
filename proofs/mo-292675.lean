import OMAStatements.S_mo_292675

namespace OMA.CubicFlow

open Set Filter Topology Real Metric OMA.S_mo_292675

open scoped NNReal

abbrev Plane := ℝ × ℝ

/-- Stitch Picard solutions on successively longer time intervals using uniqueness. -/
private lemma forward {V : ℝ → Plane → Plane} {K L : ℝ≥0}
    (hK : ∀ t, 0 ≤ t → LipschitzWith K (V t))
    (hc : ∀ p, ContinuousOn (fun t => V t p) (Ici 0))
    (hb : ∀ t, 0 ≤ t → ∀ p, ‖V t p‖ ≤ L) :
    ∃ u : ℝ → Plane, u 0 = 0 ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt u (V t (u t)) (Ici 0) t := by
  have seg (n : ℕ) : ∃ f : ℝ → Plane, f 0 = 0 ∧
      ∀ t ∈ Icc 0 (n+1 : ℝ), HasDerivWithinAt f (V t (f t)) (Icc 0 (n+1 : ℝ)) t := by
    let t0 : Icc 0 (n+1 : ℝ) := ⟨0,by constructor <;> positivity⟩
    have hp : IsPicardLindelof V t0 0 (L * (n+1)) 0 L K := by
      constructor
      · exact fun t ht => (hK t ht.1).lipschitzOnWith
      · exact fun p _ => (hc p).mono fun _ ht => ht.1
      · exact fun t ht p _ => hb t ht.1 p
      · simp [t0,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,max_eq_left (show 0 ≤ (n:ℝ)+1 by positivity)]
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose F F0 dF using seg
  have agree (n m : ℕ) (z : ℝ) (hz : 0 ≤ z) (hn : z < n+1) (hm : z < m+1) :
      F n z = F m z := by
    have useg (i : ℕ) (hi : z < i+1) (t : ℝ) (ht : t ∈ Icc 0 z) :
        HasDerivWithinAt (F i) (V t (F i t)) (Ici t) t := by
      apply (dF i t ⟨ht.1,ht.2.trans hi.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_le_of_lt ht.2 hi))] with w hw hx
      exact ⟨ht.1.trans hw,le_of_lt hx⟩
    have con (i : ℕ) (hi : z < i+1) : ContinuousOn (F i) (Icc 0 z) :=
      fun t ht => ((dF i t ⟨ht.1,ht.2.trans hi.le⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hi.le))
    exact ODE_solution_unique_of_mem_Icc_right (v := V) (s := fun _ => univ)
      (fun t ht => (hK t ht.1).lipschitzOnWith) (con n hn)
      (fun t ht => useg n hn t ⟨ht.1,ht.2.le⟩) (fun _ _ => mem_univ _)
      (con m hm) (fun t ht => useg m hm t ⟨ht.1,ht.2.le⟩) (fun _ _ => mem_univ _)
      ((F0 n).trans (F0 m).symm) (right_mem_Icc.mpr hz)
  let u := fun t : ℝ => F ⌈t⌉₊ t
  refine ⟨u,F0 _,fun t ht => ?_⟩
  let n := ⌈t⌉₊
  have htn : t < n+1 := by have := Nat.le_ceil t; dsimp [n]; linarith
  have he : u =ᶠ[𝓝[Ici 0] t] F n := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htn)] with z hz hz'
    exact agree _ _ z hz (by have := Nat.le_ceil z; linarith) hz'
  have hd := dF n t ⟨ht,htn.le⟩
  have hloc : Icc (0:ℝ) (n+1) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htn)] with z hz hz'
    exact ⟨hz,hz'.le⟩
  exact (hd.mono_of_mem_nhdsWithin hloc).congr_of_eventuallyEq he rfl

private def modes (k : ℝ) (s d : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici 0,
    HasDerivWithinAt s (s t * (s t ^ 2 + 3*d t ^ 2 - 1)) (Ici 0) t ∧
    HasDerivWithinAt d (d t * (3*s t ^ 2 + d t ^ 2 - (1+2*k))) (Ici 0) t

private lemma basin_iff (k : ℝ) (p : Plane) : p ∈ basin k ↔
    ∃ s d : ℝ → ℝ, s 0 = (p.1 + p.2)/2 ∧ d 0 = (p.1 - p.2)/2 ∧
      modes k s d ∧ Tendsto s atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  constructor
  · rintro ⟨u,h0,hu,hl⟩
    have lx : Tendsto (fun t => (u t).1) atTop (𝓝 0) := (continuous_fst.tendsto (0 : Plane)).comp hl
    have ly : Tendsto (fun t => (u t).2) atTop (𝓝 0) := (continuous_snd.tendsto (0 : Plane)).comp hl
    refine ⟨fun t => ((u t).1 + (u t).2)/2, fun t => ((u t).1 - (u t).2)/2,
      by simp [h0],by simp [h0],?_,?_,?_⟩
    · intro t ht
      have h := hu t ht
      have hx : HasDerivWithinAt (fun t => (u t).1) (field k (u t)).1 (Ici 0) t := by
        simpa using h.hasFDerivWithinAt.fst.hasDerivWithinAt
      have hy : HasDerivWithinAt (fun t => (u t).2) (field k (u t)).2 (Ici 0) t := by
        simpa using h.hasFDerivWithinAt.snd.hasDerivWithinAt
      constructor
      · convert (hx.add hy).div_const (2:ℝ) using 1 <;> first | rfl | (dsimp [field]; ring)
      · convert (hx.sub hy).div_const (2:ℝ) using 1 <;> first | rfl | (dsimp [field]; ring)
    · simpa using (lx.add ly).div_const (2:ℝ)
    · simpa using (lx.sub ly).div_const (2:ℝ)
  · rintro ⟨s,d,hs,hd,hm,ls,ld⟩
    refine ⟨fun t => (s t+d t,s t-d t),?_,?_,?_⟩
    · ext <;> simp [hs,hd] <;> ring
    · intro t ht
      obtain ⟨u,v⟩ := hm t ht
      convert (u.add v).prodMk (u.sub v) using 1 <;> ext <;> simp [field] <;> ring
    · change Tendsto _ _ (𝓝 ((0:ℝ), (0:ℝ)))
      simpa using (ls.add ld).prodMk_nhds (ls.sub ld)

private noncomputable def cap (x : ℝ) := exp (2 * min 0 x) - 1

private lemma cap_bounds (x : ℝ) : -1 ≤ cap x ∧ cap x ≤ 0 := by
  unfold cap
  constructor
  · linarith [exp_pos (2 * min 0 x)]
  · have := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) (min_le_left 0 x))
    linarith

private lemma cap_lip : LipschitzWith 2 cap := by
  have h : LipschitzOnWith 2 (fun x : ℝ => exp (2*x)) (Iic 0) := by
    apply (convex_Iic _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => exp (2*x)*2)
    · intro x hx
      convert (((hasDerivAt_id x).const_mul 2).exp).hasDerivWithinAt using 1 <;> simp
    · intro x hx
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnnorm,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      have := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) hx)
      norm_num at *
      linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm := (LipschitzWith.id.const_min (0:ℝ)).dist_le_mul x y
  have hh := h.dist_le_mul _ (min_le_left 0 x) _ (min_le_left 0 y)
  simp only [cap,Real.dist_eq,sub_sub_sub_cancel_right]
  simpa [Real.dist_eq] using hh.trans (mul_le_mul_of_nonneg_left
    (by simpa [min_comm] using hm : dist (min 0 x) (min 0 y) ≤ dist x y) (by positivity))

private lemma bounded_sq {s : ℝ → ℝ} (hc : ContinuousOn s (Ici 0))
    (hl : Tendsto s atTop (𝓝 0)) : ∃ B : ℝ≥0, ∀ t, 0 ≤ t → s t ^ 2 ≤ B := by
  have hsmall : ∀ᶠ t in atTop, s t ^ 2 < 1 := by
    have hl' : Tendsto (fun t => s t ^ 2) atTop (𝓝 0) := by simpa using hl.pow 2
    exact hl'.eventually_lt_const zero_lt_one
  obtain ⟨T,hT⟩ := eventually_atTop.1 hsmall
  have cb := (isCompact_Icc.image_of_continuousOn ((hc.pow 2).mono
    (show Icc 0 T ⊆ Ici 0 from fun _ ht => ht.1))).bddAbove
  obtain ⟨b,hb⟩ := cb
  refine ⟨⟨max 1 b,le_trans zero_le_one (le_max_left _ _)⟩,fun t ht => ?_⟩
  by_cases h : t ≤ T
  · exact (hb ⟨t,⟨ht,h⟩,rfl⟩).trans (le_max_right _ _)
  · exact (hT _ (le_of_not_ge h)).le.trans (le_max_left _ _)

private noncomputable def correction (s d : ℝ → ℝ) (δ t : ℝ) (p : Plane) : Plane :=
  (s t ^ 2 * cap p.1 + 3*d t ^ 2 * cap p.2,
   3*s t ^ 2 * cap p.1 + d t ^ 2 * cap p.2 - 2*δ)

private lemma correction_exists {s d : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ContinuousOn s (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (ls : Tendsto s atTop (𝓝 0)) (ld : Tendsto d atTop (𝓝 0)) :
    ∃ u : ℝ → Plane, u 0 = 0 ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt u (correction s d δ t (u t)) (Ici 0) t := by
  obtain ⟨A,hA⟩ := bounded_sq hc ls
  obtain ⟨B,hB⟩ := bounded_sq hd ld
  apply forward (K := 6*(A+B)) (L := 3*(A+B)+2*⟨δ,hδ⟩)
  · intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have sub (x y : ℝ) : |cap x-cap y| ≤ 2*|x-y| := by
      simpa [Real.dist_eq] using cap_lip.dist_le_mul x y
    have hx : |cap p.1 - cap q.1| ≤ 2 * dist p q :=
      (sub _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have hy : |cap p.2 - cap q.2| ≤ 2 * dist p q :=
      (sub _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 3*(A+B : ℝ)) :
        |a * cap p.1 + b * cap p.2 - (a * cap q.1 + b * cap q.2)| ≤
          6*(A+B : ℝ) * dist p q := by
      rw [show a * cap p.1 + b * cap p.2 - (a * cap q.1 + b * cap q.2) =
        a*(cap p.1-cap q.1)+b*(cap p.2-cap q.2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
        mul_le_mul_of_nonneg_right hab (dist_nonneg (x:=p) (y:=q))]
    simp only [correction,Prod.dist_eq,Real.dist_eq,max_le_iff,sub_sub_sub_cancel_right,
      NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_add]
    constructor
    · apply step _ _ (sq_nonneg _) (by positivity)
      linarith [hA t ht,hB t ht,A.coe_nonneg]
    · apply step _ _ (by positivity) (sq_nonneg _)
      linarith [hA t ht,hB t ht,B.coe_nonneg]
  · intro p
    unfold correction
    fun_prop
  · intro t ht p
    have h1 := cap_bounds p.1
    have h2 := cap_bounds p.2
    have c₁ := mul_le_mul_of_nonneg_left h1.1 (sq_nonneg (s t))
    have c₂ := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg (d t))
    have c₃ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s t)) h1.2
    have c₄ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d t)) h2.2
    simp only [correction,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le,
      NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    change (- (3*((A:ℝ)+B)+2*δ) ≤ _ ∧ _ ≤ 3*((A:ℝ)+B)+2*δ) ∧
      (-(3*((A:ℝ)+B)+2*δ) ≤ _ ∧ _ ≤ 3*((A:ℝ)+B)+2*δ)
    constructor <;> constructor <;> linarith [hA t ht,hB t ht,A.coe_nonneg,B.coe_nonneg]

private lemma decreases {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt f (g t) (Ici 0) t)
    (hg : ∀ t ∈ Ici 0, g t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : f t ≤ f 0 := by
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))
  exact ha (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl (0:ℝ))) ht ht

private lemma basin_mono {a b : ℝ} (hab : a ≤ b) : basin a ⊆ basin b := by
  intro p hp
  obtain ⟨s,d,hs,hd,hm,ls,ld⟩ := (basin_iff a p).1 hp
  obtain ⟨u,h0,hu⟩ := correction_exists (sub_nonneg.mpr hab)
    (fun t ht => (hm t ht).1.continuousWithinAt)
    (fun t ht => (hm t ht).2.continuousWithinAt) ls ld
  let A := fun t => (u t).1
  let B := fun t => (u t).2
  have hA (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt A (correction s d (b-a) t (u t)).1 (Ici 0) t := by
    simpa [A] using (hu t ht).hasFDerivWithinAt.fst.hasDerivWithinAt
  have hB (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt B (correction s d (b-a) t (u t)).2 (Ici 0) t := by
    simpa [B] using (hu t ht).hasFDerivWithinAt.snd.hasDerivWithinAt
  have signs (t : ℝ) : (correction s d (b-a) t (u t)).1 ≤ 0 ∧
      (correction s d (b-a) t (u t)).2 ≤ 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s t)) (cap_bounds (u t).1).2
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d t)) (cap_bounds (u t).2).2
    constructor <;> dsimp [correction] <;> linarith
  have ab (t : ℝ) (ht : 0 ≤ t) : A t ≤ 0 ∧ B t ≤ 0 := by
    simpa [A,B,h0] using And.intro (decreases hA (fun z _ => (signs z).1) ht)
      (decreases hB (fun z _ => (signs z).2) ht)
  have formula {x : ℝ} (hx : x ≤ 0) : cap x = (exp x)^2 - 1 := by
    simp [cap,min_eq_right hx,two_mul,exp_add,pow_two]
  have lim {v c : ℝ → ℝ} (hv : Tendsto v atTop (𝓝 0))
      (hc : ∀ t, 0 ≤ t → c t ≤ 0) : Tendsto (fun t => v t * exp (c t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => |v t|)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (hc t ht))
    · simpa using hv.abs
  apply (basin_iff b p).2
  refine ⟨fun t => s t * exp (A t),fun t => d t * exp (B t),
    by simp [A,h0,hs],by simp [B,h0,hd],?_,
    lim ls (fun t ht => (ab t ht).1),lim ld (fun t ht => (ab t ht).2)⟩
  intro t ht
  obtain ⟨xs,xd⟩ := hm t ht
  obtain ⟨aa,bb⟩ := ab t ht
  constructor
  · apply (xs.mul (hA t ht).exp).congr_deriv
    dsimp [correction,A,B] at *
    rw [formula aa,formula bb]
    ring
  · apply (xd.mul (hB t ht).exp).congr_deriv
    dsimp [correction,A,B] at *
    rw [formula aa,formula bb]
    ring

/-- A convergent mode must start strictly below its scalar threshold. -/
private lemma necessary {v h : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hh : ∀ t, 0 ≤ h t)
    (dv : ∀ t ∈ Ici 0, HasDerivWithinAt v (v t * (v t ^ 2 + h t - c)) (Ici 0) t)
    (lv : Tendsto v atTop (𝓝 0)) : v 0 ^ 2 < c := by
  by_contra! hbad
  let W := fun t : ℝ => 2 * v (max 0 t) ^ 2
  have cv : ContinuousOn v (Ici 0) := fun t ht => (dv t ht).continuousWithinAt
  have cw : Continuous W := by
    have cv' : Continuous (fun t : ℝ => v (max 0 t)) :=
      cv.comp_continuous (continuous_const.max continuous_id) (fun t => Set.mem_Ici.mpr (le_max_left 0 t))
    exact continuous_const.mul (cv'.pow 2)
  let J := fun t : ℝ => ∫ x in (0:ℝ)..t, W x
  have dJ (t : ℝ) : HasDerivAt J (W t) t := intervalIntegral.integral_hasDerivAt_right
    (cw.intervalIntegrable _ _) cw.aestronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  let G := fun t : ℝ => (v t^2-c) * exp (-(J t))
  have dG (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt G (2*v t^2*h t * exp (-(J t))) (Ici 0) t := by
    apply ((((dv t ht).pow 2).sub_const c).mul (dJ t).hasDerivWithinAt.neg.exp).congr_deriv
    simp [W,max_eq_right (Set.mem_Ici.mp ht)]
    ring
  have hinc := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (fun t ht => (dG t ht).continuousWithinAt)
    (fun t ht => (dG t (interior_subset ht)).mono interior_subset)
    (fun t _ => mul_nonneg (mul_nonneg (by positivity) (hh t)) (exp_pos _).le)
  have lower (t : ℝ) (ht : 0 ≤ t) : c ≤ v t ^ 2 := by
    have h0 : 0 ≤ G 0 := mul_nonneg (sub_nonneg.mpr hbad) (exp_pos _).le
    have ht' := h0.trans (hinc (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl (0:ℝ))) ht ht)
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (exp_pos _)).mp ht')
  have tend : Tendsto (fun t => v t ^ 2) atTop (𝓝 0) := by simpa using lv.pow 2
  exact hc.not_ge (ge_of_tendsto tend (by filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using lower t ht))

/-- Explicit forward solution of x' = x (x²-c) below its unstable equilibria. -/
private lemma scalar {r c : ℝ} (hr : r^2 < c) :
    ∃ v : ℝ → ℝ, v 0 = r ∧ (∀ t, HasDerivAt v (v t * (v t^2 - c)) t) ∧
      Tendsto v atTop (𝓝 0) := by
  have hc : 0 < c := lt_of_le_of_lt (sq_nonneg _) hr
  let z := fun t : ℝ => exp (-c*t)
  let D := fun t : ℝ => c-r^2+r^2*z t^2
  have pos (t : ℝ) : 0 < D t := add_pos_of_pos_of_nonneg (sub_pos.mpr hr) (by positivity)
  have dz (t : ℝ) : HasDerivAt z (-c * z t) t := by
    apply (((hasDerivAt_id t).const_mul (-c)).exp).congr_deriv
    simp [z,mul_comm]
  have dD (t : ℝ) : HasDerivAt D (-2*c*r^2*z t^2) t := by
    apply ((((dz t).pow 2).const_mul (r^2)).const_add (c-r^2)).congr_deriv
    simp
    ring
  let v := fun t : ℝ => r*sqrt c*z t / sqrt (D t)
  refine ⟨v,?_,?_,?_⟩
  · have h := (sqrt_pos.mpr hc).ne'
    simp [v,D,z,h]
  · intro t
    have H := (sqrt_pos.mpr (pos t)).ne'
    apply (((dz t).const_mul (r*sqrt c)).div ((dD t).sqrt (pos t).ne') H).congr_deriv
    dsimp [v]
    field_simp [H]
    have h₁ := sq_sqrt (pos t).le
    have h₂ := sq_sqrt hc.le
    ring_nf
    rw [h₂]
    ring
  · have lz : Tendsto z atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    have lD : Tendsto D atTop (𝓝 (c-r^2)) := by
      simpa [D] using (tendsto_const_nhds (x:=c-r^2)).add ((lz.pow 2).const_mul (r^2))
    have hh := (lz.const_mul (r*sqrt c)).div lD.sqrt
      (sqrt_pos.mpr (sub_pos.mpr hr)).ne'
    rw [mul_zero,zero_div] at hh
    exact hh.congr' (Eventually.of_forall fun t => rfl)

private lemma axes {k : ℝ} (hk : -(1/2:ℝ) < k) (r : ℝ) :
    ((r,r) ∈ basin k ↔ r^2 < 1) ∧ ((r,-r) ∈ basin k ↔ r^2 < 1+2*k) := by
  constructor
  · constructor
    · intro hp
      obtain ⟨s,d,hs,_,hm,ls,_⟩ := (basin_iff k _).1 hp
      have h := necessary (c:=1) (h:=fun t => 3*d t^2) (by norm_num)
        (fun t => by positivity) (fun t ht => (hm t ht).1) ls
      convert h using 1; rw [hs]; dsimp; ring
    · intro hr
      obtain ⟨v,h0,hv,lv⟩ := scalar hr
      apply (basin_iff k _).2
      refine ⟨v,fun _ => 0,by rw [h0]; dsimp; ring,by simp,?_,lv,tendsto_const_nhds⟩
      intro t ht
      constructor
      · simpa using (hv t).hasDerivWithinAt (s:=Ici 0)
      · simpa using hasDerivWithinAt_const t (Ici 0) (0:ℝ)
  · constructor
    · intro hp
      obtain ⟨s,d,_,hd,hm,_,ld⟩ := (basin_iff k _).1 hp
      have hd' (t : ℝ) (ht : t ∈ Ici 0) :
          HasDerivWithinAt d (d t * (d t^2 + 3*s t^2 - (1+2*k))) (Ici 0) t := by
        simpa only [add_comm (d t ^2) (3*s t^2)] using (hm t ht).2
      have h := necessary (c:=1+2*k) (h:=fun t => 3*s t^2) (by linarith)
        (fun t => by positivity) hd' ld
      convert h using 1; rw [hd]; dsimp; ring
    · intro hr
      obtain ⟨v,h0,hv,lv⟩ := scalar hr
      apply (basin_iff k _).2
      refine ⟨fun _ => 0,v,by simp,by rw [h0]; dsimp; ring,?_,tendsto_const_nhds,lv⟩
      intro t ht
      constructor
      · simpa using hasDerivWithinAt_const t (Ici 0) (0:ℝ)
      · simpa using (hv t).hasDerivWithinAt (s:=Ici 0)

end OMA.CubicFlow

open OMA.CubicFlow OMA.S_mo_292675 in
theorem OMA.solution : type_of% @OMA.S_mo_292675.main := by
  refine ⟨fun a b ha hab => ?_,fun k hk r => axes hk r⟩
  let r := Real.sqrt (1+2*a)
  have hr : r^2 = 1+2*a := Real.sq_sqrt (by linarith)
  apply Set.ssubset_iff_exists.mpr
  refine ⟨basin_mono hab.le,(r,-r),(axes (k:=b) (by linarith) r).2.mpr (by linarith),?_⟩
  intro hp
  exact (lt_irrefl _) (hr ▸ (axes (k:=a) ha r).2.mp hp)
