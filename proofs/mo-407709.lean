import OMAStatements.S_mo_407709

/-!
A one-dimensional shooting construction at p = 2 produces a nonzero clamped
solution on a bounded smooth interval. The slope starts at zero with derivative
one and second derivative zero. A bounded Lipschitz extension of its vector
field gives existence on a fixed interval by Picard–Lindelöf. The upper
comparison after time one forces a positive-time return to zero. Concavity
bounds the slope before this return, where the extended equation agrees with
the original one. Reflection gives the second zero and an even primitive.
-/

namespace OMA.ClampedProof

open Real Set Metric

abbrev State := ℝ × ℝ × ℝ

def clip (B x : ℝ) := max (-B) (min B x)

theorem clip_lip (B : ℝ) : LipschitzWith 1 (clip B) :=
  (LipschitzWith.id.const_min B).const_max (-B)

theorem clip_bounds {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clip B x| ≤ B := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {B x : ℝ} (h : |x| ≤ B) : clip B x = x := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  simp [clip,min_eq_right h2,max_eq_right h1]

theorem clip_neg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : clip B (-x) = -clip B x := by
  simp only [clip, max_def, min_def]
  split_ifs <;> linarith

def field (s : State) : State :=
  (clip 30000000 s.2.1, clip 500000 s.2.2, -(clip 100 s.1)^2)

theorem field_norm (s : State) : ‖field s‖ ≤ (30000000 : ℝ) := by
  have h1 := clip_bounds (by norm_num : (0:ℝ) ≤ 30000000) s.2.1
  have h2 := clip_bounds (by norm_num : (0:ℝ) ≤ 500000) s.2.2
  have h3 := clip_bounds (by norm_num : (0:ℝ) ≤ 100) s.1
  simp only [field,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_neg,abs_pow]
  exact ⟨h1,by linarith, by nlinarith [sq_nonneg (100-|clip 100 s.1|),
    (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤100)).mpr h3]⟩

theorem field_lipschitz : LipschitzWith 200 field := by
  apply LipschitzWith.of_dist_le_mul
  intro s q
  have h (B x y : ℝ) : |clip B x - clip B y| ≤ |x-y| := by
    simpa [Real.dist_eq] using (clip_lip B).dist_le_mul x y
  have h1 := h 30000000 s.2.1 q.2.1
  have h2 := h 500000 s.2.2 q.2.2
  have h3 := h 100 s.1 q.1
  have hb : |clip 100 s.1 + clip 100 q.1| ≤ 200 := (abs_add_le _ _).trans
    (by linarith [clip_bounds (by norm_num : (0:ℝ) ≤ 100) s.1,
      clip_bounds (by norm_num : (0:ℝ) ≤ 100) q.1])
  have h4 : |-(clip 100 s.1)^2 - -(clip 100 q.1)^2| ≤ 200 * |s.1-q.1| := by
    rw [show -(clip 100 s.1)^2 - -(clip 100 q.1)^2 =
      -((clip 100 s.1-clip 100 q.1)*(clip 100 s.1+clip 100 q.1)) by ring, abs_neg,abs_mul]
    rw [mul_comm (200:ℝ)]
    exact mul_le_mul h3 hb (abs_nonneg _) (abs_nonneg _)
  simp only [field,Prod.dist_eq,Real.dist_eq,max_le_iff]
  norm_num only [NNReal.coe_ofNat]
  have ha : |s.1-q.1| ≤ dist s q := le_max_left _ _
  have hv : |s.2.1-q.2.1| ≤ dist s q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hw : |s.2.2-q.2.2| ≤ dist s q := le_trans (le_max_right _ _) (le_max_right _ _)
  change _ ≤ 200 * dist s q ∧ _ ≤ 200 * dist s q ∧ _ ≤ 200 * dist s q
  exact ⟨by linarith [dist_nonneg (x:=s) (y:=q)], by linarith [dist_nonneg (x:=s) (y:=q)],
    by linarith⟩

theorem capped_flow :
    ∃ α : ℝ → State, α 0 = (0,1,0) ∧
      ∀ t ∈ Ioo (-41:ℝ) 41, HasDerivAt α (field (α t)) t := by
  let t0 : Icc (-41:ℝ) 41 := ⟨0,by constructor <;> norm_num⟩
  have hpl : IsPicardLindelof (fun _ => field) t0 (0,1,0)
      1230000000 0 30000000 200 := by
    constructor
    · exact fun _ _ => field_lipschitz.lipschitzOnWith
    · exact fun _ _ => continuousOn_const
    · exact fun _ _ s _ => field_norm s
    · norm_num [t0]
  obtain ⟨α,h0,hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α,h0,fun t ht => (hα t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

end OMA.ClampedProof


namespace OMA.ClampedProof

open Real Set Metric

private theorem deriv_components {α : ℝ → State} {a : State} {t : ℝ}
    (h : HasDerivAt α a t) :
    HasDerivAt (fun z => (α z).1) a.1 t ∧
    HasDerivAt (fun z => (α z).2.1) a.2.1 t ∧
    HasDerivAt (fun z => (α z).2.2) a.2.2 t := by
  exact ⟨by simpa using h.hasFDerivAt.fst.hasDerivAt,
    by simpa using h.hasFDerivAt.snd.fst.hasDerivAt,
    by simpa using h.hasFDerivAt.snd.snd.hasDerivAt⟩

private def flip (a : State) : State := (-a.1, a.2.1, -a.2.2)

theorem capped_symmetry {α : ℝ → State} (h0 : α 0 = (0,1,0))
    (hα : ∀ t ∈ Ioo (-41:ℝ) 41, HasDerivAt α (field (α t)) t)
    (t : ℝ) (ht : t ∈ Icc (-40:ℝ) 40) : α t = flip (α (-t)) := by
  let β := fun s => flip (α (-s))
  have hβ (s : ℝ) (hs : s ∈ Ioo (-41:ℝ) 41) : HasDerivAt β (field (β s)) s := by
    obtain ⟨h1,h2,h3⟩ := deriv_components (hα (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩)
    have hg := (hasDerivAt_id s).neg
    have d1 := (h1.comp s hg).neg
    have d2 := h2.comp s hg
    have d3 := (h3.comp s hg).neg
    simpa [β,flip,field,Function.comp_def,clip_neg (by norm_num : (0:ℝ)≤500000),
      clip_neg (by norm_num : (0:ℝ)≤100)] using d1.prodMk (d2.prodMk d3)
  have hsub : Icc (-40:ℝ) 40 ⊆ Ioo (-41:ℝ) 41 := fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hinner : Ioo (-40:ℝ) 40 ⊆ Ioo (-41:ℝ) 41 := fun z hz => hsub ⟨hz.1.le,hz.2.le⟩
  apply ODE_solution_unique_of_mem_Icc (v := fun _ => field) (s := fun _ => univ)
    (fun _ _ => field_lipschitz.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-40:ℝ) 40 by constructor <;> norm_num)
    (fun z hz => (hα z (hsub hz)).continuousAt.continuousWithinAt) (fun z hz => hα z (hinner hz))
    (fun _ _ => mem_univ _) (fun z hz => (hβ z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hβ z (hinner hz)) (fun _ _ => mem_univ _) (g := β) _ ht
  simp [β,flip,h0]

theorem uncapped_derivatives {α : ℝ → State} (h0 : α 0 = (0,1,0))
    (hα : ∀ t ∈ Ioo (-41:ℝ) 41, HasDerivAt α (field (α t)) t) :
    ∀ t ∈ Icc (-40:ℝ) 40,
      HasDerivAt (fun s => (α s).1) (α t).2.1 t ∧
      HasDerivAt (fun s => (α s).2.1) (α t).2.2 t ∧
      HasDerivAt (fun s => (α s).2.2) (-(clip 100 (α t).1)^2) t := by
  have hsub : Icc (0:ℝ) 40 ⊆ Ioo (-41:ℝ) 41 := fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 40) : |(α t).2.2| ≤ 500000 := by
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := 40)
      (fun s hs => (deriv_components (hα s (hsub hs))).2.2.hasDerivWithinAt)
      (C := 10000) (fun s _ => by
        change |-(clip 100 (α s).1)^2| ≤ 10000
        rw [abs_neg,abs_pow]
        have h := pow_le_pow_left₀ (abs_nonneg _) (clip_bounds (by norm_num : 0≤(100:ℝ)) (α s).1) 2
        norm_num at h ⊢
        exact h) t ht
    simp only [h0, sub_zero, Real.norm_eq_abs] at hbound
    linarith [ht.2]
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 40) : |(α t).2.1| ≤ 30000000 := by
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := 40)
      (fun s hs => (deriv_components (hα s (hsub hs))).2.1.hasDerivWithinAt)
      (C := 500000) (fun s _ => clip_bounds (by norm_num : (0:ℝ)≤500000) (α s).2.2) t ht
    simp only [h0,sub_zero,Real.norm_eq_abs] at hbound
    rw [abs_le] at hbound ⊢
    constructor <;> linarith [ht.2,hbound.1,hbound.2]
  intro t ht
  have hfull : t ∈ Ioo (-41:ℝ) 41 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨d1,d2,d3⟩ := deriv_components (hα t hfull)
  have hb : |(α t).2.1| ≤ 30000000 ∧ |(α t).2.2| ≤ 500000 := by
    rcases le_total 0 t with h | h
    · exact ⟨hv t ⟨h,ht.2⟩,ha t ⟨h,ht.2⟩⟩
    · have hn : -t ∈ Icc (0:ℝ) 40 := ⟨by linarith,by linarith [ht.1]⟩
      rw [capped_symmetry h0 hα t ht]
      simpa [flip] using And.intro (hv (-t) hn) (ha (-t) hn)
  simpa only [field,clip_eq hb.1,clip_eq hb.2] using And.intro d1 (And.intro d2 d3)

end OMA.ClampedProof


namespace OMA.ClampedProof

open Real Set Filter Topology

/-- Integrate a pointwise derivative comparison on an interval. -/
private theorem compare {a b : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (dg x) x)
    (hinit : f a ≤ g a) (hd : ∀ x ∈ Icc a b, df x ≤ dg x)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ g x := by
  have hder (y) (hy : y ∈ Icc a b) := (hg y hy).sub (hf y hy)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => sub_nonneg.mpr (hd y (interior_subset hy)))
  have h := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  change g a - f a ≤ g x - f x at h
  linarith

theorem shooting {w v a : ℝ → ℝ} (w0 : w 0 = 0) (v0 : v 0 = 1) (a0 : a 0 = 0)
    (dw : ∀ t ∈ Icc (0:ℝ) 40, HasDerivAt w (v t) t)
    (dv : ∀ t ∈ Icc (0:ℝ) 40, HasDerivAt v (a t) t)
    (da : ∀ t ∈ Icc (0:ℝ) 40, HasDerivAt a (-(clip 100 (w t))^2) t) :
    ∃ b ∈ Ioc (0:ℝ) 40, w b = 0 ∧ ∀ t ∈ Icc 0 b, 0 ≤ w t ∧ w t ≤ 40 := by
  have h40 : (0:ℝ) ≤ 40 := by norm_num
  have h1 : Icc (0:ℝ) 1 ⊆ Icc (0:ℝ) 40 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have hafter : Icc (1:ℝ) 40 ⊆ Icc (0:ℝ) 40 := fun t ht => ⟨by linarith [ht.1],ht.2⟩
  have ha (t) (ht : t ∈ Icc (0:ℝ) 40) : a t ≤ 0 :=
    compare da (g := fun _ => 0) (fun x _ => hasDerivAt_const x 0) a0.le
      (fun x _ => neg_nonpos.mpr (sq_nonneg _)) ht
  have hv (t) (ht : t ∈ Icc (0:ℝ) 40) : v t ≤ 1 :=
    compare dv (g := fun _ => 1) (fun x _ => hasDerivAt_const x 1) v0.le ha ht
  have hw (t) (ht : t ∈ Icc (0:ℝ) 40) : w t ≤ t :=
    compare dw (g := id) (fun x _ => hasDerivAt_id x) w0.le hv ht
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0:ℝ) 40)
    (fun t ht => (dw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dw t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (dv t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ha t (interior_subset ht))
  have nonneg_until (b : ℝ) (hb : b ∈ Icc (0:ℝ) 40) (hwb : 0 ≤ w b) :
      ∀ t ∈ Icc (0:ℝ) b, 0 ≤ w t := by
    have h0 : 0 ∈ {x ∈ Icc (0:ℝ) 40 | 0 ≤ w x} := ⟨left_mem_Icc.mpr h40,w0.ge⟩
    have hbs : b ∈ {x ∈ Icc (0:ℝ) 40 | 0 ≤ w x} := ⟨hb,hwb⟩
    exact fun t ht => ((hconc.convex_ge 0).ordConnected.out h0 hbs ht).2
  have hneg : w 40 < 0 := by
    by_contra! hnon
    have hn := nonneg_until 40 (right_mem_Icc.mpr h40) hnon
    have herr (t) (ht : t ∈ Icc (0:ℝ) 1) : clip 100 (w t) = w t := by
      apply clip_eq
      rw [abs_of_nonneg (hn t (h1 ht))]
      linarith [hw t (h1 ht),ht.2]
    have al (t) (ht : t ∈ Icc (0:ℝ) 1) : -t ≤ a t := by
      apply compare (f := fun x : ℝ => -x) (fun x _ => (hasDerivAt_id x).neg)
        (fun x hx => da x (h1 hx)) (by simp [a0]) _ ht
      intro x hx
      rw [herr x hx]
      have hl := hn x (h1 hx)
      have hu : w x ≤ 1 := (hw x (h1 hx)).trans hx.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+w x by linarith)]
    have vl (t) (ht : t ∈ Icc (0:ℝ) 1) : 1-t ≤ v t := by
      apply compare (f := fun x : ℝ => 1-x) (fun x _ => (hasDerivAt_const x 1).sub (hasDerivAt_id x))
        (fun x hx => dv x (h1 hx)) (by simp [v0]) _ ht
      intro x hx
      linarith [al x hx,hx.2]
    have wl (t) (ht : t ∈ Icc (0:ℝ) 1) : t-t^2/2 ≤ w t := by
      apply compare (f := fun x : ℝ => x-x^2/2)
        (fun x _ => (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2))
        (fun x hx => dw x (h1 hx)) (by simp [w0]) _ ht
      intro x hx
      simpa using vl x hx
    have hcubic (t) (ht : t ∈ Icc (0:ℝ) 1) : a t ≤ -t^3/12 := by
      apply compare (fun x hx => da x (h1 hx)) (g := fun x : ℝ => -x^3/12)
        (fun x _ => (((hasDerivAt_id x).pow 3).neg).div_const 12) (by simp [a0]) _ ht
      intro x hx
      rw [herr x hx]
      have hl : x/2 ≤ w x := by nlinarith [wl x hx,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
      have hsq := pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ x/2) hl 2
      norm_num [id] at *
      nlinarith
    have a1 : a 1 ≤ -(1/12:ℝ) := by
      have h := hcubic 1 (by constructor <;> norm_num)
      norm_num at h ⊢
      exact h
    have alate (t) (ht : t ∈ Icc (1:ℝ) 40) : a t ≤ -(1/12:ℝ) :=
      compare (fun x hx => da x (hafter hx)) (g := fun _ => -(1/12:ℝ))
        (fun x _ => hasDerivAt_const x _) a1 (fun _ _ => neg_nonpos.mpr (sq_nonneg _)) ht
    have vlate (t) (ht : t ∈ Icc (1:ℝ) 40) : v t ≤ 1-(t-1)/12 := by
      apply compare (fun x hx => dv x (hafter hx)) (g := fun x : ℝ => 1-(x-1)/12)
        (fun x _ => (hasDerivAt_const x 1).sub (((hasDerivAt_id x).sub_const 1).div_const 12))
        (by simpa using hv 1 (by constructor <;> norm_num)) _ ht
      intro x hx; simpa using alate x hx
    have wlate (t) (ht : t ∈ Icc (1:ℝ) 40) : w t ≤ t-(t-1)^2/24 := by
      apply compare (fun x hx => dw x (hafter hx)) (g := fun x : ℝ => x-(x-1)^2/24)
        (fun x _ => (hasDerivAt_id x).sub ((((hasDerivAt_id x).sub_const 1).pow 2).div_const 24))
        (by simpa using hw 1 (by constructor <;> norm_num)) _ ht
      intro x hx
      have := vlate x hx
      norm_num [id]
      linarith
    have hf := wlate 40 (by constructor <;> norm_num)
    norm_num at hf
    linarith
  have d0 : HasDerivAt w 1 0 := v0 ▸ dw 0 (left_mem_Icc.mpr h40)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < w t := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp d0).2.eventually
      (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [hs,self_mem_nhdsWithin] with t ht htp
    have ht' : 0 < t := htp
    simpa [slope, w0, ht'.ne', ht', inv_pos.mpr ht', smul_eq_mul] using ht
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, (0<t ∧ t<40) ∧ 0<w t := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<40)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0), hpos] with t ht h40' hp
    exact ⟨⟨ht,h40'⟩,hp⟩
  obtain ⟨s,⟨hps,hs40⟩,hws⟩ := hex.exists
  have hs0 : 0 < s := hps
  have hsmall : Icc s 40 ⊆ Icc (0:ℝ) 40 := fun x hx => ⟨hs0.le.trans hx.1,hx.2⟩
  obtain ⟨b,hb,hwb⟩ := intermediate_value_Icc' hs40.le
    (show ContinuousOn w (Icc s 40) from fun x hx => (dw x (hsmall hx)).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (w 40) (w s) from ⟨hneg.le,hws.le⟩)
  exact ⟨b,⟨hs0.trans_le hb.1,hb.2⟩,hwb,fun t ht =>
    ⟨nonneg_until b (hsmall hb) hwb.ge t ht,(hw t ⟨ht.1,ht.2.trans hb.2⟩).trans (ht.2.trans hb.2)⟩⟩

end OMA.ClampedProof


namespace OMA.ClampedProof

open Real Set Metric Filter Topology MeasureTheory Laplacian
open OMA.S_mo_407709

private theorem smooth_interval {b : ℝ} (hb : 0 < b) : SmoothBoundary (Ioo (-b) b) := by
  intro x hx
  rw [frontier_Ioo (by linarith : -b < b)] at hx
  rcases hx with rfl | hx
  · refine ⟨fun y : ℝ => -b-y, by fun_prop, by ring, ?_, ?_⟩
    · have h := (hasDerivAt_const (-b) (-b)).sub (hasDerivAt_id (-b))
      intro he
      have hnorm := norm_deriv_eq_norm_fderiv (f := fun y : ℝ => -b-y) (x := -b)
      change HasDerivAt (fun y : ℝ => -b-y) (0-1) (-b) at h
      rw [he,h.deriv] at hnorm
      norm_num at hnorm
    · filter_upwards [gt_mem_nhds (by linarith : -b < b)] with y hy
      change (-b < y ∧ y < b) ↔ -b-y < 0
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith,hy⟩⟩
  · have hx' : x = b := hx
    subst x
    refine ⟨fun y : ℝ => y-b, by fun_prop, by ring, ?_, ?_⟩
    · have h := (hasDerivAt_id b).sub_const b
      intro he
      have hnorm := norm_deriv_eq_norm_fderiv (f := fun y : ℝ => y-b) (x := b)
      change HasDerivAt (fun y : ℝ => y-b) 1 b at h
      rw [he,h.deriv] at hnorm
      norm_num at hnorm
    · filter_upwards [lt_mem_nhds (by linarith : -b < b)] with y hy
      change (-b < y ∧ y < b) ↔ y-b < 0
      exact ⟨fun h => by linarith [h.2], fun h => ⟨hy,by linarith⟩⟩

private theorem raise_reg {S : Set ℝ} (hS : IsOpen S) {f h : ℝ → ℝ} (n : ℕ)
    (hd : ∀ x ∈ S, HasDerivAt f (h x) x) (hc : ContDiffOn ℝ n h S) :
    ContDiffOn ℝ (n+1 : ℕ) f S := by
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_deriv_of_isOpen hS]
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,
    hc.congr (fun x hx => (hd x hx).deriv)⟩

private theorem real_lap (f : ℝ → ℝ) : Δ f = deriv (deriv f) := by
  funext x
  simp [InnerProductSpace.laplacian_eq_iteratedDeriv_real,iteratedDeriv_succ]

theorem clamped_example :
    ∃ b : ℝ, 0 < b ∧ ∃ u : ℝ → ℝ,
      ContDiffOn ℝ 4 u (Ioo (-b) b) ∧ ContDiff ℝ 1 u ∧
      (∀ x ∈ frontier (Ioo (-b) b), u x = 0 ∧ fderiv ℝ u x = 0) ∧
      (∀ x ∈ Ioo (-b) b, (Δ (Δ u)) x + ‖fderiv ℝ u x‖^(2:ℝ) = 0) ∧
      ¬ ∀ x ∈ Ioo (-b) b, u x = 0 := by
  obtain ⟨α,h0,hα⟩ := capped_flow
  let w := fun t => (α t).1
  let v := fun t => (α t).2.1
  let a := fun t => (α t).2.2
  have hD := uncapped_derivatives h0 hα
  have hw0 : w 0 = 0 := by simp [w,h0]
  have hv0 : v 0 = 1 := by simp [v,h0]
  have ha0 : a 0 = 0 := by simp [a,h0]
  have hposSub : Icc (0:ℝ) 40 ⊆ Icc (-40:ℝ) 40 := Icc_subset_Icc_left (by norm_num)
  obtain ⟨b,hb,hwb,hseg⟩ := shooting hw0 hv0 ha0
    (fun t ht => (hD t (hposSub ht)).1) (fun t ht => (hD t (hposSub ht)).2.1)
    (fun t ht => (hD t (hposSub ht)).2.2)
  let S := Ioo (-b) b
  have hbi : -b < b := by linarith [hb.1]
  have h0s : 0 ∈ S := ⟨by linarith [hb.1],hb.1⟩
  have hbig : Icc (-b) b ⊆ Icc (-40:ℝ) 40 := Icc_subset_Icc (by linarith [hb.2]) hb.2
  have hsub : S ⊆ Icc (-40:ℝ) 40 := Ioo_subset_Icc_self.trans hbig
  have oddW (t : ℝ) (ht : t ∈ Icc (-40:ℝ) 40) : w (-t) = -w t := by
    have hh := congrArg Prod.fst (capped_symmetry h0 hα t ht)
    change w t = - w (-t) at hh
    linarith
  have wbound (t) (ht : t ∈ Icc (-b) b) : |w t| ≤ 100 := by
    rcases le_total 0 t with hp | hn
    · obtain ⟨lo,hi⟩ := hseg t ⟨hp,ht.2⟩
      rw [abs_of_nonneg lo]
      linarith
    · have hp : -t ∈ Icc 0 b := ⟨by linarith,by linarith [ht.1]⟩
      obtain ⟨lo,hi⟩ := hseg (-t) hp
      rw [← abs_neg, ← oddW t (hbig ht), abs_of_nonneg lo]
      linarith
  let W := fun t => w (clip 40 t)
  have hcont : ContinuousOn w (Icc (-40:ℝ) 40) :=
    fun t ht => (hD t ht).1.continuousAt.continuousWithinAt
  have hW : Continuous W :=
    hcont.comp_continuous (clip_lip 40).continuous (fun x => abs_le.mp (clip_bounds (by norm_num) x))
  have hWw (t) (ht : t ∈ Icc (-40:ℝ) 40) : W t = w t := by
    change w (clip 40 t) = w t
    rw [clip_eq (abs_le.mpr ht)]
  have hodd (t : ℝ) : W (-t) = - W t := by
    dsimp [W]
    rw [clip_neg (by norm_num : (0:ℝ)≤40)]
    exact oddW _ (abs_le.mp (clip_bounds (by norm_num) t))
  let U := fun x => ∫ t in (0:ℝ)..x, W t
  have hU (x : ℝ) : HasDerivAt U (W x) x := intervalIntegral.integral_hasDerivAt_right
    (hW.intervalIntegrable _ _) hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
  have hUb : U (-b) = U b := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) W
    have h1 : (∫ t in -b..0, W t) = -(∫ t in 0..b, W t) := by
      simpa [hodd,intervalIntegral.integral_neg] using h.symm
    dsimp [U]
    rw [intervalIntegral.integral_symm (-b) 0,h1,neg_neg]
  let u := fun x => U x - U b
  have du (x) : HasDerivAt u (W x) x := (hU x).sub_const _
  have duw (x) (hx : x ∈ S) : HasDerivAt u (w x) x := hWw x (hsub hx) ▸ du x
  have dw (x) (hx : x ∈ S) : HasDerivAt w (v x) x := (hD x (hsub hx)).1
  have dv (x) (hx : x ∈ S) : HasDerivAt v (a x) x := (hD x (hsub hx)).2.1
  have da (x) (hx : x ∈ S) : HasDerivAt a (-(w x)^2) x := by
    have hh : HasDerivAt a (-(clip 100 (w x))^2) x := (hD x (hsub hx)).2.2
    rw [clip_eq (wbound x ⟨hx.1.le,hx.2.le⟩)] at hh
    exact hh
  have hc : ContDiffOn ℝ 0 (fun x => -(w x)^2) S :=
    contDiffOn_zero.mpr ((hcont.mono hsub).pow 2).neg
  have hreg := raise_reg (isOpen_Ioo (a := -b) (b := b)) 3 duw
    (raise_reg isOpen_Ioo 2 dw (raise_reg isOpen_Ioo 1 dv (raise_reg isOpen_Ioo 0 da hc)))
  have hu1 : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr
    ⟨fun x => (du x).differentiableAt, by simpa only [funext (fun x => (du x).deriv)] using hW⟩
  refine ⟨b,hb.1,u,hreg,hu1,?_,?_,?_⟩
  · intro x hx
    rw [frontier_Ioo hbi] at hx
    have hbW : W b = 0 := (hWw b (hbig (right_mem_Icc.mpr hbi.le))).trans hwb
    have hst : (x = -b) ∨ (x=b) := hx
    have hzero : W x = 0 := by rcases hst with rfl | rfl <;> simp [hodd,hbW]
    constructor
    · rcases hst with rfl | rfl <;> simp [u,hUb]
    · have he := (du x).hasFDerivAt.fderiv
      simpa [hzero] using he
  · intro x hx
    have e1 : EqOn (deriv u) w S := fun y hy => (duw y hy).deriv
    have e2 : EqOn (deriv (deriv u)) v S := (e1.deriv isOpen_Ioo).trans (fun y hy => (dw y hy).deriv)
    have e3 := (e2.deriv isOpen_Ioo).trans (show EqOn (deriv v) a S from fun y hy => (dv y hy).deriv)
    have e4 := (e3.deriv isOpen_Ioo).trans (show EqOn (deriv a) (fun y => -(w y)^2) S from
      fun y hy => (da y hy).deriv)
    rw [real_lap,real_lap,e4 hx,← norm_deriv_eq_norm_fderiv, e1 hx,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    ring
  · intro hzero
    have he : EqOn u (fun _ => 0) S := hzero
    have he' : EqOn w (fun _ => 0) S := fun y hy => by
      have hj := he.deriv isOpen_Ioo hy
      simpa [(duw y hy).deriv] using hj
    have hj := he'.deriv isOpen_Ioo h0s
    simp [(dw 0 h0s).deriv,hv0] at hj

end OMA.ClampedProof

open OMA.ClampedProof OMA.S_mo_407709 Set Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407709.main) := by
  intro h
  obtain ⟨b,hb,u,hreg,hc,hbdy,hp,hne⟩ := clamped_example
  have hh : -b < b := by linarith
  apply hne (h ℝ _ isOpen_Ioo (Metric.isBounded_Ioo _ _) (isConnected_Ioo hh)
    (smooth_interval hb) 2 (by norm_num) u hreg hc.contDiffOn _ hp)
  intro x hx
  obtain ⟨h0,hder⟩ := hbdy x hx
  refine ⟨h0,?_⟩
  have hmem : x ∈ Icc (-b) b := by simpa [closure_Ioo hh.ne] using frontier_subset_closure hx
  rw [closure_Ioo hh.ne, fderivWithin_eq_fderiv (uniqueDiffOn_Icc hh _ hmem)
    (hc.differentiable (by norm_num) x),hder]
