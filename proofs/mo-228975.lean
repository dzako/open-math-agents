import OMAStatements.S_mo_228975

namespace OMA.CircleRecovery

open OMA.S_mo_228975 Set Function MeasureTheory
open scoped ContDiff Topology

private theorem diff_unique {f : ℝ → ℝ} {t a b : ℝ} (ht : 0≤t)
    (ha : HasDerivWithinAt f a (Ici 0) t) (hb : HasDerivWithinAt f b (Ici 0) t) : a=b := by
  have u := uniqueDiffOn_Ici (0:ℝ) t ht
  exact (ha.derivWithin u).symm.trans (hb.derivWithin u)

private theorem flux {p w v} (hw : Transports p w) (hv : Transports p v) (t : ℝ) (ht : 0≤t) (a b : ℝ) :
    (v a-w a)*p t a=(v b-w b)*p t b := by
  have z := diff_unique ht (hw.2.2.2 t ht a b (fun _ => 1) contDiff_const)
    (hv.2.2.2 t ht a b (fun _ => 1) contDiff_const)
  simp at z; linarith only [z]

private theorem positive_time {p w} (hp : Density p) (hw : Transports p w) (a : ℝ) :
    ∃ t ≥ 0, 0<p t a := by
  by_contra! none
  have vanish (t : ℝ) (ht : 0≤t) : p t a=0 := le_antisymm (none t ht) ((hp t ht).2.2.1 a)
  have rightvan (t : ℝ) (ht : 0≤t) : p t (a+1)=0 := ((hp t ht).2.1 a).trans (vanish t ht)
  have interval : a≤a+1 := by linarith
  have mass (t : ℝ) (ht : 0≤t) : ∫ x in a..a+1, p t x = 1 := by
    rw [((hp t ht).2.1).intervalIntegral_add_eq a 0,zero_add]; exact (hp t ht).2.2.2
  let moment := fun t => ∫ x in a..a+1, (x-a)*p t x
  have bound (t : ℝ) (ht : 0≤t) : 0 ≤ moment t ∧ moment t≤1 := by
    have cp := (hp t ht).1
    have cn := (hp t ht).2.2.1
    have ci : Continuous (fun x => (x-a)*p t x) := (continuous_id.sub continuous_const).mul cp
    constructor
    · exact intervalIntegral.integral_nonneg interval (fun x hx => mul_nonneg (sub_nonneg.mpr hx.1) (cn x))
    · rw [←mass t ht]
      apply intervalIntegral.integral_mono_on interval (ci.intervalIntegrable _ _) (cp.intervalIntegrable _ _)
      intro x hx
      exact mul_le_of_le_one_left (cn x) (by linarith [hx.2])
  obtain ⟨c,hc,minimum⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr interval) hw.1.continuous.continuousOn
  have pos := hw.2.2.1 c
  have inc (t : ℝ) (ht : 0<t) : HasDerivAt moment (∫ x in a..a+1, w x*p t x) t := by
    have h := hw.2.2.2 t ht.le a (a+1) (fun x => x-a) (contDiff_id.sub contDiff_const)
    have h' := h.hasDerivAt (Ici_mem_nhds ht)
    simpa only [sub_self,zero_mul,zero_sub,rightvan t ht.le,mul_zero,neg_zero,zero_add,
      deriv_sub_const,deriv_id'',one_mul] using h'
  have low (t : ℝ) (ht : 0<t) : w c≤∫ x in a..a+1, w x*p t x := by
    have cp := (hp t ht.le).1
    calc w c = ∫ x in a..a+1, w c*p t x := by rw [intervalIntegral.integral_const_mul,mass t ht.le,mul_one]
         _ ≤ _ := by
           apply intervalIntegral.integral_mono_on interval ((continuous_const.mul cp).intervalIntegrable _ _)
             ((hw.1.continuous.mul cp).intervalIntegrable _ _)
           intro x hx; exact mul_le_mul_of_nonneg_right (minimum hx) ((hp t ht.le).2.2.1 x)
  let T := 1+2/(w c)
  have hT : 1<T := by dsimp [T]; linarith [div_pos (by norm_num : (0:ℝ)<2) pos]
  obtain ⟨s,hs,der⟩ := exists_deriv_eq_slope moment hT
    (fun t ht => (inc t (by linarith [ht.1] : 0<t)).continuousAt.continuousWithinAt)
    (fun t ht => (inc t (by linarith [ht.1] : 0<t)).differentiableAt.differentiableWithinAt)
  have st : 0<s := by linarith [hs.1]
  rw [(inc s st).deriv] at der
  have cmp := (le_div_iff₀ (show 0<T-1 by linarith)).mp ((low s st).trans der.le)
  have duration : w c*(T-1)=2 := by dsimp [T]; field_simp; ring
  linarith [(bound T (by linarith)).2,(bound 1 (by norm_num)).1]

private theorem rigidity {p w v} (hp : Density p) (hw : Transports p w) (hv : Transports p v)
    (different : v ≠ w) : Stationary p := by
  let g := fun x => v x-w x
  have never (x : ℝ) : g x ≠ 0 := by
    intro z
    apply different
    funext y
    obtain ⟨t,ht,positive⟩ := positive_time hp hw y
    have e := flux hw hv t ht x y
    change g x*p t x=g y*p t y at e
    rw [z,zero_mul] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right positive.ne')
  let C := fun t => g 0*p t 0
  have shape (t : ℝ) (ht : 0≤t) (x : ℝ) : g x*p t x=C t := flux hw hv t ht x 0
  have non : C 0≠0 := by
    intro z
    have zz : p 0=fun _ => 0 := by
      funext x; exact (mul_eq_zero.mp ((shape 0 le_rfl x).trans z)).resolve_left (never x)
    have mass := (hp 0 le_rfl).2.2.2
    simp [zz] at mass
  intro t ht
  have eqn (x : ℝ) : C 0*p t x = C t*p 0 x := by
    apply mul_left_cancel₀ (never x)
    rw [←shape 0 le_rfl x,←shape t ht x]; ring
  have eqC : C 0=C t := by
    have e : (∫ x in (0:ℝ)..1, C 0*p t x) = ∫ x in (0:ℝ)..1, C t*p 0 x :=
      intervalIntegral.integral_congr (fun x _ => eqn x)
    simpa only [intervalIntegral.integral_const_mul,(hp t ht).2.2.2,(hp 0 le_rfl).2.2.2,mul_one] using e
  funext x
  have e := eqn x
  rw [←eqC] at e; exact mul_left_cancel₀ non e

private theorem second_speed {p w} (hw : Transports p w) (hs : Stationary p) :
    Transports p (fun x => 2*w x) := by
  refine ⟨contDiff_const.mul hw.1,fun x => by dsimp; rw [hw.2.1 x],fun x => mul_pos (by norm_num) (hw.2.2.1 x),?_⟩
  intro t ht a b φ hφ
  let m := fun s => ∫ x in a..b, φ x*p s x
  have same : (Ici (0:ℝ)).EqOn m (fun _ => m 0) := by intro s h; dsimp only [m]; rw [hs s h]
  have zero : HasDerivWithinAt m 0 (Ici 0) t :=
    (hasDerivWithinAt_const t _ (m 0)).congr same (same ht)
  have old := diff_unique ht (hw.2.2.2 t ht a b φ hφ) zero
  have scaled : (∫ x in a..b, deriv φ x*(2*w x)*p t x)=2*(∫ x in a..b, deriv φ x*w x*p t x) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; dsimp; ring
  rw [scaled]
  have val : φ a*(2*w a)*p t a-φ b*(2*w b)*p t b+2*(∫ x in a..b, deriv φ x*w x*p t x)=0 := by linarith only [old]
  rw [val]
  exact zero

end OMA.CircleRecovery

open OMA.S_mo_228975 OMA.CircleRecovery

theorem OMA.solution : type_of% @OMA.S_mo_228975.main := by
  intro p w hp hw
  constructor
  · intro unique hs
    have e := congrFun (unique _ (second_speed hw hs)) 0
    have pos := hw.2.2.1 0
    change 2*w 0=w 0 at e; linarith
  · intro hs v hv
    by_contra different
    exact hs (rigidity hp hw hv different)
