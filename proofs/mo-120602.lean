import OMAStatements.S_mo_120602
import Mathlib.Order.FixedPoints

namespace OMA.BetheRates
open OMA.S_mo_120602 Set Filter
open scoped Topology

private theorem factor_gap {a v z V Z e : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hvV : v ≤ V) (hV : V ≤ 1) (hz : 0 ≤ z) (hzZ : z ≤ Z) (hZ : Z ≤ 1)
    (hve : V-v ≤ e) (hze : Z-z ≤ e) :
    0 ≤ factor a V Z - factor a v z ∧
      factor a V Z - factor a v z ≤ (a+2*a^2)*e := by
  let d := 1+a*(1-v)*(1-z)
  let D := 1+a*(1-V)*(1-Z)
  have hD : 1 ≤ D := by dsimp [D]; nlinarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hV)) (sub_nonneg.mpr hZ)]
  have hdiff : d-D = a*((V-v)*(1-z)+(1-V)*(Z-z)) := by dsimp [d,D];ring
  have hDd : D ≤ d := by
    rw [← sub_nonneg,hdiff]
    exact mul_nonneg ha (add_nonneg (mul_nonneg (sub_nonneg.mpr hvV) (sub_nonneg.mpr (hzZ.trans hZ)))
      (mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hzZ)))
  have hd : 1 ≤ d := hD.trans hDd
  have hsmall : d-D ≤ 2*a*e := by
    rw [hdiff]
    have h₁ : (V-v)*(1-z) ≤ e := (mul_le_of_le_one_right (sub_nonneg.mpr hvV) (by linarith)).trans hve
    have h₂ : (1-V)*(Z-z) ≤ e := (mul_le_of_le_one_left (sub_nonneg.mpr hzZ) (by linarith)).trans hze
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha]
  have hd₀ : 0 < d := by linarith
  have hD₀ : 0 < D := by linarith
  have hsplit : factor a V Z - factor a v z =
      a*(Z-z)/D + (a*z*(d-D))/(d*D) := by
    change (1+a*Z/D) - (1+a*z/d) = _
    field_simp; ring
  rw [hsplit]
  have hn : 0 ≤ a*z*(d-D) := mul_nonneg (mul_nonneg ha hz) (sub_nonneg.mpr hDd)
  have hprod : 1 ≤ d*D := one_le_mul_of_one_le_of_one_le hd hD
  constructor
  · exact add_nonneg (div_nonneg (mul_nonneg ha (sub_nonneg.mpr hzZ)) hD₀.le) (div_nonneg hn (mul_nonneg hd₀.le hD₀.le))
  · have h₁ := div_le_self (mul_nonneg ha (sub_nonneg.mpr hzZ)) hD
    have h₂ := div_le_self hn hprod
    have h₃ : a*z*(d-D) ≤ a*(d-D) := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha (hzZ.trans hZ)) (sub_nonneg.mpr hDd)
    nlinarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hze ha,mul_le_mul_of_nonneg_left hsmall ha]

private theorem log_gap {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ b-a := by
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb₀ : 0 < b := ha₀.trans_le hab
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log ha₀ hab)
  · rw [← Real.log_div hb₀.ne' ha₀.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
    have h₂ := div_le_self (sub_nonneg.mpr hab) ha
    have h₃ : b/a-1 = (b-a)/a := by field_simp
    linarith

private theorem sigmoid_gap {x y : ℝ} (h : x ≤ y) :
    0 ≤ Real.sigmoid y - Real.sigmoid x ∧ Real.sigmoid y-Real.sigmoid x ≤ (y-x)/4 := by
  have hx := Real.sigmoid_strictMono.monotone h
  refine ⟨sub_nonneg.mpr hx,?_⟩
  have hb (s : ℝ) : ‖Real.sigmoid s * (1-Real.sigmoid s)‖ ≤ (1/4 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.sigmoid_pos _).le
      (sub_nonneg.mpr (Real.sigmoid_lt_one _).le))]
    nlinarith [sq_nonneg (Real.sigmoid s-1/2)]
  have g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (Real.hasDerivAt_sigmoid s).hasDerivWithinAt)
    (fun s _ => hb s) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hx), div_eq_mul_inv, mul_comm] using g

private theorem a_nonneg (w : ℝ) : 0 ≤ strength w :=
  sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))

private theorem fac_one {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 ≤ factor a v z := by
  unfold factor
  have hd := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hv)) (sub_nonneg.mpr hz')
  linarith [div_nonneg (mul_nonneg ha hz) (show 0 ≤ 1+a*(1-v)*(1-z) by linarith)]

private noncomputable abbrev fac {n} (w : Fin n → Fin n → ℝ) (c : Site n) (u : State n) (j : Fin n) :=
  factor (strength (w c.1 j)) (u (c.1,!c.2)) (u (neighbor w c j))

private theorem fac_ge {n} {u : State n} (hu : u ∈ box n) (w : Fin n → Fin n → ℝ)
    (c : Site n) (j : Fin n) : 1 ≤ fac w c u j :=
  fac_one (a_nonneg _) (hu.2 _) (hu.1 _) (hu.2 _)

private theorem rewrite_step {n} {u : State n} (hu : u ∈ box n) (w : Fin n → Fin n → ℝ)
    (θ : Fin n → ℝ) (c : Site n) :
    step w θ u c = Real.sigmoid (bias w θ c + ∑ j, Real.log (fac w c u j)) := by
  have hp (j : Fin n) : 0 < fac w c u j := zero_lt_one.trans_le (fac_ge hu w c j)
  rw [← Real.log_prod (fun j _ => (hp j).ne'),Real.sigmoid_def,neg_add,Real.exp_add,
    Real.exp_neg (Real.log (∏ j, fac w c u j)),Real.exp_log (Finset.prod_pos (fun j _ => hp j))]
  simp only [step,div_eq_mul_inv,fac]

private theorem step_box {n} {u : State n} (hu : u ∈ box n) (w : Fin n → Fin n → ℝ)
    (θ : Fin n → ℝ) : step w θ u ∈ box n := by
  constructor <;> intro i <;> rw [rewrite_step hu]
  · exact (Real.sigmoid_pos _).le
  · exact (Real.sigmoid_lt_one _).le

private theorem step_gap {n} {u U : State n} (hu : u ∈ box n) (hU : U ∈ box n) (h : u ≤ U)
    (e : ℝ) (herr : ∀ c, U c - u c ≤ e) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (c : Site n) :
    0 ≤ step w θ U c - step w θ u c ∧ step w θ U c - step w θ u c ≤ rowSlope w c.1 * e := by
  have gap (j : Fin n) := factor_gap (a_nonneg (w c.1 j)) (hu.1 (c.1,!c.2))
    (h _) (hU.2 _) (hu.1 (neighbor w c j)) (h _) (hU.2 _) (herr _) (herr _)
  have gl (j : Fin n) := log_gap (fac_ge hu w c j) (sub_nonneg.mp (gap j).1)
  have order : (∑ j, Real.log (fac w c u j)) ≤ ∑ j, Real.log (fac w c U j) :=
    Finset.sum_le_sum fun j _ => sub_nonneg.mp (gl j).1
  have sl := sigmoid_gap (show bias w θ c + (∑ j, Real.log (fac w c u j)) ≤
      bias w θ c + ∑ j, Real.log (fac w c U j) by linarith only [order])
  rw [rewrite_step hU,rewrite_step hu]
  refine ⟨sl.1,sl.2.trans ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin n) _ => (gl j).2.trans (gap j).2)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hh
  unfold rowSlope
  linarith

private theorem step_mono {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    MonotoneOn (step w θ) (box n) := by
  intro u hu U hU h c
  exact sub_nonneg.mp ((step_gap hu hU h 1 (fun j => by
    have h₁ : U j ≤ 1 := hU.2 j
    have h₂ : 0 ≤ u j := hu.1 j
    linarith) w θ c).1)

private theorem step_cont {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  intro u hu
  apply continuousWithinAt_pi.mpr
  intro c
  have H (j : Fin n) : ContinuousWithinAt (fun U : State n => fac w c U j) (box n) u := by
    have h₁ : u (c.1,!c.2) ≤ 1 := hu.2 _
    have h₂ : u (neighbor w c j) ≤ 1 := hu.2 _
    have h₃ := mul_nonneg (mul_nonneg (a_nonneg (w c.1 j)) (sub_nonneg.mpr h₁)) (sub_nonneg.mpr h₂)
    have hd : 1+strength (w c.1 j)*(1-u (c.1,!c.2))*(1-u (neighbor w c j)) ≠ 0 := by linarith
    unfold fac factor
    fun_prop (disch := assumption)
  have hlog (j : Fin n) := (H j).log (ne_of_gt (zero_lt_one.trans_le (fac_ge hu w c j)))
  have hc : ContinuousWithinAt (fun v : State n => Real.sigmoid (bias w θ c + ∑ j, Real.log (fac w c v j))) (box n) u := by
    apply continuous_sigmoid.continuousAt.comp_continuousWithinAt
    have hsum (s : Finset (Fin n)) : ContinuousWithinAt
        (fun v : State n => ∑ j ∈ s, Real.log (fac w c v j)) (box n) u := by
      induction s using Finset.induction_on with
      | empty => simp [continuousWithinAt_const]
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hlog i).add ih
    exact continuousWithinAt_const.add (hsum Finset.univ)
  exact hc.congr_of_mem (fun v hv => rewrite_step hv w θ c) hu

private theorem least_fixed {n} (F : State n → State n) (hm : MonotoneOn F (box n))
    (hb : MapsTo F (box n) (box n)) :
    ∃ p ∈ box n, F p = p ∧ ∀ v ∈ box n, F v = v → p ≤ v := by
  let B := Site n → Set.Icc (0:ℝ) 1
  let v := fun (x : B) (i : Site n) => (x i : ℝ)
  have hv (x : B) : v x ∈ box n := ⟨fun i => (x i).2.1, fun i => (x i).2.2⟩
  let H : B →o B := {
    toFun := fun x i => ⟨F (v x) i,(hb (hv x)).1 i,(hb (hv x)).2 i⟩
    monotone' := fun x y h i => hm (hv x) (hv y) (fun j => h j) i }
  refine ⟨v H.lfp,hv _,?_,?_⟩
  · exact congrArg v H.map_lfp
  · intro y hy hfix
    let yy : B := fun i => ⟨y i,hy.1 i,hy.2 i⟩
    have he : H yy = yy := by
      funext i
      apply Subtype.ext
      exact congrFun hfix i
    exact fun i => H.lfp_le_fixed he i

private def far {n} (F : State n → State n) (ε : ℝ) (z : State n) :=
  ∀ p ∈ box n, F p = p → ∃ i, ε ≤ p i-z i

private theorem exists_certificate {n} (F : State n → State n) (hc : ContinuousOn F (box n))
    (ε : ℝ) (he : 0 < ε) : ∃ κ > 0, certificate F ε κ := by
  let B := {z // z ∈ box n}
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (box n))
  have hfc : Continuous (fun z : B => F z.val) := hc.domRestrict
  have ev (i : Site n) : Continuous (fun z : B => z.val i) := (continuous_apply i).comp continuous_subtype_val
  have fe (i : Site n) : Continuous (fun z : B => F z.val i) := (continuous_apply i).comp hfc
  let gain := fun z : B => ∑ i, (F z.val i-z.val i)
  have cg : Continuous gain := continuous_finsetSum _ fun i _ => (fe i).sub (ev i)
  let A : Set B := {z | z.val ≤ F z.val ∧ far F ε z.val}
  have cA : IsClosed A := by
    change IsClosed {z : B | (∀ i, z.val i ≤ F z.val i) ∧
      ∀ p ∈ box n, F p = p → ∃ i, ε ≤ p i-z.val i}
    simp only [ofPred_and,ofPred_forall,ofPred_exists]
    exact (isClosed_iInter fun i => isClosed_le (ev i) (fe i)).inter
      (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_const.sub (ev i)))
  by_cases hn : A.Nonempty
  · obtain ⟨a,ha,hmin⟩ := cA.isCompact.exists_isMinOn hn cg.continuousOn
    have hp (i : Site n) : 0 ≤ F a.val i-a.val i := sub_nonneg.mpr (ha.1 i)
    have gpos : 0 < gain a := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) ?_
      intro hz
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => hp i).mp hz.symm
      have hf : F a.val = a.val := funext fun i => sub_eq_zero.mp (hall i (Finset.mem_univ _))
      obtain ⟨i,hi⟩ := ha.2 a.val a.property hf
      linarith
    refine ⟨gain a,gpos,?_⟩
    intro z hz hle hfar
    exact hmin (show (⟨z,hz⟩ : B) ∈ A from ⟨hle,hfar⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro z hz hle hfar
    exact (hn ⟨⟨z,hz⟩,hle,hfar⟩).elim

private def visit {n} (F : State n → State n) (v : State n) (i : Fin n) : State n :=
  fun c => if c.1=i then F v c else v c

private theorem partial_round {n} (F : State n → State n) (hb : MapsTo F (box n) (box n))
    (hm : MonotoneOn F (box n)) {p : State n} (hp : p ∈ box n) (hfp : F p = p)
    (l : List (Fin n)) (v : State n) (hv : v ∈ box n) (hvf : v ≤ F v) (hvp : v ≤ p) :
    let y := l.foldl (visit F) v
    y ∈ box n ∧ y ≤ F y ∧ v ≤ y ∧ y ≤ p ∧
      ∀ i ∈ l, ∀ b, F v (i,b) ≤ y (i,b) := by
  induction l generalizing v with
  | nil => exact ⟨hv,hvf,le_rfl,hvp,by simp⟩
  | cons a l ih =>
    let V := visit F v a
    have h₁ : v ≤ V := by
      intro c
      by_cases h : c.1=a <;> simp [V,visit,h,hvf c]
    have h₂ : V ≤ F v := by
      intro c
      by_cases h : c.1=a <;> simp [V,visit,h,hvf c]
    have hV : V ∈ box n := ⟨hv.1.trans h₁,h₂.trans (hb hv).2⟩
    have hVf : V ≤ F V := h₂.trans (hm hv hV h₁)
    have hVp : V ≤ p := (h₂.trans (hm hv hp hvp)).trans hfp.le
    obtain ⟨hy,hyf,hVy,hyp,hprev⟩ := ih V hV hVf hVp
    refine ⟨hy,hyf,h₁.trans hVy,hyp,?_⟩
    intro i hi b
    rcases List.mem_cons.mp hi with rfl|hi
    · simpa [V,visit] using hVy (i,b)
    · exact (hm hv hV h₁ (i,b)).trans (hprev i hi b)

private theorem full_round {n} (F : State n → State n) (hb : MapsTo F (box n) (box n))
    (hm : MonotoneOn F (box n)) {p v : State n} (hp : p ∈ box n) (hfp : F p = p)
    (hv : v ∈ box n) (hvf : v ≤ F v) (hvp : v ≤ p) :
    sweep F v ∈ box n ∧ sweep F v ≤ F (sweep F v) ∧ F v ≤ sweep F v ∧ sweep F v ≤ p := by
  obtain ⟨hy,hyf,_,hyp,all⟩ := partial_round F hb hm hp hfp (List.finRange n) v hv hvf hvp
  refine ⟨hy,hyf,?_,hyp⟩
  rintro ⟨i,b⟩
  exact all i (List.mem_finRange i) b

private theorem iter_bounds {n} (F : State n → State n) (hb : MapsTo F (box n) (box n))
    (hm : MonotoneOn F (box n)) {p : State n} (hp : p ∈ box n) (fp : F p=p) (k : ℕ) :
    let z := (sweep F)^[k] 0
    z ∈ box n ∧ z ≤ F z ∧ z ≤ p ∧ F z ≤ sweep F z := by
  have hz (j : ℕ) : (sweep F)^[j] 0 ∈ box n ∧
      (sweep F)^[j] 0 ≤ F ((sweep F)^[j] 0) ∧ (sweep F)^[j] 0 ≤ p := by
    induction j with
    | zero =>
      have h0 : (0 : State n) ∈ box n := ⟨le_rfl,by intro i; exact zero_le_one⟩
      exact ⟨h0,(hb h0).1,hp.1⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h := full_round F hb hm hp fp ih.1 ih.2.1 ih.2.2
      exact ⟨h.1,h.2.1,h.2.2.2⟩
  have h := hz k
  exact ⟨h.1,h.2.1,h.2.2,(full_round F hb hm hp fp h.1 h.2.1 h.2.2).2.2.1⟩

private theorem finite_time {n} (F : State n → State n) (hb : MapsTo F (box n) (box n))
    (hm : MonotoneOn F (box n)) {p : State n} (hp : p ∈ box n) (fp : F p = p)
    (least : ∀ v ∈ box n, F v=v → p ≤ v) {ε κ : ℝ} (hc : certificate F ε κ) (k : ℕ)
    (hk : 2*(n:ℝ) < (k:ℝ)*κ) (i : Site n) :
    p i - (sweep F)^[k] 0 i < ε := by
  let z := fun j : ℕ => (sweep F)^[j] (0 : State n)
  have hbds (j : ℕ) := iter_bounds F hb hm hp fp j
  have next (j : ℕ) : F (z j) ≤ z (j+1) := by
    simpa only [z,Function.iterate_succ_apply'] using (hbds j).2.2.2
  have inc : Monotone z := monotone_nat_of_le_succ fun j => (hbds j).2.1.trans (next j)
  by_contra! hbad
  have gain (j : ℕ) (hj : j ≤ k) : κ ≤ (∑ c, z (j+1) c) - ∑ c, z j c := by
    have hcj := hc (z j) (hbds j).1 (hbds j).2.1 (by
      intro v hv hfv
      exact ⟨i,by have h₁ := least v hv hfv i; have h₂ := inc hj i; change ε ≤ p i-z k i at hbad; linarith⟩)
    rw [← Finset.sum_sub_distrib]
    exact hcj.trans (Finset.sum_le_sum fun c _ => sub_le_sub_right (next j c) _)
  have total (j : ℕ) (hj : j ≤ k) : (j:ℝ)*κ ≤ ∑ c, z j c := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have h₁ := ih hj'
      have h₂ := gain j hj'
      push_cast
      linarith
  have ht := total k le_rfl
  have hmax := Finset.sum_le_sum (s := Finset.univ) (fun (c : Site n) _ =>
    show z k c ≤ 1 from (hbds k).1.2 c)
  exact (not_le_of_gt hk) (ht.trans (by simpa [Site,Fintype.card_prod,mul_comm] using hmax))

theorem result : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  let F := step w θ
  have hb : MapsTo F (box n) (box n) := fun _ hu => step_box hu w θ
  have hm := step_mono w θ
  obtain ⟨p,hp,fp,least⟩ := least_fixed F hm hb
  have hiter (j : ℕ) := iter_bounds F hb hm hp fp j
  refine ⟨p,hp,fp,least,fun j => (hiter j).2.2.1,
    exists_certificate F (step_cont w θ),?_,?_⟩
  · intro ε κ _ _ cert k hk i
    exact finite_time F hb hm hp fp least cert k hk i
  · intro q hq _ hrows k
    induction k with
    | zero => intro i; simpa using hp.2 i
    | succ k ih =>
      intro i
      let z := (sweep F)^[k] (0 : State n)
      have hgap := (step_gap (hiter k).1 hp (hiter k).2.2.1 (q^k) ih w θ i).2
      have hnext := (hiter k).2.2.2 i
      change F p i - F z i ≤ rowSlope w i.1*q^k at hgap
      rw [fp] at hgap
      rw [Function.iterate_succ_apply']
      calc
        p i - sweep F z i ≤ p i-F z i := sub_le_sub_left hnext _
        _ ≤ rowSlope w i.1*q^k := hgap
        _ ≤ q*q^k := mul_le_mul_of_nonneg_right (hrows _) (pow_nonneg hq _)
        _ = _ := (pow_succ' q k).symm

end OMA.BetheRates

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := OMA.BetheRates.result
