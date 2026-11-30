import OMAStatements.S_mo_397714

/-! A smooth counterexample on the Euclidean interval [0, π] for MathOverflow 397714. -/

namespace OMA.SemilinearInterval

open Real
open scoped ContDiff

private noncomputable def u (x : ℝ) := π + 2*arctan (sin x)
private noncomputable def A (x : ℝ) := (1+2*cos x^2/(1+sin x^2))/u x
private theorem hu (x : ℝ) : 0<u x := by
  unfold u; linarith [neg_pi_div_two_lt_arctan (sin x)]

private theorem uden (x : ℝ) : 0 < 1 + sin x^2 := by positivity

private theorem smoothU : ContDiff ℝ ∞ u := by
  exact contDiff_const.add (contDiff_const.mul contDiff_sin.arctan)
private theorem smoothA : ContDiff ℝ ∞ A := by
  unfold A
  exact (contDiff_const.add ((contDiff_const.mul (contDiff_cos.pow 2)).div
    (contDiff_const.add (contDiff_sin.pow 2)) fun x => (uden x).ne')).div smoothU fun x => (hu x).ne'

private lemma trig (s : ℝ) : sin (π+2*arctan s) = -2*s/(1+s^2) := by
  rw [sin_add,sin_pi,cos_pi,sin_two_mul,sin_arctan,cos_arctan]
  have pos : 0 < 1+s^2 := by positivity
  have sq := Real.sq_sqrt pos.le
  field_simp [Real.sqrt_ne_zero'.mpr pos,pos.ne']; rw [sq]; ring

private noncomputable def first (x : ℝ) := 2*cos x/(1+sin x^2)
private lemma du (x : ℝ) : HasDerivAt u (first x) x := by
  have h := (((hasDerivAt_arctan (sin x)).comp x (hasDerivAt_sin x)).const_mul 2).const_add π
  apply h.congr_deriv
  unfold first; ring

private lemma ddu (x : ℝ) : deriv (deriv u) x =
    -(2*sin x)/(1+sin x^2) - (4*sin x*cos x^2)/(1+sin x^2)^2 := by
  have hd : deriv u = first := funext fun t => (du t).deriv
  rw [hd]
  have h := ((hasDerivAt_cos x).const_mul 2).div (((hasDerivAt_sin x).pow 2).const_add 1)
    ((uden x).ne')
  change deriv (fun t : ℝ => 2*cos t/(1+sin t^2)) x = _
  rw [show deriv (fun t : ℝ => 2*cos t/(1+sin t^2)) x = _ from h.deriv]
  simp only [Pi.pow_apply] at *
  field_simp [(uden x).ne']; ring

/-- One positive smooth coefficient has two distinct smooth solutions with
boundary values π at both endpoints and zero boundary perturbation. -/
theorem smoothInterval :
    ∃ a u v : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 < a x) ∧
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x, -(deriv (deriv u) x) + a x*u x*sin (u x) = 0) ∧
      (∀ x, -(deriv (deriv v) x) + a x*v x*sin (v x) = 0) ∧
      u 0=π ∧ u π=π ∧ v 0=π ∧ v π=π ∧ u (π/2) ≠ v (π/2) := by
  refine ⟨A,u,fun _ => π,smoothA,?_,smoothU,contDiff_const,?_,?_,?_,?_,rfl,rfl,?_⟩
  · intro x; unfold A; apply div_pos _ (hu x); positivity
  · intro x
    rw [ddu,show sin (u x) = _ from trig (sin x)]
    unfold A
    field_simp [(hu x).ne',(uden x).ne']; ring
  · intro x; simp
  · simp [u]
  · simp [u]
  · simp [u,arctan_one,pi_ne_zero]

end OMA.SemilinearInterval

namespace OMA.SemilinearGeometry

open OMA.S_mo_397714 OMA.SemilinearInterval Set Manifold Real Filter
open scoped ContDiff Topology

private noncomputable def B := Module.Basis.singleton Unit ℝ
private noncomputable def g (_ : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

private theorem matrix_one (x z : ℝ) : metricMatrix B g x z = 1 := by
  ext i j
  cases i; cases j
  simp [metricMatrix,B,g,chartAt_self_eq,Module.Basis.singleton_apply]

private theorem chart_self (x : ℝ) (v : ℝ → ℝ) : inChart (E:=ℝ) x v = v := by
  ext z; simp [inChart,chartAt_self_eq]

private theorem euclidean_laplace (v : ℝ → ℝ) (x : ℝ) :
    laplace B g v x = deriv (deriv v) x := by
  simp only [laplace,matrix_one]
  simp [chartAt_self_eq,chart_self,B,Module.Basis.singleton_apply]

private theorem euclidean_metric : SmoothMetric B g := by
  refine ⟨fun _ v w => ?_,fun _ v hv => ?_,fun x i j => ?_⟩
  · change v*w=w*v; ring
  · change 0<v*v; exact mul_self_pos.mpr hv
  · simp only [matrix_one]; exact contDiffOn_const

private theorem smooth_regular {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (K : Set ℝ) :
    Regular (E:=ℝ) K (1/2) v := by
  intro x _
  have hs : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 v) := hv.iteratedFDeriv_right (by decide)
  obtain ⟨C,s,hs,hL⟩ := hs.contDiffAt.exists_lipschitzOnWith (x:=x)
  let O := interior s ∩ Metric.ball x (1/2)
  refine ⟨O,isOpen_interior.inter Metric.isOpen_ball,?_,?_,?_,C,C.coe_nonneg,?_⟩
  · simpa [O,chartAt_self_eq] using And.intro (mem_interior_iff_mem_nhds.mpr hs)
      (Metric.mem_ball_self (x:=x) (by norm_num : (0:ℝ)<1/2))
  · simp [chartAt_self_eq]
  · rw [chart_self]; exact (hv.of_le (by decide)).contDiffOn
  · rw [chart_self]
    intro y hy z hz
    have d : dist y z ≤ 1 := by
      have := dist_triangle y x z
      have hy' := Metric.mem_ball.mp hy.2
      have hz' := Metric.mem_ball.mp hz.2
      rw [dist_comm z x] at hz'
      linarith
    have lip := hL.dist_le_mul y (interior_subset hy.1) z (interior_subset hz.1)
    rw [dist_eq_norm] at lip
    exact lip.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one dist_nonneg d
      (by norm_num : (1/2:ℝ)≤1)) C.coe_nonneg)

private noncomputable def rho (x : ℝ) := x*(x-π)
private noncomputable def patches (_ : Fin 1) : ℝ × Set ℝ := (0,Icc (-1) (π+1))
private theorem domain : {x | rho x ≤ 0} = Icc 0 π := by
  ext x
  change x*(x-π) ≤ 0 ↔ 0 ≤ x ∧ x ≤ π
  rw [mul_nonpos_iff]
  constructor
  · rintro (⟨hx,hm⟩ | ⟨hx,hm⟩)
    · exact ⟨hx,by linarith⟩
    · linarith [pi_pos]
  · rintro ⟨hx,hm⟩; exact Or.inl ⟨hx,by linarith⟩
private theorem boundary {x : ℝ} (h : rho x=0) : x=0 ∨ x=π :=
  (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
private theorem regular_level {x : ℝ} (h : rho x=0) :
    fderiv ℝ (inChart (E:=ℝ) x rho) (chartAt ℝ x x) ≠ 0 := by
  have hd : HasDerivAt rho ((x-π)+x) x := by
    unfold rho
    simpa [Pi.mul_def] using (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const π)
  rw [chart_self]
  change fderiv ℝ rho x ≠ 0
  intro e
  have raw := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e
  simp [hd.deriv] at raw
  rcases boundary h with rfl | rfl <;> linarith [pi_pos]

private theorem patch_cover : Cover (E:=ℝ) {x | rho x ≤ 0} patches := by
  refine ⟨fun _ => ⟨isCompact_Icc,by simp [chartAt_self_eq]⟩,?_⟩
  rw [domain]
  intro x hx
  refine ⟨0,?_⟩
  change x ∈ interior (Icc (-1:ℝ) (π+1))
  rw [interior_Icc]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem small_zero {ε : ℝ} (hε : 0<ε) :
    Small (E:=ℝ) {x | rho x ≤ 0} patches (1/2) ε (fun _ => 0) := by
  intro i
  simp only [chart_self]
  constructor
  · intro z _
    simp [hε.le]
  · intro y _ z _
    simpa using (mul_nonneg hε.le (Real.rpow_nonneg (dist_nonneg (x:=y) (y:=z)) (1/2:ℝ)))


theorem negative : ¬ (type_of% @OMA.S_mo_397714.main) := by
  intro claim
  obtain ⟨a,u,v,ha,_,hu,hv,eu,ev,u₀,uπ,v₀,vπ,different⟩ := smoothInterval
  have smoothRho : ContDiff ℝ ∞ rho := by unfold rho; fun_prop
  obtain ⟨ε,hε,hall⟩ := claim ℝ ℝ Unit B g rho a euclidean_metric
    smoothRho.contMDiff (fun _ h => regular_level h) (domain ▸ isCompact_Icc) ha.contMDiff
    1 patches patch_cover 1 (1/2) (by norm_num) (by norm_num)
  have mk (w : ℝ → ℝ) (sw : ContDiff ℝ ∞ w)
      (pw : ∀ x, -(deriv (deriv w) x)+a x*w x*sin (w x)=0) (w₀ : w 0=π) (wπ : w π=π) :
      Solves B g rho a 1 (1/2) (fun _ => 0) w := by
    refine ⟨smooth_regular sw _,fun x _ => ?_,fun x h => ?_⟩
    · simpa only [euclidean_laplace] using pw x
    · rcases boundary h with rfl | rfl <;> simp [w₀,wπ]
  obtain ⟨z,_,unique⟩ := hall (fun _ => 0) (smooth_regular contDiff_const _) (small_zero hε)
  have mid : π/2 ∈ {x | rho x ≤ 0} := by rw [domain]; exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  exact different ((unique u (mk u hu eu u₀ uπ) mid).symm.trans (unique v (mk v hv ev v₀ vπ) mid))

end OMA.SemilinearGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397714.main) := OMA.SemilinearGeometry.negative
