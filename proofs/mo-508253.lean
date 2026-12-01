import OMAStatements.S_mo_508253

namespace OMA.DegenerateEigen
open OMA.S_mo_508253 Set Real Filter
open scoped ContDiff Topology

private noncomputable def B := Module.Basis.singleton Unit ℝ
private def rho (x : ℝ) := x*(x-1)
private def diff (x : ℝ) := x^2
private def zeroDrift (_ : ℝ) : ℝ := 0

private theorem domain : {x | rho x < 0} = Ioo 0 1 := by
  ext x
  simp only [mem_ofPred_eq, rho, mul_neg_iff, mem_Ioo]
  constructor
  · rintro (⟨h,k⟩ | ⟨h,k⟩) <;> constructor <;> linarith
  · rintro ⟨h,k⟩
    exact Or.inl ⟨h, by linarith⟩

private theorem regular {x : ℝ} (hx : rho x = 0) : fderiv ℝ rho x ≠ 0 := by
  have hd : HasDerivAt rho (x+(x-1)) x := by
    unfold rho
    simpa [Pi.mul_def,add_comm] using (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
  intro h
  have hz := congrArg (fun F : ℝ →L[ℝ] ℝ => F 1) h
  simp [hd.deriv] at hz
  rcases mul_eq_zero.mp hx with h|h <;> linarith

private theorem diffusion_holder : Holder (1/2) (Icc 0 1) diff := by
  refine ⟨2, by norm_num, fun x hx y hy => ?_⟩
  have hb : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  have hr : |x-y| ≤ |x-y|^(1/2 : ℝ) := by
    by_cases hxy : x=y
    · subst y; norm_num
    calc |x-y| = |x-y|^(1:ℝ) := (rpow_one _).symm
         _ ≤ _ := rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hxy)) hb (by norm_num)
  rw [Real.dist_eq]
  unfold diff
  rw [show x^2-y^2=(x-y)*(x+y) by ring, abs_mul, abs_of_nonneg (by linarith [hx.1,hy.1] : 0≤x+y)]
  nlinarith [abs_nonneg (x-y), mul_nonneg (abs_nonneg (x-y)) (show 0≤2-(x+y) by linarith [hx.2,hy.2])]

private theorem op_one (a b u : ℝ → ℝ) (x : ℝ) :
    op B (fun _ _ => a) (fun _ => b) u x =
      -(a x * deriv (deriv u) x) + b x * deriv u x := by
  have h (f : ℝ → ℝ) (i : Unit) : pd B f i = deriv f := by
    funext y
    simp [pd,B,Module.Basis.singleton_apply]
  simp [op,h]

private noncomputable def profile (k x : ℝ) := x^k-x^(1-k)

private theorem power_jet (k : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun y : ℝ => y^k) (k*x^(k-1)) x ∧
    HasDerivAt (fun y : ℝ => k*y^(k-1)) (k*(k-1)*x^((k-1)-1)) x := by
  constructor
  · simpa using (hasDerivAt_id x).rpow_const (p := k) (Or.inl hx.ne')
  · simpa [mul_assoc] using ((hasDerivAt_id x).rpow_const (p := k-1) (Or.inl hx.ne')).const_mul k

theorem continuum_profiles {k : ℝ} (hk : 0<k) (hk' : k<1/2) :
    PositivePair (Ioo 0 1) (op B (fun _ _ => diff) (fun _ => zeroDrift)) (k*(1-k)) (profile k) := by
  have hk1 : 0<1-k := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ((contDiffAt_rpow_const_of_ne hx.1.ne').sub (contDiffAt_rpow_const_of_ne hx.1.ne')).contDiffWithinAt
  · exact ((continuous_rpow_const hk.le).sub (continuous_rpow_const hk1.le)).continuousOn
  · rw [frontier_Ioo (by norm_num : (0:ℝ)<1)]
    intro x hx
    rcases hx with rfl|hx
    · simp [profile, zero_rpow hk.ne', zero_rpow hk1.ne']
    · have h : x=1 := hx
      subst x
      simp [profile]
  · intro x hx
    refine ⟨sub_pos.mpr (rpow_lt_rpow_of_exponent_gt hx.1 hx.2 (by linarith)), ?_⟩
    rw [op_one]
    have hder : deriv (profile k) =ᶠ[𝓝 x] (fun y => k*y^(k-1)-(1-k)*y^((1-k)-1)) := by
      filter_upwards [lt_mem_nhds hx.1] with y hy
      exact ((power_jet k hy).1.sub (power_jet (1-k) hy).1).deriv
    have hd₂ := ((power_jet k hx.1).2.sub (power_jet (1-k) hx.1).2).deriv
    simp only [Pi.sub_def] at hd₂
    rw [hder.deriv_eq, hd₂]
    simp only [diff,zeroDrift,zero_mul,add_zero,profile,rpow_sub_one hx.1.ne']
    field_simp [hx.1.ne']
    ring

private theorem no_pulse {v : ℝ → ℝ} (hpos : ∀ t, 0<v t)
    (ht : Tendsto v atTop (𝓝 0)) (hb : Tendsto v atBot (𝓝 0))
    (hshape : ConvexOn ℝ univ v ∨ ConcaveOn ℝ univ v) : False := by
  rcases hshape with h|h
  · have hi (t : ℝ) : v 0 ≤ (1/2)*v (-t)+(1/2)*v t := by
      have hm := h.2 (mem_univ (-t)) (mem_univ t)
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      simpa only [smul_eq_mul, show (1/2:ℝ)*(-t)+(1/2)*t=0 by ring] using hm
    have ht' := ((hb.comp tendsto_neg_atTop_atBot).const_mul (1/2)).add (ht.const_mul (1/2))
    have hn := le_of_tendsto_of_tendsto' tendsto_const_nhds ht' hi
    linarith [hpos 0]
  · have hi (t : ℝ) : (1/2)*v 0 ≤ v t := by
      have hm := h.2 (mem_univ (0:ℝ)) (mem_univ (2*t))
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      simp only [smul_eq_mul, show (1/2:ℝ)*0+(1/2)*(2*t)=t by ring] at hm
      linarith [hpos (2*t)]
    have hn := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hi
    linarith [hpos 0]

private def speed (x : ℝ) := x*(1-x)
private def drift (x : ℝ) := -(speed x*(1-2*x))

theorem no_positive_pair (eig : ℝ) (u : ℝ → ℝ) :
    ¬PositivePair (Ioo 0 1) (op B (fun _ _ x => (speed x)^2) (fun _ => drift)) eig u := by
  rintro ⟨hs,hc,hb,hp⟩
  let v : ℝ → ℝ := u ∘ sigmoid
  have hx (s : ℝ) : sigmoid s ∈ Ioo (0:ℝ) 1 := ⟨sigmoid_pos s,sigmoid_lt_one s⟩
  have hjet (s : ℝ) : ContDiffAt ℝ 2 u (sigmoid s) :=
    (hs _ (hx s)).contDiffAt (isOpen_Ioo.mem_nhds (hx s))
  have hvpos (s : ℝ) : 0 < v s := (hp _ (hx s)).1
  have hsig (s : ℝ) : HasDerivAt sigmoid (speed (sigmoid s)) s := hasDerivAt_sigmoid s
  have hv (s : ℝ) : HasDerivAt v (deriv u (sigmoid s)*speed (sigmoid s)) s :=
    ((hjet s).differentiableAt (by norm_num)).hasDerivAt.comp s (hsig s)
  have hvder : deriv v = fun s => deriv u (sigmoid s)*speed (sigmoid s) := funext fun s => (hv s).deriv
  have hspeed (x : ℝ) : HasDerivAt speed (1-2*x) x := by
    unfold speed
    apply ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
    change 1*(1-x)+x*(0-1) = 1-2*x
    ring
  have hv₂ (s : ℝ) : HasDerivAt (deriv v) (-eig*v s) s := by
    have hu₂ := ((hjet s).derivWithin (m := 1) (by norm_num)).differentiableAt
    have hu : DifferentiableAt ℝ (deriv u) (sigmoid s) := hu₂ (by norm_num)
    have hz := (hu.hasDerivAt.comp s (hsig s)).mul ((hspeed _).comp s (hsig s))
    have he := (hp _ (hx s)).2
    rw [op_one] at he
    rw [hvder]
    apply hz.congr_deriv
    change deriv (deriv u) (sigmoid s)*speed (sigmoid s)*speed (sigmoid s) +
      deriv u (sigmoid s)*((1-2*sigmoid s)*speed (sigmoid s)) = -eig*u (sigmoid s)
    unfold drift at he
    linarith only [he]
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hc
  rw [frontier_Ioo (by norm_num : (0:ℝ) < 1)] at hb
  have hend₀ : u 0 = 0 := hb (by simp)
  have hend₁ : u 1 = 0 := hb (by simp)
  have hm : ∀ s : ℝ, sigmoid s ∈ Icc (0:ℝ) 1 := fun s => ⟨(hx s).1.le,(hx s).2.le⟩
  have ht : Tendsto v atTop (𝓝 0) := by
    rw [← hend₁]
    exact (hc 1 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_sigmoid_atTop,Eventually.of_forall hm⟩)
  have hl : Tendsto v atBot (𝓝 0) := by
    rw [← hend₀]
    exact (hc 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_sigmoid_atBot,Eventually.of_forall hm⟩)
  apply no_pulse hvpos ht hl
  rcases le_total eig 0 with hk|hk
  · left
    apply convexOn_univ_of_deriv2_nonneg (fun s => (hv s).differentiableAt) (fun s => (hv₂ s).differentiableAt)
    intro s
    change 0 ≤ deriv (deriv v) s
    rw [(hv₂ s).deriv]
    exact mul_nonneg (neg_nonneg.mpr hk) (hvpos s).le
  · right
    apply concaveOn_univ_of_deriv2_nonpos (fun s => (hv s).differentiableAt) (fun s => (hv₂ s).differentiableAt)
    intro s
    change deriv (deriv v) s ≤ 0
    rw [(hv₂ s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (hvpos s).le

theorem smooth_model_without_pair :
    ContDiff ℝ ∞ (fun x : ℝ => (speed x)^2) ∧ ContDiff ℝ ∞ drift ∧
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < (speed x)^2) ∧
    ∀ eig u, ¬PositivePair (Ioo 0 1)
      (op B (fun _ _ x => (speed x)^2) (fun _ => drift)) eig u := by
  refine ⟨by unfold speed; fun_prop, by unfold drift speed; fun_prop, ?_, no_positive_pair⟩
  intro x hx
  exact sq_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))

end OMA.DegenerateEigen

open OMA.S_mo_508253 OMA.DegenerateEigen Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro general
  have claim := general ℝ Unit B rho (by unfold rho; fun_prop) (fun _ h => regular h)
  rw [domain] at claim
  have hc : closure (Ioo (0:ℝ) 1) = Icc 0 1 := closure_Ioo (by norm_num)
  obtain ⟨eig,u,_,hunique⟩ := claim (isConnected_Ioo (by norm_num)) (Metric.isBounded_Ioo _ _)
    (1/2) (fun _ _ => diff) (fun _ => zeroDrift) (by norm_num) (by norm_num)
    (fun _ _ => hc ▸ diffusion_holder)
    (fun _ => ⟨0, by norm_num, by intros; simp [zeroDrift]⟩)
    (by intros; rfl) (by
      intro x hx ξ hξ
      have hn : ξ () ≠ 0 := by
        intro h
        apply hξ
        funext i
        cases i
        exact h
      simp [diff]
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero hx.1.ne' hn)])
  have h₁ := (hunique _ _ (continuum_profiles (k:=1/4) (by norm_num) (by norm_num))).1
  have h₂ := (hunique _ _ (continuum_profiles (k:=1/3) (by norm_num) (by norm_num))).1
  linarith
