import OMAStatements.S_mo_355560

namespace OMA.HeatPairing

open MeasureTheory Set Filter Topology Function
open scoped ContDiff Laplacian

private def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

private noncomputable def h (x : ℝ) : ℝ := (1+x)*bump x
private noncomputable def g (x : ℝ) : ℝ := -deriv (deriv h) x

private lemma smooth_h : ContDiff ℝ ∞ h := (contDiff_const.add contDiff_id).mul bump.contDiff
private lemma smooth_h' : ContDiff ℝ ∞ (deriv h) := smooth_h.deriv' (n:=∞)
private lemma smooth_g : ContDiff ℝ ∞ g := (smooth_h'.deriv' (n:=∞)).neg
private lemma comp_h : HasCompactSupport h := bump.hasCompactSupport.mul_left
private lemma comp_g : HasCompactSupport g := comp_h.deriv.deriv.neg

private lemma h_near : h =ᶠ[𝓝 0] fun x : ℝ => 1+x := by
  filter_upwards [bump.eventuallyEq_one] with x hx
  simp [h,show bump x = 1 from hx]

private lemma space_pos : 0 < ∫ x : ℝ, h x^3*g x := by
  let v := fun x : ℝ => 3*h x^2*deriv h x
  have dh (x : ℝ) : HasDerivAt h (deriv h x) x := (smooth_h.differentiable (by simp) x).hasDerivAt
  have dh' (x : ℝ) : HasDerivAt (deriv h) (deriv (deriv h) x) x :=
    (smooth_h'.differentiable (by simp) x).hasDerivAt
  have hv (x : ℝ) : HasDerivAt (fun z => h z ^ 3) (v x) x := by
    convert (dh x).pow 3 using 1 <;> rfl
  have cv : Continuous v := by
    exact (continuous_const.mul (smooth_h.continuous.pow 2)).mul smooth_h'.continuous
  have int₁ : Integrable (fun x => h x^3 * deriv (deriv h) x) :=
    ((smooth_h.continuous.pow 3).mul (smooth_h'.deriv' (n:=∞)).continuous).integrable_of_hasCompactSupport
      comp_h.deriv.deriv.mul_left
  have int₂ : Integrable (fun x => v x * deriv h x) :=
    (cv.mul smooth_h'.continuous).integrable_of_hasCompactSupport comp_h.deriv.mul_left
  have int₃ : Integrable (fun x => h x^3 * deriv h x) :=
    ((smooth_h.continuous.pow 3).mul smooth_h'.continuous).integrable_of_hasCompactSupport comp_h.deriv.mul_left
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hv x) (fun x _ => dh' x) int₁ int₂ int₃
  have h₀ : h 0 = 1 := by simpa using h_near.eq_of_nhds
  have h₁ : deriv h 0 = 1 := by
    rw [h_near.deriv_eq]
    simp
  have pos : 0 < ∫ x : ℝ, v x * deriv h x :=
    integral_pos_of_integrable_nonneg_nonzero (cv.mul smooth_h'.continuous) int₂
      (fun x => by dsimp [v]; nlinarith [mul_nonneg (sq_nonneg (h x)) (sq_nonneg (deriv h x))])
      (x:=0) (by simp [v,h₀,h₁])
  simp only [g,mul_neg,integral_neg,e,neg_neg]
  exact pos

private def a (t : ℝ) := t-t^3
private def ap (t : ℝ) := 1-3*t^2

private lemma da (t : ℝ) : HasDerivAt a (ap t) t := by
  convert (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3) using 1 <;> first | rfl | simp [ap]

private lemma time_factor : (∫ t in (0:ℝ)..1, a t * ap t ^ 3) = -(1/20:ℝ) := by
  let P := fun t : ℝ => t^2/2 - 10*t^4/4 + 36*t^6/6 - 54*t^8/8 + 27*t^10/10
  have H (t : ℝ) : HasDerivAt P (a t * ap t^3) t := by
    unfold P a ap
    convert ((((((hasDerivAt_id t).pow 2).div_const 2).sub
      ((((hasDerivAt_id t).pow 4).const_mul 10).div_const 4)).add
      ((((hasDerivAt_id t).pow 6).const_mul 36).div_const 6)).sub
      ((((hasDerivAt_id t).pow 8).const_mul 54).div_const 8)).add
      ((((hasDerivAt_id t).pow 10).const_mul 27).div_const 10) using 1 <;> first | rfl | (simp; ring)
  have hc : Continuous (fun t => a t * ap t ^ 3) := by unfold a ap; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hc.intervalIntegrable _ _)]
  norm_num [P]

private noncomputable def density (T s x : ℝ) : ℝ :=
  (ap s * h x + T * a s * g x)^3 * (a s * g x)

private noncomputable def H (T s : ℝ) := ∫ x, density T s x
private noncomputable def J (T : ℝ) := ∫ s in (0:ℝ)..1, H T s

private lemma continuous_density : Continuous (fun p : (ℝ × ℝ) × ℝ => density p.1.1 p.1.2 p.2) := by
  have hh := smooth_h.continuous
  have hg := smooth_g.continuous
  unfold density a ap
  fun_prop

private lemma integrable_density (T s : ℝ) : Integrable (density T s) := by
  have hc : Continuous (density T s) := continuous_density.comp (f := fun x : ℝ => ((T,s),x)) (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  exact (comp_g.mul_left (f:=fun _ => a s)).mul_left (f:=fun x => (ap s * h x + T * a s * g x)^3)

private lemma continuous_H : Continuous (fun q : ℝ × ℝ => H q.1 q.2) := by
  obtain ⟨l,hl⟩ := comp_g.bddBelow
  obtain ⟨u,hu⟩ := comp_g.bddAbove
  have rep (q : ℝ × ℝ) : H q.1 q.2 = ∫ x in l-1..u, density q.1 q.2 x := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hx' : g x ≠ 0 := fun hz => hx (by simp [density,hz])
    have ht := subset_tsupport g hx'
    exact ⟨by linarith [hl ht], hu ht⟩
  simp_rw [rep]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun q : ℝ × ℝ => density q.1 q.2) continuous_density _ _

private lemma continuous_J : Continuous J :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' continuous_H _ _

private lemma J_zero : J 0 < 0 := by
  have h0 (s : ℝ) : H 0 s = (a s * ap s^3) * ∫ x, h x^3*g x := by
    unfold H
    rw [← integral_const_mul]
    congr 1
    ext x
    dsimp [density]
    ring
  unfold J
  simp_rw [h0]
  rw [intervalIntegral.integral_mul_const,time_factor]
  exact mul_neg_of_neg_of_pos (by norm_num) space_pos

private noncomputable def U (T t x : ℝ) := T * a (t/T) * h x
private noncomputable def F (T t x : ℝ) := ap (t/T) * h x + T * a (t/T) * g x

private lemma lap (T t x : ℝ) : (Δ (U T t)) x = -(T * a (t/T) * g x) := by
  change Δ ((T * a (t/T)) • h) x = _
  have h₂ : ContDiff ℝ 2 h := smooth_h.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [InnerProductSpace.laplacian_smul _ h₂.contDiffAt,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simp [g,iteratedDeriv_succ,iteratedDeriv_zero,smul_eq_mul]

private lemma heat (T : ℝ) (hT : T ≠ 0) (t x : ℝ) :
    HasDerivAt (fun s => U T s x) (F T t x + (Δ (U T t)) x) t := by
  apply ((((da (t/T)).comp t ((hasDerivAt_id t).div_const T)).const_mul T).mul_const (h x)).congr_deriv
  rw [lap]
  dsimp [F]
  field_simp
  ring

private lemma inner_formula (T t : ℝ) :
    (∫ x, (F T t x)^3 * (-(Δ (U T t)) x)) = T * H T (t/T) := by
  unfold H
  rw [← integral_const_mul]
  congr 1
  ext x
  rw [lap]
  dsimp [F,density]
  ring

end OMA.HeatPairing

open OMA.HeatPairing OMA.S_mo_355560 MeasureTheory Set Filter Topology in
open scoped Laplacian ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355560.main) := by
  intro hall
  have hn := continuous_J.continuousAt.eventually_lt_const J_zero
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, J t < 0 := mem_nhdsWithin_of_mem_nhds hn
  obtain ⟨T,hT,hJT⟩ := (hp.and hneg).exists
  have ht : 0 < T := hT
  have hh := smooth_h
  have hg := smooth_g
  have hU : ContDiff ℝ ∞ (Function.uncurry (U T)) := by unfold U a Function.uncurry; fun_prop
  have hF : ContDiff ℝ ∞ (Function.uncurry (F T)) := by unfold F ap a Function.uncurry; fun_prop
  have hm : Monotone (fun z : ℝ => z^3) := (Odd.strictMono_pow (by decide : Odd 3)).monotone
  have hi := hall ℝ volume T (U T) (F T) (fun z => z^3) ht hU hF (by fun_prop) hm
    (fun x => by simp [U,a]) (fun t _ x => heat T ht.ne' t x)
  have hx (t : ℝ) : Integrable (fun x => (F T t x)^3 * (-(Δ (U T t)) x)) := by
    convert (integrable_density T (t/T)).const_mul T using 1
    ext x
    rw [lap]
    simp [F,density]
    ring
  have hc : Continuous (fun t => T*H T (t/T)) := by
    apply continuous_const.mul
    exact continuous_H.comp (f:=fun t : ℝ => (T,t/T)) (continuous_const.prodMk (continuous_id.div_const T))
  have h := hi (fun t _ => hx t) (by simp_rw [inner_formula]; exact hc.intervalIntegrable _ _)
  simp_rw [inner_formula] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div _ ht.ne'] at h
  simp only [zero_div,div_self ht.ne',smul_eq_mul] at h
  exact (mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg ht hJT)).not_ge h
