import OMAStatements.S_mo_172342
import Mathlib

open Real Filter Topology Set

namespace T172

noncomputable def D (y : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) y

lemma hder {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_pos_of_pos hx).ne')
  intro m h
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

lemma h_rec (x : ℝ) (hx : 0 < x) :
    (Real.log ∘ Real.Gamma) (x + 1) = (Real.log ∘ Real.Gamma) x + Real.log x := by
  simp only [Function.comp_apply, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

lemma D_succ (x : ℝ) (hx : 0 < x) : D (x + 1) = D x + 1 / x := by
  unfold D
  rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
      ← deriv_add (hder hx) (Real.differentiableAt_log hx.ne')]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hx] with y hy using h_rec y hy

lemma D_add_nat (x : ℝ) (hx : 0 < x) (n : ℕ) :
    D (x + n) = D x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, D_succ _ (by positivity), ih]
    ring

lemma D_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : D x ≤ D y := by
  rcases hxy.lt_or_eq with h | h
  · have hc := Real.convexOn_log_Gamma
    have hy : (0:ℝ) < y := by linarith
    exact (hc.deriv_le_slope (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h (hder hx)).trans
      (hc.slope_le_deriv (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h (hder hy))
  · rw [h]

lemma D_hasSum {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    HasSum (fun k : ℕ => 1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + h)) (D (1 + h) - D 1) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + h) := by
    intro k
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + h))
      = (D (1 + h) - D 1) - (D (1 + h + n) - D (1 + n)) := by
    intro n
    rw [D_add_nat (1 + h) (by linarith) n, D_add_nat 1 one_pos n, Finset.sum_sub_distrib]
    have e1 : ∑ k ∈ Finset.range n, 1 / ((1:ℝ) + h + k)
        = ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1 + h) :=
      Finset.sum_congr rfl (fun k _ => by congr 1; ring)
    have e2 : ∑ k ∈ Finset.range n, 1 / ((1:ℝ) + k)
        = ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) :=
      Finset.sum_congr rfl (fun k _ => by congr 1; ring)
    rw [e1, e2]
    ring
  have he : Tendsto (fun n : ℕ => D (1 + h + n) - D (1 + n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    apply squeeze_zero (fun n => ?_) (fun n => ?_) hu
    · exact sub_nonneg.mpr (D_mono (by positivity) (by linarith))
    · have h2 := D_mono (x := 1 + h + n) (y := (1 + n) + 1) (by positivity) (by linarith)
      rw [D_succ _ (by positivity)] at h2
      have : 1 / ((n:ℝ) + 1) = 1 / (1 + n) := by rw [add_comm]
      linarith
  have := (tendsto_const_nhds (x := D (1 + h) - D 1)).sub he
  simp only [sub_zero] at this
  exact this.congr (fun n => (key n).symm)

lemma zeta2_shift : HasSum (fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at this
  simpa using this

lemma S_hasSum {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    HasSum (fun k : ℕ => 1 / (((k:ℝ) + 1) * ((k:ℝ) + 1 + h))) ((D (1 + h) - D 1) / h) := by
  have := (D_hasSum h0 h1).div_const h
  have e : (fun k : ℕ => 1 / (((k:ℝ) + 1) * ((k:ℝ) + 1 + h)))
      = (fun k : ℕ => (1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + h)) / h) := by
    funext k
    have : (0:ℝ) < (k:ℝ) + 1 := by positivity
    field_simp
    ring
  rw [e]
  exact this

lemma S_bounds {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    (1 - h) * (π ^ 2 / 6) ≤ (D (1 + h) - D 1) / h ∧ (D (1 + h) - D 1) / h ≤ π ^ 2 / 6 := by
  constructor
  · refine hasSum_le (fun k => ?_) (zeta2_shift.mul_left (1 - h)) (S_hasSum h0 h1)
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg h0.le hk, mul_pos h0 h0]
  · refine hasSum_le (fun k => ?_) (S_hasSum h0 h1) zeta2_shift
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

lemma D_deriv {d : ℝ} (hd : HasDerivAt D d 1) : d = π ^ 2 / 6 := by
  have h1 := hd.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ => t⁻¹ • (D (1 + t) - D 1)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    have hlo : Tendsto (fun t : ℝ => (1 - t) * (π ^ 2 / 6)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
      have : Tendsto (fun t : ℝ => (1 - t) * (π ^ 2 / 6)) (𝓝 0) (𝓝 ((1 - 0) * (π ^ 2 / 6))) :=
        ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ht ht1
      rw [smul_eq_mul, inv_mul_eq_div]
      exact (S_bounds ht (le_of_lt ht1)).1
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ht ht1
      rw [smul_eq_mul, inv_mul_eq_div]
      exact (S_bounds ht (le_of_lt ht1)).2
  exact tendsto_nhds_unique h1 h2


lemma nonpole {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -m := by
  intro m h
  have h2 := congrArg Complex.re h
  simp at h2
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

lemma G_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma s :=
  Complex.differentiableAt_Gamma s (nonpole hs)

lemma G_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gamma s := by
  apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
  · intro z hz
    exact (G_diffAt hz).differentiableWithinAt
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs

lemma dG_real {y : ℝ} (hy : 0 < y) :
    deriv Complex.Gamma (y:ℂ) = ((deriv Real.Gamma y : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun x : ℝ => Complex.Gamma (x:ℂ)) (deriv Complex.Gamma (y:ℂ)) y :=
    (G_diffAt (by simpa using hy)).hasDerivAt.comp_ofReal
  have hR : DifferentiableAt ℝ Real.Gamma y := Real.differentiableAt_Gamma (fun m h => by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith)
  have h2 : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma y : ℝ) : ℂ) y :=
    hR.hasDerivAt.ofReal_comp
  have e : (fun x : ℝ => Complex.Gamma (x:ℂ)) = (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) := by
    funext x
    exact Complex.Gamma_ofReal x
  rw [e] at h1
  exact h1.unique h2

lemma L_real {y : ℝ} (hy : 0 < y) : Complex.digamma (y:ℂ) = ((D y : ℝ) : ℂ) := by
  have hR : DifferentiableAt ℝ Real.Gamma y := Real.differentiableAt_Gamma (fun m h => by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith)
  rw [Complex.digamma_def, logDeriv_apply, dG_real hy, Complex.Gamma_ofReal, D,
    Function.comp_def, deriv.log hR (Real.Gamma_pos_of_pos hy).ne']
  push_cast
  rfl

lemma digamma_eq : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
  funext z
  rw [Complex.digamma_def, logDeriv_apply]

lemma L_diff : DifferentiableAt ℂ Complex.digamma 1 := by
  have hA := G_analytic (s := 1) (by simp)
  rw [digamma_eq]
  exact hA.deriv.differentiableAt.div hA.differentiableAt (by simp [Complex.Gamma_one])

lemma L_deriv : deriv Complex.digamma 1 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  set c := deriv Complex.digamma 1
  have hc : HasDerivAt Complex.digamma c ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]
    exact L_diff.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Complex.digamma (y:ℂ)) c 1 := hc.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((D y : ℝ) : ℂ)) c 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds one_pos] with y hy using (L_real hy).symm
  have hre : HasDerivAt D c.re 1 := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1:ℝ) h2
    simpa [Function.comp_def] using this
  have him : HasDerivAt (fun _ : ℝ => (0:ℝ)) c.im 1 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1:ℝ) h2
    simpa [Function.comp_def] using this
  have hcim : c.im = 0 := him.unique (hasDerivAt_const _ _)
  have hcre : c.re = π ^ 2 / 6 := D_deriv hre
  apply Complex.ext
  · rw [Complex.ofReal_re, hcre]
  · rw [Complex.ofReal_im, hcim]

noncomputable def H (z : ℂ) : ℂ := (Complex.Gamma (z + 1))⁻¹

lemma H_diff : Differentiable ℂ H := by
  intro z
  have h := (Complex.differentiable_one_div_Gamma (z + 1)).comp z
    ((differentiableAt_id).add_const (1:ℂ))
  exact h

lemma F_eq : (fun z : ℂ => (Complex.Gamma z)⁻¹) = fun z => z * H z := by
  funext z
  by_cases hz : z = 0
  · subst hz
    simp [Complex.Gamma_zero]
  · rw [H, Complex.Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

lemma dH_near : ∀ᶠ z in 𝓝 (0:ℂ), deriv H z = -(Complex.digamma (z + 1)) * H z := by
  have hU : {z : ℂ | 0 < (z + 1).re} ∈ 𝓝 (0:ℂ) :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_id.add continuous_const))).mem_nhds (by simp)
  filter_upwards [hU] with z hz
  have hG : HasDerivAt (fun w => Complex.Gamma (w + 1)) (deriv Complex.Gamma (z + 1)) z :=
    HasDerivAt.comp_add_const z 1 (G_diffAt hz).hasDerivAt
  have hne : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero (nonpole hz)
  have hI : HasDerivAt (fun w => (Complex.Gamma (w + 1))⁻¹)
      (-deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1) ^ 2) z := hG.inv hne
  show deriv (fun w => (Complex.Gamma (w + 1))⁻¹) z
    = -(Complex.digamma (z + 1)) * (Complex.Gamma (z + 1))⁻¹
  rw [hI.deriv, Complex.digamma_def, logDeriv_apply]
  field_simp

lemma H0 : H 0 = 1 := by simp [H, Complex.Gamma_one]

lemma dH0 : deriv H 0 = (Real.eulerMascheroniConstant : ℂ) := by
  rw [dH_near.self_of_nhds, zero_add, Complex.digamma_one, H0]
  ring

lemma ddH0 : deriv (deriv H) 0 =
    (Real.eulerMascheroniConstant : ℂ) ^ 2 - ((π ^ 2 / 6 : ℝ) : ℂ) := by
  have hE : deriv H =ᶠ[𝓝 (0:ℂ)] (fun z => -(Complex.digamma (z + 1)) * H z) := dH_near
  rw [hE.deriv_eq]
  have hL : HasDerivAt Complex.digamma (deriv Complex.digamma 1) ((0:ℂ) + 1) := by
    rw [zero_add]
    exact L_diff.hasDerivAt
  have hL1 := HasDerivAt.comp_add_const (0:ℂ) 1 hL
  have hP : HasDerivAt (fun z => -(Complex.digamma (z + 1)) * H z)
      (-deriv Complex.digamma 1 * H 0 + -(Complex.digamma (0 + 1)) * deriv H 0) 0 :=
    hL1.neg.mul (H_diff 0).hasDerivAt
  rw [hP.deriv, zero_add, L_deriv, Complex.digamma_one, H0, dH0]
  ring


lemma dF : deriv (fun z : ℂ => z * H z) = fun z => H z + z * deriv H z := by
  funext z
  have h : HasDerivAt (fun y => y * H y) (1 * H z + z * deriv H z) z :=
    (hasDerivAt_id' z).mul (H_diff z).hasDerivAt
  rw [h.deriv, one_mul]

lemma H2 : Differentiable ℂ (deriv H) := fun z => ((H_diff.analyticAt z).deriv).differentiableAt

lemma H3 : Differentiable ℂ (deriv (deriv H)) := fun z => ((H2.analyticAt z).deriv).differentiableAt

lemma ddF : deriv (fun z : ℂ => H z + z * deriv H z)
    = fun z => deriv H z + (1 * deriv H z + z * deriv (deriv H) z) := by
  funext z
  have h : HasDerivAt (fun y => H y + y * deriv H y)
      (deriv H z + (1 * deriv H z + z * deriv (deriv H) z)) z :=
    (H_diff z).hasDerivAt.add ((hasDerivAt_id' z).mul (H2 z).hasDerivAt)
  rw [h.deriv]

lemma dddF0 : deriv (fun z : ℂ => deriv H z + (1 * deriv H z + z * deriv (deriv H) z)) 0
    = 3 * deriv (deriv H) 0 := by
  have h : HasDerivAt (fun y : ℂ => deriv H y + (1 * deriv H y + y * deriv (deriv H) y))
      (deriv (deriv H) 0 + (1 * deriv (deriv H) 0
        + (1 * deriv (deriv H) 0 + 0 * deriv (deriv (deriv H)) 0))) 0 :=
    (H2 0).hasDerivAt.add (((H2 0).hasDerivAt.const_mul 1).add
      ((hasDerivAt_id' 0).mul (H3 0).hasDerivAt))
  rw [h.deriv]
  ring

lemma final :
    iteratedDeriv 0 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 0 : ℂ) = 0 ∧
    iteratedDeriv 1 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 1 : ℂ) = 1 ∧
    iteratedDeriv 2 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 2 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ) ∧
    iteratedDeriv 3 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 3 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 12 := by
  rw [F_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [iteratedDeriv_one, dF]
    simp [H0]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, dF, ddF]
    simp only [dH0, zero_mul, add_zero, one_mul]
    norm_num [Nat.factorial]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, dF, ddF, dddF0, ddH0]
    norm_num [Nat.factorial]

    ring

end T172

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := T172.final
