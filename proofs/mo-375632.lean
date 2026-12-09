import OMAStatements.S_mo_375632
import Mathlib

namespace OMA.P375632
open OMA.S_mo_375632 MeasureTheory Set Filter
open scoped Topology

theorem imb (n : ℕ) : imbalance n = -4 := by
  unfold imbalance
  push_cast
  ring

theorem gint : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
  have := integrable_exp_neg_mul_sq (b := 1) one_pos
  simpa using this

theorem I0 : ∫ t in Ioi (0:ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have := integral_gaussian_Ioi 1
  simpa using this

theorem split (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(t ^ 2)) =
      (∫ t in (0:ℝ)..x, Real.exp (-(t ^ 2))) + ∫ t in Ioi x, Real.exp (-(t ^ 2)) := by
  rw [intervalIntegral.integral_of_le hx, ← setIntegral_union
    (Set.disjoint_left.2 (fun t h1 h2 => by simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith))
    measurableSet_Ioi gint.integrableOn gint.integrableOn, Ioc_union_Ioi_eq_Ioi hx]

theorem erfc_eq (x : ℝ) (hx : 0 ≤ x) :
    erfc x = 1 - 2 / Real.sqrt Real.pi * ∫ t in (0:ℝ)..x, Real.exp (-(t ^ 2)) := by
  have h := split x hx
  rw [I0] at h
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  unfold erfc
  rw [show ∫ t in Ioi x, Real.exp (-(t ^ 2)) =
    Real.sqrt Real.pi / 2 - ∫ t in (0:ℝ)..x, Real.exp (-(t ^ 2)) by linarith]
  field_simp

theorem J_le (x : ℝ) (hx : 0 ≤ x) : (∫ t in (0:ℝ)..x, Real.exp (-(t ^ 2))) ≤ x := by
  have h1 : ∀ t ∈ Icc (0:ℝ) x, Real.exp (-(t ^ 2)) ≤ (fun _ => (1:ℝ)) t := fun t _ => by
    simp only []
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  have := intervalIntegral.integral_mono_on hx gint.intervalIntegrable
    intervalIntegrable_const h1
  simpa using this

theorem J_ge (x : ℝ) (hx : 0 ≤ x) :
    x * Real.exp (-(x ^ 2)) ≤ ∫ t in (0:ℝ)..x, Real.exp (-(t ^ 2)) := by
  have h1 : ∀ t ∈ Icc (0:ℝ) x, (fun _ => Real.exp (-(x ^ 2))) t ≤ Real.exp (-(t ^ 2)) :=
    fun t ht => by
      simp only []
      rw [Real.exp_le_exp]
      nlinarith [ht.1, ht.2]
  have := intervalIntegral.integral_mono_on hx intervalIntegrable_const
    gint.intervalIntegrable h1
  simpa using this

theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  unfold erfc
  have : 0 ≤ ∫ t in Ioi x, Real.exp (-(t ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)
  have hk : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  exact mul_nonneg hk this

theorem erfc_le_one (x : ℝ) (hx : 0 ≤ x) : erfc x ≤ 1 := by
  rw [erfc_eq x hx]
  have hk : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  have := J_ge x hx
  have : 0 ≤ x * Real.exp (-(x ^ 2)) := mul_nonneg hx (Real.exp_pos _).le
  nlinarith

theorem erfc_ge (x : ℝ) (hx : 0 ≤ x) : 1 - 2 / Real.sqrt Real.pi * x ≤ erfc x := by
  rw [erfc_eq x hx]
  have hk : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  have := J_le x hx
  nlinarith

theorem tail_le (c x : ℝ) (hc : 0 < c) (hx : c ≤ x) :
    ∫ t in Ioi x, Real.exp (-(t ^ 2)) ≤ Real.exp (-(c * x)) / c := by
  have h1 : ∫ t in Ioi x, Real.exp (-(t ^ 2)) ≤ ∫ t in Ioi x, Real.exp (-c * t) := by
    apply setIntegral_mono_on gint.integrableOn (exp_neg_integrableOn_Ioi x hc) measurableSet_Ioi
    intro t ht
    rw [Real.exp_le_exp]
    have : x < t := ht
    nlinarith
  have h2 : ∫ t in Ioi x, Real.exp (-c * t) = Real.exp (-(c * x)) / c := by
    rw [integral_exp_mul_Ioi (by linarith : -c < 0) x, neg_div_neg_eq, neg_mul]
  linarith

theorem erfc_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => erfc ((n + 1 : ℝ) * c)) := by
  have hr0 : 0 ≤ Real.exp (-(c * c)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(c * c)) < 1 := by
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
    nlinarith
  refine Summable.of_nonneg_of_le (fun n => erfc_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 / Real.sqrt Real.pi / c))
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hx : c ≤ (n + 1 : ℝ) * c := by nlinarith
  have h := tail_le c _ hc hx
  have hpow : Real.exp (-(c * ((n + 1 : ℝ) * c))) ≤ Real.exp (-(c * c)) ^ n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [sq_nonneg c]
  unfold erfc
  have hk : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  calc 2 / Real.sqrt Real.pi * ∫ t in Ioi ((n + 1 : ℝ) * c), Real.exp (-(t ^ 2))
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-(c * ((n + 1 : ℝ) * c))) / c) :=
        mul_le_mul_of_nonneg_left h hk
    _ ≤ 2 / Real.sqrt Real.pi * (Real.exp (-(c * c)) ^ n / c) := by gcongr
    _ = 2 / Real.sqrt Real.pi / c * Real.exp (-(c * c)) ^ n := by ring

theorem term_tendsto (k : ℝ) (hk : 0 ≤ k) :
    Tendsto (fun β : ℝ => erfc (k * Real.sqrt β)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun β : ℝ => 1 - 2 / Real.sqrt Real.pi * (k * Real.sqrt β)) := by
    fun_prop
  have hl : Tendsto (fun β : ℝ => 1 - 2 / Real.sqrt Real.pi * (k * Real.sqrt β))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun β => ?_) (fun β => ?_)
  · exact erfc_ge _ (mul_nonneg hk (Real.sqrt_nonneg β))
  · exact erfc_le_one _ (mul_nonneg hk (Real.sqrt_nonneg β))

theorem partA1 : ∀ s : ℂ, 2 < s.re →
    continuedEta s = ∑' n : ℕ, (imbalance n : ℂ) / (n+1 : ℂ)^s := by
  intro s hs
  unfold continuedEta
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith), ← tsum_mul_left]
  congr 1
  funext n
  rw [imb]
  push_cast
  ring

theorem partA2 : AnalyticAt ℂ continuedEta 0 := by
  have : AnalyticAt ℂ riemannZeta 0 := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ)
    · intro z hz
      exact (differentiableAt_riemannZeta hz).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds (by norm_num)
  show AnalyticAt ℂ (fun s => -4 * riemannZeta s) 0
  exact analyticAt_const.mul this

theorem partA3 : continuedEta 0 = 2 := by
  unfold continuedEta
  rw [riemannZeta_zero]
  norm_num

theorem partA4 : ∀ β : ℝ, 0 < β → Summable (fun n : ℕ =>
      (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β)) := by
  intro β hβ
  refine ((erfc_summable _ (Real.sqrt_pos.2 hβ)).mul_left (-4)).congr (fun n => ?_)
  rw [imb]
  push_cast
  ring

theorem partA5 : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
  have hS : Tendsto (fun β : ℝ => ∑' n : ℕ, erfc ((n+1 : ℝ) * Real.sqrt β)) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (b + 1)
    have hP : Tendsto (fun β : ℝ => ∑ n ∈ Finset.range N, erfc ((n+1 : ℝ) * Real.sqrt β))
        (𝓝[>] 0) (𝓝 (∑ n ∈ Finset.range N, (1:ℝ))) :=
      tendsto_finset_sum _ (fun n _ => term_tendsto _ (by positivity))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hP
    have hev := hP.eventually (lt_mem_nhds (by linarith : (N:ℝ) - 1 < N))
    filter_upwards [hev, self_mem_nhdsWithin] with β h1 h2
    have h3 := (erfc_summable _ (Real.sqrt_pos.2 h2)).sum_le_tsum (Finset.range N)
      (fun i _ => erfc_nonneg _)
    linarith
  have heq : cutoff = fun β : ℝ => -4 * ∑' n : ℕ, erfc ((n+1 : ℝ) * Real.sqrt β) := by
    funext β
    unfold cutoff
    rw [← tsum_mul_left]
    congr 1
    funext n
    rw [imb]
    push_cast
    ring
  rw [heq]
  exact hS.const_mul_atTop_of_neg (by norm_num)

theorem partA6 : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] cutoff := by
  rintro ⟨f, hf, hfe⟩
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[>] 0) atBot := partA5.congr' hfe.symm
  exact not_tendsto_nhds_of_tendsto_atBot h2 _ h1

theorem partB1 : Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  simpa using term_tendsto 1 zero_le_one

theorem partB2 : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧
    f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β) := by
  rintro ⟨f, hf, hfe⟩
  have hf0 : f 0 = 1 := by
    have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[>] 0) (𝓝 1) := partB1.congr' hfe.symm
    exact tendsto_nhds_unique h1 h2
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt f d 0 := ⟨_, hf.differentiableAt.hasDerivAt⟩
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hs : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
    hd.mono_left (nhdsWithin_mono _ (fun x hx => (show (0:ℝ) < x from hx).ne'))
  have hsq : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.2 hx
  have hinv : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  set K := 2 / Real.sqrt Real.pi * Real.exp (-1) with hK
  have hKpos : 0 < K := by positivity
  have hbot : Tendsto (fun β : ℝ => -K * (Real.sqrt β)⁻¹) (𝓝[>] 0) atBot :=
    hinv.const_mul_atTop_of_neg (by linarith)
  have hlt : ∀ᶠ β in 𝓝[>] (0:ℝ), β < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hev : ∀ᶠ β in 𝓝[>] (0:ℝ), slope f 0 β ≤ -K * (Real.sqrt β)⁻¹ := by
    filter_upwards [hfe, self_mem_nhdsWithin, hlt] with β hβ hpos h1
    have hpos' : (0:ℝ) < β := hpos
    rw [slope_def_field, hβ, hf0]
    set s := Real.sqrt β with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos'
    have hss : s * s = β := Real.mul_self_sqrt hpos'.le
    have hJ := J_ge s hs0.le
    have he : Real.exp (-1) ≤ Real.exp (-(s ^ 2)) := by
      rw [Real.exp_le_exp]
      nlinarith
    rw [erfc_eq s hs0.le]
    set J := ∫ t in (0:ℝ)..s, Real.exp (-(t ^ 2))
    have hA : 0 < 2 / Real.sqrt Real.pi := by positivity
    have hJ2 : s * Real.exp (-1) ≤ J := by nlinarith
    rw [← hss, sub_zero, hK]
    rw [show (1 - 2 / Real.sqrt Real.pi * J - 1) / (s * s) =
      -(2 / Real.sqrt Real.pi * (J / s) * s⁻¹) by field_simp; ring]
    rw [neg_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hs0.le)
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [le_div_iff₀ hs0]
    linarith
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' _ hev hbot) d hs

end OMA.P375632

theorem OMA.solution : type_of% @OMA.S_mo_375632.main :=
  ⟨⟨OMA.P375632.partA1, OMA.P375632.partA2, OMA.P375632.partA3, OMA.P375632.partA4,
    OMA.P375632.partA5, OMA.P375632.partA6⟩, OMA.P375632.partB1, OMA.P375632.partB2⟩
