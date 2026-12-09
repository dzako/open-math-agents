import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1
import Mathlib

/-!
# Polynomial Growth and Functional-Equation Symmetry of the Riemann Zeta Function

Proves `OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.H2`:
1. `ZetaPolyGrowth`: Polynomial growth `‖riemannZeta s‖ ≤ C * |s.im| ^ A` for `1/2 ≤ s.re` and
   `2 ≤ |s.im|` via Euler–Maclaurin continuation on `Re s > 0`.
2. `ZetaFESymmetry`: Functional-equation symmetry bound
   `‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖` for `1/2 ≤ s.re ≤ 1`
   and `2 ≤ |s.im|` via a zero-Stirling maximum-modulus argument on `Γ(s/2) / Γ((1 - s)/2)`
   over `[1/2, 3/2] × [2, T]` with the damping factor `(-i s)^{-(s - 1/2)} exp(ε s^2)`.
-/

/-
# Polynomial Growth of `riemannZeta` in `Re(s) ≥ 1/2`

Proves `ZetaPolyGrowth.norm_riemannZeta_le_poly`:
  `∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| → ‖riemannZeta s‖ ≤ C * |s.im| ^ A`
(with `A = 1`, `C = 5`) via the first-order Euler–Maclaurin identity
  `ζ(s) = 1 / (s - 1) + s * ∫_{1}^{∞} (1 - {x}) x^{-(s+1)} dx`
analytically continued to `{s | 0 < s.re ∧ s.im ≠ 0}` by identity theorem on convex half-quadrants.
-/

namespace ZetaPolyGrowth

open Real Complex Set MeasureTheory Filter
open scoped Topology

/-- The Euler–Maclaurin remainder integral `∫_{1}^{∞} (1 - {x}) x^{-(s+1)} dx`. -/
private noncomputable def emIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The Euler–Maclaurin analytic continuation `1 / (s - 1) + s * emIntegral s`. -/
private noncomputable def emZeta (s : ℂ) : ℂ :=
  1 / (s - 1) + s * emIntegral s

private lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  exact measurable_id.sub hfl

private lemma measurable_emIntegrand (s : ℂ) :
    Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  have h1 : Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)
  have h2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) := by fun_prop
  exact h1.mul h2

/-- Integrability of `x ↦ (1 - {x}) * x^{-(s+1)}` on `Ioi 1` for `0 < s.re`. -/
private lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)
  refine hdom.mono' (measurable_emIntegrand s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  rw [abs_of_nonneg (by linarith)]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  nlinarith [Real.rpow_pos_of_pos hx0 (-(s.re + 1))]

/-- Step identity on `[n, n + 1]` for `n ≥ 1`:
`(n : ℂ) ^ (-s) = ∫ x in n..(n+1), x^(-s) + s * ∫ x in n..(n+1), (1 - fract x) * x^(-(s+1))`. -/
private lemma euler_maclaurin_step (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) : ℂ) ^ (-s) =
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let g : ℝ → ℂ := fun x => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun x =>
    -(x : ℂ) ^ (-s) - s * (((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
  have hderiv : ∀ x ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) (-1) x := by
      have hr : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℝ) - t) (0 - 1) x :=
        (hasDerivAt_const x ((n + 1 : ℕ) : ℝ)).sub (hasDerivAt_id x)
      exact (hr.ofReal_comp).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := -s)).comp_ofReal
      exact hc.congr_deriv (by simp only [id_eq]; ring)
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    dsimp only [g']
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]
    ring
  have hcont_g' : IntervalIntegrable g' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s)) x :=
      Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr hx_pos.ne')
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr hx_pos.ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc1.neg.sub (continuousAt_const.mul (hc3.mul hc2))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'
  have hg_hi : g ((n + 1 : ℕ) : ℝ) = 0 := by simp [g]
  have hg_lo : g (n : ℝ) = ((n : ℝ) : ℂ) ^ (-s) := by
    simp [g, Nat.cast_add, Nat.cast_one]
  rw [hg_hi, hg_lo, zero_sub] at hftc
  have hcont1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x (-s)
      (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
  have hcont2 : IntervalIntegrable
      (fun x : ℝ => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
        (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc3.mul hc2).continuousWithinAt
  have hcont1_neg : IntervalIntegrable (fun x : ℝ => -(x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hcont1.neg
  have hsplit : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' x =
      -(∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) -
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    dsimp only [g']
    rw [intervalIntegral.integral_sub hcont1_neg (hcont2.const_mul s),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hfract : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hfl : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hx.1.le, by push_cast at hx ⊢; linarith [hx.2]⟩
    have hfr : Int.fract x = x - (n : ℝ) := by
      rw [Int.fract, hfl]; norm_cast
    rw [hfr]
    congr 2; push_cast; ring
  rw [hsplit, hfract] at hftc
  linear_combination hftc

/-- For `1 < s.re`, `riemannZeta s = emZeta s`. -/
private lemma riemannZeta_eq_emZeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h1s_ne : 1 - s ≠ 0 := by intro h0; apply hs1; linear_combination -h0
  have hsum_step : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s) =
        (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simpa using euler_maclaurin_step s 1 le_rfl
      · rw [Finset.sum_range_succ, ih hNpos]
        have hstep := euler_maclaurin_step s (N + 1) (by omega)
        have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
        have hint_p1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h1]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
        have hint_p2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h2]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by linarith : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) hx.1).ne')).continuousWithinAt
        have hint_em1 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
            ((integrableOn_emIntegrand hs0).mono_set Ioc_subset_Ioi_self)
        have hint_em2 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
            ((integrableOn_emIntegrand hs0).mono_set (fun x hx => lt_of_le_of_lt h1 hx.1))
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint_p1 hint_p2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals hint_em1 hint_em2
        rw [show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by norm_cast, hstep]
        linear_combination hadd1 + s * hadd2
  have hpow_int : ∀ N : ℕ, 1 ≤ N →
      (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro N _
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hderiv : ∀ x ∈ uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      rw [Set.uIcc_of_le h1] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := (((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := 1 - s)).comp_ofReal).div_const (1 - s)
      refine hc.congr_deriv ?_
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp, mul_one, mul_div_cancel_left₀ _ h1s_ne]
      rfl
    have hcont : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h1]
      intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x (-s)
        (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp [hs1, h1s_ne]
    ring
  have hlhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
      refine Summable.of_norm ?_
      refine h1.congr fun k => ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
      norm_cast
    refine hsum.hasSum.tendsto_sum_nat.congr fun N => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div]
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hrhs1 : Tendsto (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 (1 / (s - 1))) := by
    have hpow0 : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hr : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      refine (hr.comp hnat).congr fun N => ?_
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hre_eq : -(s.re - 1) = (1 - s).re := by simp
      rw [Function.comp_apply, hre_eq, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hsub : Tendsto (fun N : ℕ => (1 : ℂ) - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow0
    exact hsub.div_const (s - 1)
  have hrhs2 : Tendsto (fun N : ℕ =>
      ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) atTop
      (𝓝 (emIntegral s)) := by
    dsimp only [emIntegral]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (E := ℂ) (μ := volume) (b := fun N : ℕ => ((N + 1 : ℕ) : ℝ))
      (f := fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (1 : ℝ) (integrableOn_emIntegrand hs0) hnat
  have hrhs : Tendsto (fun N : ℕ =>
      (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (emZeta s)) := by
    dsimp only [emZeta]
    exact hrhs1.add (hrhs2.const_mul s)
  have hev : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hsum_step N hN, hpow_int N hN]
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)

/-- `emIntegral` is complex-differentiable at every `s` with `0 < s.re`. -/
private lemma differentiableAt_emIntegral {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ emIntegral s₀ := by
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by positivity
  let F : ℂ → ℝ → ℂ := fun s x => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))
  let bound : ℝ → ℝ := fun x => (2 / ε) * x ^ (-(1 + ε / 2))
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul (2 / ε)
  have hhasDeriv : HasDerivAt (fun s => ∫ x in Ioi (1 : ℝ), F s x)
      (∫ x in Ioi (1 : ℝ), F' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume.restrict (Ioi (1 : ℝ)))
      (Metric.ball_mem_nhds s₀ hε)
      ?_ (integrableOn_emIntegrand hs₀) ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s => (measurable_emIntegrand s).aestronglyMeasurable
    · have h1 : Measurable (fun x : ℝ => -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)).neg.mul
          (Complex.continuous_ofReal.measurable.comp Real.measurable_log)
      exact (h1.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans (by norm_num) hx1
      have hs_re : ε ≤ s.re := by
        have hdist : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have := (abs_le.mp (le_trans hre hdist.le)).1
        dsimp only [ε] at this ⊢
        linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
      have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg hx1.le)]
      have hlog_le : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)) (by linarith)
        rw [Real.log_rpow hx0] at h1
        calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp [hε.ne']
          _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpow_le : x ^ (-(s + 1)).re ≤ x ^ (-(1 + ε)) := by
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have hcomb : x ^ (ε / 2) * x ^ (-(1 + ε)) = x ^ (-(1 + ε / 2)) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hstep1 : (1 - Int.fract x) * Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        calc (1 - Int.fract x) * Real.log x
            ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hx1.le)
          _ = Real.log x := one_mul _
          _ ≤ (2 / ε) * x ^ (ε / 2) := hlog_le
      calc (1 - Int.fract x) * Real.log x * x ^ (-(s + 1)).re
          ≤ ((2 / ε) * x ^ (ε / 2)) * x ^ (-(1 + ε)) :=
            mul_le_mul hstep1 hpow_le (Real.rpow_pos_of_pos hx0 _).le (by positivity)
        _ = (2 / ε) * (x ^ (ε / 2) * x ^ (-(1 + ε))) := by ring
        _ = (2 / ε) * x ^ (-(1 + ε / 2)) := by rw [hcomb]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have hcpow := h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
      have hmul := hcpow.const_mul ((1 - Int.fract x : ℝ) : ℂ)
      refine hmul.congr_deriv ?_
      rw [← Complex.ofReal_log hx0.le]
      ring
  exact hhasDeriv.differentiableAt

/-- Analytic continuation of `riemannZeta = emZeta` to `{s | 0 < s.re ∧ s.im ≠ 0}`. -/
private lemma riemannZeta_eq_emZeta_of_im_ne_zero {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
    riemannZeta s = emZeta s := by
  have hdiff_on : ∀ U : Set ℂ, IsOpen U → (∀ z ∈ U, 0 < z.re ∧ z ≠ 1) →
      AnalyticOnNhd ℂ riemannZeta U ∧ AnalyticOnNhd ℂ emZeta U := by
    intro U hUopen hU
    constructor
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      exact (differentiableAt_riemannZeta (hU z hz).2).differentiableWithinAt
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) z :=
        (differentiableAt_const _).div ((differentiableAt_id).sub_const 1)
          (sub_ne_zero.mpr (hU z hz).2)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => w * emIntegral w) z :=
        differentiableAt_id.mul (differentiableAt_emIntegral (hU z hz).1)
      exact (h1.add h2).differentiableWithinAt
  rcases lt_or_gt_of_ne him with hneg | hpos
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, -1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hneg⟩
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, 1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hpos⟩

/-- Main Half-1 bound: `‖riemannZeta s‖ ≤ 5 * |s.im| ^ (1 : ℝ)` for `1/2 ≤ s.re`, `2 ≤ |s.im|`. -/
theorem norm_riemannZeta_le_poly :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  refine ⟨1, 5, by norm_num, fun s hre him => ?_⟩
  rw [Real.rpow_one]
  by_cases hre2 : 2 ≤ s.re
  · have hs1 : 1 < s.re := by linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
    have hsum_norm : Summable (fun k : ℕ => ‖1 / ((k : ℂ) + 1) ^ s‖) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs1)
      refine h1.congr fun k => ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
      norm_cast
    have hsq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    have hle_sum : ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
      calc ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖
          ≤ ∑' k : ℕ, ‖1 / ((k : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsum_norm hsq
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
            rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_cpow_eq_rpow_re_of_pos hk0]
            have hpow : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ s.re := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num; linarith)
            exact one_div_le_one_div_of_le (by positivity) hpow
    have htele : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
      rw [hsq.tsum_eq_zero_add]
      have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
        have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      have htail : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
        calc ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2
            ≤ ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
              refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsq) htel.summable
              have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
              have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
                  1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
              rw [hsub]
              push_cast
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          _ = 1 := htel.tsum_eq
      have h0_eq : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
      linarith
    linarith
  · push Not at hre2
    have him_ne : s.im ≠ 0 := by intro h0; rw [h0, abs_zero] at him; linarith
    rw [riemannZeta_eq_emZeta_of_im_ne_zero (by linarith) him_ne, emZeta]
    have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      have hge : 2 ≤ ‖s - 1‖ := le_trans him (by simpa using Complex.abs_im_le_norm (s - 1))
      exact one_div_le_one_div_of_le (by norm_num) hge
    have hs_norm : ‖s‖ ≤ 2 * |s.im| := by
      have htri : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have hre_abs : |s.re| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
      linarith
    have hint_norm : ‖emIntegral s‖ ≤ 2 := by
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)
      have hle : ‖emIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
        calc ‖emIntegral s‖
            ≤ ∫ x in Ioi (1 : ℝ), ‖((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
              refine setIntegral_mono_on (integrableOn_emIntegrand (by linarith)).norm hdom
                measurableSet_Ioi fun x hx => ?_
              have hx1 : 1 < x := Set.mem_Ioi.mp hx
              have hx0 : 0 < x := lt_trans (by norm_num) hx1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0]
              have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
              have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
              rw [abs_of_nonneg (by linarith)]
              have hpow : x ^ (-(s + 1)).re ≤ x ^ (-(3 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hx1.le (by simp; linarith)
              nlinarith [Real.rpow_pos_of_pos hx0 (-(s + 1)).re]
      have heval : ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) = 2 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
        norm_num
      linarith
    calc ‖(1 : ℂ) / (s - 1) + s * emIntegral s‖
        ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖s * emIntegral s‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) / (s - 1)‖ + ‖s‖ * ‖emIntegral s‖ := by rw [norm_mul]
      _ ≤ 1 / 2 + (2 * |s.im|) * 2 := by
          have := mul_le_mul hs_norm hint_norm (norm_nonneg _) (by positivity)
          linarith
      _ ≤ 5 * |s.im| := by linarith

end ZetaPolyGrowth

/-
# Functional-Equation Symmetry Bound for the Riemann Zeta Function

Proves `ZetaFESymmetry.norm_riemannZeta_one_sub_le`:
`∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →`
`  ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖`.

Uses a self-contained zero-Stirling Phragmén–Lindelöf / maximum-modulus argument on
`Q(s) = Γ(s/2) / Γ((1 - s)/2)` over rectangles `[1/2, 3/2] × [2, T]` with the damping
factor `(-i s)^{-(s - 1/2)} exp(ε s^2)`.
-/

namespace ZetaFESymmetry

open Set Filter Topology Complex

private lemma gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  calc ‖∫ x in Ioi (0 : ℝ), Real.exp (-x) * (x : ℂ) ^ (s - 1)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖Real.exp (-x) * (x : ℂ) ^ (s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re - 1) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp

private lemma arg_bounds_of_re_pos_im_neg {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ 0) :
    w.im / w.re ≤ w.arg ∧ w.arg ≤ 0 := by
  have harg_le0 : w.arg ≤ 0 := by
    by_contra h
    push Not at h
    have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
    have harg_lt_pi : w.arg < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ ?_
      have hcos := Complex.cos_arg hw_ne
      rw [hpi, Real.cos_pi] at hcos
      have : 0 < w.re / ‖w‖ := div_pos hre (norm_pos_iff.mpr hw_ne)
      linarith
    have hsin : 0 < Real.sin w.arg := Real.sin_pos_of_pos_of_lt_pi h harg_lt_pi
    have hpos : 0 < w.im := by
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have := Complex.sin_arg w
      have hmul : w.im = Real.sin w.arg * ‖w‖ := by
        field_simp [hw0.ne'] at this; linarith
      rw [hmul]; positivity
    linarith
  have harg_gt : -(Real.pi / 2) < w.arg := by
    have hcos : 0 < Real.cos w.arg := by
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h0; rw [h0] at hre; simp at hre)
      rw [Complex.cos_arg (by intro h0; rw [h0] at hre; simp at hre)]
      exact div_pos hre hw0
    by_contra h
    push Not at h
    have hle : Real.cos w.arg ≤ 0 := by
      have hneg_pi : -Real.pi ≤ w.arg := (Complex.neg_pi_lt_arg w).le
      have h1 : Real.pi / 2 ≤ -w.arg := by linarith
      have h2 : -w.arg ≤ Real.pi := by linarith
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
    linarith
  refine ⟨?_, harg_le0⟩
  set u : ℝ := -w.arg
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < Real.pi / 2 := by dsimp only [u]; linarith
  -- Prove `u ≤ Real.tan u` on `[0, π/2)` via MVT since `deriv tan = 1 / cos^2 ≥ 1`.
  have hu_le_tan : u ≤ Real.tan u := by
    by_cases hu_zero : u = 0
    · simp [hu_zero]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      have hcont : ContinuousOn Real.tan (Icc 0 u) := by
        refine Real.continuousOn_tan.mono fun t ht ↦ ?_
        have hcos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        exact hcos.ne'
      have hderiv : ∀ t ∈ Ioo 0 u, HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := by
        intro t ht
        have hcos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        exact Real.hasDerivAt_tan hcos.ne'
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.tan (fun t ↦ 1 / Real.cos t ^ 2)
        hu_pos hcont hderiv
      rw [Real.tan_zero, sub_zero, sub_zero] at hmv
      have hcos_pos : 0 < Real.cos c :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2]⟩
      have hcos_le1 : Real.cos c ^ 2 ≤ 1 := by
        have := Real.cos_le_one c
        nlinarith
      have hge1 : 1 ≤ 1 / Real.cos c ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hcos_pos)]
        linarith
      rw [hmv, le_div_iff₀ hu_pos] at hge1
      linarith
  have htan : Real.tan w.arg = w.im / w.re := by
    have hw0 : w ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw0]
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    field_simp [hn]
  have htan_neg : Real.tan u = -(w.im / w.re) := by
    dsimp only [u]; rw [Real.tan_neg, htan]
  rw [htan_neg] at hu_le_tan
  dsimp only [u] at hu_le_tan
  linarith

private lemma neg_I_mul_mem_slitPlane {s : ℂ} (him : 0 < s.im) :
    (-Complex.I * s) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp [him]

private lemma weight_norm_bounds {s : ℂ} (hx0 : 1 / 2 ≤ s.re) (hx1 : s.re ≤ 3 / 2)
    (hy : 2 ≤ s.im) :
    (Real.exp (-(3 / 2 : ℝ)) / 2) * s.im ^ (-(s.re - 1 / 2)) ≤
      ‖Complex.exp (-(s - 1 / 2) * Complex.log (-Complex.I * s))‖ ∧
    ‖Complex.exp (-(s - 1 / 2) * Complex.log (-Complex.I * s))‖ ≤
      s.im ^ (-(s.re - 1 / 2)) := by
  set w : ℂ := -Complex.I * s
  have hw_re : w.re = s.im := by simp [w]
  have hw_im : w.im = -s.re := by simp [w]
  have hy_pos : 0 < s.im := by linarith
  have hw_norm : ‖w‖ = ‖s‖ := by simp [w]
  have hnorm_ge : s.im ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rwa [abs_of_pos hy_pos] at this
  have hnorm_le : ‖s‖ ≤ 2 * s.im := by
    have hsq : ‖s‖ ^ 2 ≤ (2 * s.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg s]
  have hnorm_pos : 0 < ‖s‖ := lt_of_lt_of_le hy_pos hnorm_ge
  have hre_exp : (-(s - 1 / 2) * Complex.log w).re =
      -(s.re - 1 / 2) * Real.log ‖s‖ + s.im * w.arg := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.neg_im, Complex.sub_im,
      Complex.div_ofNat_im, Complex.one_im, Complex.log_re, Complex.log_im, hw_norm]
    ring
  rw [Complex.norm_exp, hre_exp, Real.exp_add]
  have harg := arg_bounds_of_re_pos_im_neg (by rw [hw_re]; exact hy_pos) (by rw [hw_im]; linarith)
  rw [hw_re, hw_im] at harg
  have hmul_arg_lo : -(3 / 2 : ℝ) ≤ s.im * w.arg := by
    have h1 : -s.re ≤ s.im * w.arg := by
      have := mul_le_mul_of_nonneg_left harg.1 hy_pos.le
      rwa [mul_div_cancel₀ _ hy_pos.ne'] at this
    linarith
  have hmul_arg_hi : s.im * w.arg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy_pos.le harg.2
  have hexp_arg_lo : Real.exp (-(3 / 2 : ℝ)) ≤ Real.exp (s.im * w.arg) :=
    Real.exp_le_exp.mpr hmul_arg_lo
  have hexp_arg_hi : Real.exp (s.im * w.arg) ≤ 1 := Real.exp_le_one_iff.mpr hmul_arg_hi
  have hpow_eq : Real.exp (-(s.re - 1 / 2) * Real.log ‖s‖) = ‖s‖ ^ (-(s.re - 1 / 2)) := by
    rw [Real.rpow_def_of_pos hnorm_pos, mul_comm]
  rw [hpow_eq]
  have hpow_hi : ‖s‖ ^ (-(s.re - 1 / 2)) ≤ s.im ^ (-(s.re - 1 / 2)) := by
    rw [Real.rpow_neg hnorm_pos.le, Real.rpow_neg hy_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
      (Real.rpow_le_rpow hy_pos.le hnorm_ge (by linarith))
  have hpow_lo : (1 / 2 : ℝ) * s.im ^ (-(s.re - 1 / 2)) ≤ ‖s‖ ^ (-(s.re - 1 / 2)) := by
    have h1 : (2 * s.im) ^ (-(s.re - 1 / 2)) ≤ ‖s‖ ^ (-(s.re - 1 / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hnorm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnorm_pos _)
        (Real.rpow_le_rpow hnorm_pos.le hnorm_le (by linarith))
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(s.re - 1 / 2)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : s.re - 1 / 2 ≤ 1)
    calc (1 / 2 : ℝ) * s.im ^ (-(s.re - 1 / 2))
        ≤ (2 : ℝ) ^ (-(s.re - 1 / 2)) * s.im ^ (-(s.re - 1 / 2)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * s.im) ^ (-(s.re - 1 / 2)) := (Real.mul_rpow (by norm_num) hy_pos.le).symm
      _ ≤ ‖s‖ ^ (-(s.re - 1 / 2)) := h1
  constructor
  · calc (Real.exp (-(3 / 2 : ℝ)) / 2) * s.im ^ (-(s.re - 1 / 2))
        = ((1 / 2 : ℝ) * s.im ^ (-(s.re - 1 / 2))) * Real.exp (-(3 / 2 : ℝ)) := by ring
      _ ≤ ‖s‖ ^ (-(s.re - 1 / 2)) * Real.exp (s.im * w.arg) :=
          mul_le_mul hpow_lo hexp_arg_lo (by positivity) (by positivity)
  · calc ‖s‖ ^ (-(s.re - 1 / 2)) * Real.exp (s.im * w.arg)
        ≤ s.im ^ (-(s.re - 1 / 2)) * 1 :=
          mul_le_mul hpow_hi hexp_arg_hi (by positivity) (by positivity)
      _ = s.im ^ (-(s.re - 1 / 2)) := mul_one _

/-- Gamma-ratio bound on the upper vertical strip `1/2 ≤ Re(s) ≤ 3/2`, `Im(s) ≥ 2`. -/
private lemma gamma_ratio_bound_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ s.im →
      ‖Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)‖ ≤ C * s.im ^ (s.re - 1 / 2) := by
  let Q : ℂ → ℂ := fun s ↦ Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)
  let W : ℂ → ℂ := fun s ↦ Complex.exp (-(s - 1 / 2) * Complex.log (-Complex.I * s))
  -- 1. Holomorphicity of `Q` and `W` on `{s : ℂ | 0 < s.re ∧ 1 < s.im}`
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
    intro s hs
    have h1 : ∀ k : ℕ, s / 2 ≠ -(k : ℂ) := by
      intro k hk
      have := congrArg Complex.im hk; simp at this; linarith [hs.2]
    have h2 : ∀ k : ℕ, (1 - s) / 2 ≠ -(k : ℂ) := by
      intro k hk
      have := congrArg Complex.im hk; simp at this; linarith [hs.2]
    have hden_ne : Complex.Gamma ((1 - s) / 2) ≠ 0 := by
      intro h0
      have hrefl := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
      rw [h0, zero_mul] at hrefl
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact hpi (div_eq_zero_iff.mp hrefl.symm |>.resolve_right (by
        intro hsin
        rw [Complex.sin_eq_zero_iff] at hsin
        obtain ⟨k, hk⟩ := hsin
        have := congrArg Complex.im hk
        simp at this
        linarith [hs.2]))
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s :=
      (Complex.differentiableAt_Gamma (s / 2) h1).comp s (differentiableAt_id.div_const 2)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((1 - z) / 2)) s :=
      (Complex.differentiableAt_Gamma ((1 - s) / 2) h2).comp s
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div_const 2)
    exact (hd1.div hd2 hden_ne).differentiableWithinAt
  have hW_diff : DifferentiableOn ℂ W {s : ℂ | 0 < s.re ∧ 1 < s.im} := by
    intro s hs
    have hlog : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.log (-Complex.I * z)) s :=
      (Complex.differentiableAt_log (neg_I_mul_mem_slitPlane (by linarith [hs.2]))).comp s
        (differentiableAt_id.const_mul _)
    exact (((differentiableAt_id.sub_const _).neg.mul hlog).cexp).differentiableWithinAt
  -- 2. Left edge `Re(s) = 1/2`, `Im(s) ≥ 2`: `‖Q s‖ = 1`, so `‖Q s * W s‖ ≤ 1`
  have hleft : ∀ s : ℂ, s.re = 1 / 2 → 2 ≤ s.im → ‖Q s * W s‖ ≤ 1 := by
    intro s hre him
    have hconj : (1 - s) / 2 = (starRingEnd ℂ) (s / 2) := by
      apply Complex.ext
      · simp [hre, map_ofNat]; ring
      · simp [map_ofNat]
    have hne : Complex.Gamma (s / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hre])
    have hQ1 : ‖Q s‖ = 1 := by
      dsimp only [Q]
      rw [hconj, Complex.Gamma_conj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]
    have hW1 := (weight_norm_bounds (by linarith) (by linarith) him).2
    rw [hre, sub_self, neg_zero, Real.rpow_zero] at hW1
    rw [norm_mul, hQ1, one_mul]
    exact hW1
  -- 3. Right edge `Re(s) = 3/2`, `Im(s) ≥ 2`: `‖Q s‖ ≤ s.im`, so `‖Q s * W s‖ ≤ 1`
  have hright : ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ s.im → ‖Q s * W s‖ ≤ 1 := by
    intro s hre him
    have hconj : s / 2 = (starRingEnd ℂ) ((1 - s) / 2) + 1 := by
      apply Complex.ext
      · simp [hre, map_ofNat]; ring
      · simp [map_ofNat]
    have hne0 : (starRingEnd ℂ) ((1 - s) / 2) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [map_ofNat] at this; linarith
    have hGne : Complex.Gamma ((1 - s) / 2) ≠ 0 := by
      intro h0
      have h1 := Complex.Gamma_add_one ((starRingEnd ℂ) ((1 - s) / 2)) hne0
      rw [← hconj, Complex.Gamma_conj, h0, map_zero, mul_zero] at h1
      exact Complex.Gamma_ne_zero_of_re_pos (by simp [hre]) h1
    have hQ_eq : ‖Q s‖ = ‖(1 - s) / 2‖ := by
      dsimp only [Q]
      rw [hconj, Complex.Gamma_add_one _ hne0, Complex.Gamma_conj, norm_div, norm_mul,
        Complex.norm_conj, Complex.norm_conj, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hGne)]
    have hQ_le : ‖Q s‖ ≤ s.im := by
      rw [hQ_eq]
      have hsq : ‖(1 - s) / 2‖ ^ 2 ≤ s.im ^ 2 := by
        rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
        simp [hre]
        nlinarith
      nlinarith [norm_nonneg ((1 - s) / 2)]
    have hW_le := (weight_norm_bounds (by linarith) (by linarith) him).2
    have hexp : -(s.re - 1 / 2) = -1 := by linarith
    rw [hexp, Real.rpow_neg_one] at hW_le
    calc ‖Q s * W s‖ = ‖Q s‖ * ‖W s‖ := norm_mul _ _
      _ ≤ s.im * s.im⁻¹ := mul_le_mul hQ_le hW_le (norm_nonneg _) (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  -- 4. Bottom edge `1/2 ≤ Re(s) ≤ 3/2`, `Im(s) = 2`: compact, bounded by some `C_bot ≥ 1`
  have hbot_exists : ∃ C_bot : ℝ, 1 ≤ C_bot ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → s.im = 2 → ‖Q s * W s‖ ≤ C_bot := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ‖Q ((x : ℂ) + (2 : ℂ) * Complex.I) *
        W ((x : ℂ) + (2 : ℂ) * Complex.I)‖) (Icc (1 / 2 : ℝ) (3 / 2)) := by
      refine ContinuousOn.norm ?_
      refine (hQ_diff.mul hW_diff).continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
      exact ⟨by simp; linarith [hx.1], by simp⟩
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M₀ 1, le_max_right _ _, fun s hx0 hx1 hy ↦ ?_⟩
    have hs_eq : s = (s.re : ℂ) + (2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hy]
    rw [hs_eq]
    have h1 := hM₀ s.re ⟨hx0, hx1⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨C_bot, hC_bot_ge1, hbot⟩ := hbot_exists
  -- 5. Single-exponential strip growth of `Q s` on `1/2 ≤ Re(s) ≤ 3/2`, `Im(s) ≥ 2`
  have hstrip_exp : ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ s.im →
        ‖Q s * W s‖ ≤ C_exp * Real.exp (Real.pi * s.im / 2) := by
    have hG_cont : ContinuousOn Real.Gamma (Icc (1 / 4 : ℝ) (5 / 4)) := by
      intro x hx
      have hne : ∀ k : ℕ, (x : ℂ) ≠ -(k : ℂ) := by
        intro k hk
        have := congrArg Complex.re hk; simp at this
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hx.1]
      have h1 := (Complex.differentiableAt_Gamma (x : ℂ) hne).continuousAt
      have h2 : ContinuousAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) x :=
        Complex.continuous_re.continuousAt.comp (h1.comp Complex.continuous_ofReal.continuousAt)
      have heq : (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) = Real.Gamma := by
        ext t; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
      rw [heq] at h2
      exact h2.continuousWithinAt
    obtain ⟨M_G, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    have hMG_nn : 0 ≤ max M_G 0 := le_max_right _ _
    set M : ℝ := max M_G 0
    refine ⟨M ^ 2 / Real.pi, by positivity, fun s hx0 hx1 hy ↦ ?_⟩
    have hrefl := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
    have h1sub : (1 : ℂ) - (1 - s) / 2 = (1 + s) / 2 := by ring
    rw [h1sub] at hrefl
    have hQ_refl : Q s = Complex.Gamma (s / 2) * Complex.Gamma ((1 + s) / 2) *
        Complex.sin (Real.pi * ((1 - s) / 2)) / Real.pi := by
      dsimp only [Q]
      have hGne : Complex.Gamma ((1 - s) / 2) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrefl
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact hpi (div_eq_zero_iff.mp hrefl.symm |>.resolve_right (by
          intro hsin; rw [Complex.sin_eq_zero_iff] at hsin
          obtain ⟨k, hk⟩ := hsin; have := congrArg Complex.im hk; simp at this
          have h1' : Real.pi * (-s.im / 2) = 0 := by linarith
          rcases mul_eq_zero.mp h1' with h2' | h2'
          · exact Real.pi_ne_zero h2'
          · linarith))
      have hsin_ne : Complex.sin (Real.pi * ((1 - s) / 2)) ≠ 0 := by
        intro hsin; rw [Complex.sin_eq_zero_iff] at hsin
        obtain ⟨k, hk⟩ := hsin; have := congrArg Complex.im hk; simp at this
        have h1' : Real.pi * (-s.im / 2) = 0 := by linarith
        rcases mul_eq_zero.mp h1' with h2' | h2'
        · exact Real.pi_ne_zero h2'
        · linarith
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hinv : (Complex.Gamma ((1 - s) / 2))⁻¹ =
          Complex.Gamma ((1 + s) / 2) * Complex.sin (Real.pi * ((1 - s) / 2)) / Real.pi := by
        rw [eq_div_iff hpi, inv_mul_eq_iff_eq_mul₀ hGne, ← mul_assoc, hrefl,
          div_mul_cancel₀ _ hsin_ne]
      rw [div_eq_mul_inv, hinv]
      ring
    have hG1 : ‖Complex.Gamma (s / 2)‖ ≤ M := by
      have hre : 0 < (s / 2).re := by simp; linarith
      have hmem : (s / 2).re ∈ Icc (1 / 4 : ℝ) (5 / 4) := by simp; constructor <;> linarith
      have h1 := gamma_norm_le_real hre
      have h2 := hMG (s / 2).re hmem
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos hre).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hG2 : ‖Complex.Gamma ((1 + s) / 2)‖ ≤ M := by
      have hre : 0 < ((1 + s) / 2).re := by simp; linarith
      have hmem : ((1 + s) / 2).re ∈ Icc (1 / 4 : ℝ) (5 / 4) := by simp; constructor <;> linarith
      have h1 := gamma_norm_le_real hre
      have h2 := hMG ((1 + s) / 2).re hmem
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos hre).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hsin_le : ‖Complex.sin (Real.pi * ((1 - s) / 2))‖ ≤ Real.exp (Real.pi * s.im / 2) := by
      set z : ℂ := Real.pi * ((1 - s) / 2)
      have hz_im : z.im = -(Real.pi * s.im / 2) := by simp [z]; ring
      rw [Complex.sin]
      have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp (-(Real.pi * s.im / 2)) := by
        rw [Complex.norm_exp]; simp [hz_im]
      have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (Real.pi * s.im / 2) := by
        rw [Complex.norm_exp]; simp [hz_im]
      have hle_exp : Real.exp (-(Real.pi * s.im / 2)) ≤ Real.exp (Real.pi * s.im / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
          = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
            rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
        _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ Real.exp (Real.pi * s.im / 2) := by rw [h1, h2]; linarith
    have hW_le1 : ‖W s‖ ≤ 1 := by
      have h1 := (weight_norm_bounds hx0 hx1 hy).2
      have h2 : s.im ^ (-(s.re - 1 / 2)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith))
      exact h1.trans h2
    rw [norm_mul, hQ_refl, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc ‖Complex.Gamma (s / 2)‖ * ‖Complex.Gamma ((1 + s) / 2)‖ *
            ‖Complex.sin (Real.pi * ((1 - s) / 2))‖ / Real.pi * ‖W s‖
        ≤ (M * M * Real.exp (Real.pi * s.im / 2)) / Real.pi * 1 := by
          gcongr
      _ = (M ^ 2 / Real.pi) * Real.exp (Real.pi * s.im / 2) := by ring
  obtain ⟨C_exp, hC_exp_nn, hstrip⟩ := hstrip_exp
  -- 6. Maximum modulus on `[1/2, 3/2] × [2, T]` with damping `exp (ε * s^2)`, then `T → ∞`, `ε → 0⁺`
  have hQW_le : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ s.im → ‖Q s * W s‖ ≤ C_bot := by
    intro s hx0 hx1 hy
    have hε_bound : ∀ ε : ℝ, 0 < ε → ‖Q s * W s * Complex.exp ((ε : ℂ) * s ^ 2)‖ ≤ C_bot := by
      intro ε hε
      -- Choose `T` large enough that `s.im ≤ T` and the top-edge bound is `≤ C_bot`
      have htop_exists : ∃ T : ℝ, s.im ≤ T ∧ 2 < T ∧
          C_exp * Real.exp (Real.pi * T / 2 + ε * (9 / 4 - T ^ 2)) ≤ C_bot := by
        have htend : Tendsto (fun T : ℝ ↦ Real.pi * T / 2 + ε * (9 / 4 - T ^ 2)) atTop atBot := by
          have hrew : (fun T : ℝ ↦ Real.pi * T / 2 + ε * (9 / 4 - T ^ 2)) =
              fun T : ℝ ↦ T * (Real.pi / 2 - ε * T) + ε * (9 / 4) := by ext T; ring
          rw [hrew]
          have h1 : Tendsto (fun T : ℝ ↦ Real.pi / 2 - ε * T) atTop atBot := by
            have := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hε)
            simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot this
          exact (tendsto_id.atTop_mul_atBot₀ h1).atBot_add tendsto_const_nhds
        have htend0 : Tendsto (fun T : ℝ ↦ C_exp * Real.exp (Real.pi * T / 2 + ε * (9 / 4 - T ^ 2)))
            atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp htend).const_mul C_exp
        have hev := (htend0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < C_bot)))
        rw [Filter.eventually_atTop] at hev
        obtain ⟨T₀, hT₀⟩ := hev
        refine ⟨max (max T₀ s.im) 3, le_trans (le_max_right _ _) (le_max_left _ _),
          by linarith [le_max_right (max T₀ s.im) 3], ?_⟩
        exact (hT₀ _ (le_trans (le_max_left _ _) (le_max_left _ _))).le
      obtain ⟨T, hsT, hT2, htop_le⟩ := htop_exists
      let U : Set ℂ := Ioo (1 / 2 : ℝ) (3 / 2) ×ℂ Ioo (2 : ℝ) T
      have hU_bdd : Bornology.IsBounded U := by
        have h1 : Bornology.IsBounded (Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Icc (2 : ℝ) T) :=
          (isCompact_Icc.reProdIm isCompact_Icc).isBounded
        exact h1.subset fun z hz ↦ ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
      have hcl : closure U = Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Icc (2 : ℝ) T := by
        rw [closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo hT2.ne]
      have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
      have hdiff_cl : DifferentiableOn ℂ (fun z : ℂ ↦ Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2))
          (closure U) := by
        have hsub : closure U ⊆ {z : ℂ | 0 < z.re ∧ 1 < z.im} := by
          rw [hcl]; intro z hz; exact ⟨by linarith [hz.1.1], by linarith [hz.2.1]⟩
        have hd_exp : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((ε : ℂ) * z ^ 2)) :=
          Complex.differentiable_exp.comp ((differentiable_id.pow 2).const_mul _)
        exact ((hQ_diff.mul hW_diff).mono hsub).mul hd_exp.differentiableOn
      have hdc : DiffContOnCl ℂ (fun z : ℂ ↦ Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)) U :=
        ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
      have hfront : ∀ z ∈ frontier U, ‖Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)‖ ≤ C_bot := by
        intro z hz
        have hz_cl : z ∈ Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Icc (2 : ℝ) T := by
          rw [← hcl]; exact hz.1
        have hz_nint : z ∉ U := by rw [← hU_open.interior_eq]; exact hz.2
        have hexp_re : ((ε : ℂ) * z ^ 2).re = ε * (z.re ^ 2 - z.im ^ 2) := by
          simp [sq, Complex.mul_re]
        have hexp_le1 : ‖Complex.exp ((ε : ℂ) * z ^ 2)‖ ≤ 1 := by
          rw [Complex.norm_exp, hexp_re, Real.exp_le_one_iff]
          have : z.re ^ 2 - z.im ^ 2 ≤ 0 := by nlinarith [hz_cl.1.1, hz_cl.1.2, hz_cl.2.1]
          exact mul_nonpos_of_nonneg_of_nonpos hε.le this
        have hcases : z.re = 1 / 2 ∨ z.re = 3 / 2 ∨ z.im = 2 ∨ z.im = T := by
          by_contra hall
          push Not at hall
          obtain ⟨h1, h2, h3, h4⟩ := hall
          exact hz_nint ⟨⟨lt_of_le_of_ne hz_cl.1.1 (Ne.symm h1), lt_of_le_of_ne hz_cl.1.2 h2⟩,
            ⟨lt_of_le_of_ne hz_cl.2.1 (Ne.symm h3), lt_of_le_of_ne hz_cl.2.2 h4⟩⟩
        rcases hcases with hre1 | hre2 | him1 | him2
        · calc ‖Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)‖
              = ‖Q z * W z‖ * ‖Complex.exp ((ε : ℂ) * z ^ 2)‖ := norm_mul _ _
            _ ≤ 1 * 1 := mul_le_mul (hleft z hre1 hz_cl.2.1) hexp_le1 (norm_nonneg _) zero_le_one
            _ ≤ C_bot := by linarith
        · calc ‖Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)‖
              = ‖Q z * W z‖ * ‖Complex.exp ((ε : ℂ) * z ^ 2)‖ := norm_mul _ _
            _ ≤ 1 * 1 := mul_le_mul (hright z hre2 hz_cl.2.1) hexp_le1 (norm_nonneg _) zero_le_one
            _ ≤ C_bot := by linarith
        · calc ‖Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)‖
              = ‖Q z * W z‖ * ‖Complex.exp ((ε : ℂ) * z ^ 2)‖ := norm_mul _ _
            _ ≤ C_bot * 1 := mul_le_mul (hbot z hz_cl.1.1 hz_cl.1.2 him1) hexp_le1
                (norm_nonneg _) (by linarith)
            _ = C_bot := mul_one _
        · calc ‖Q z * W z * Complex.exp ((ε : ℂ) * z ^ 2)‖
              = ‖Q z * W z‖ * Real.exp (ε * (z.re ^ 2 - T ^ 2)) := by
                rw [norm_mul, Complex.norm_exp, hexp_re, him2]
            _ ≤ (C_exp * Real.exp (Real.pi * T / 2)) * Real.exp (ε * (9 / 4 - T ^ 2)) := by
                apply mul_le_mul (him2 ▸ hstrip z hz_cl.1.1 hz_cl.1.2 hz_cl.2.1)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                    (by nlinarith [hz_cl.1.1, hz_cl.1.2]) hε.le))
                  (Real.exp_pos _).le (by positivity)
            _ = C_exp * Real.exp (Real.pi * T / 2 + ε * (9 / 4 - T ^ 2)) := by
                rw [mul_assoc, ← Real.exp_add]
            _ ≤ C_bot := htop_le
      have hs_cl : s ∈ closure U := by rw [hcl]; exact ⟨⟨hx0, hx1⟩, ⟨hy, hsT⟩⟩
      exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdc hfront hs_cl
    -- Let `ε → 0⁺`
    have htend : Tendsto (fun ε : ℝ ↦ ‖Q s * W s * Complex.exp ((ε : ℂ) * s ^ 2)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖Q s * W s‖) := by
      have hcont : Continuous (fun ε : ℝ ↦ ‖Q s * W s * Complex.exp ((ε : ℂ) * s ^ 2)‖) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).norm
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h0
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)
  -- 7. Divide out `‖W s‖ ≥ (exp(-3/2) / 2) * s.im ^ (-(s.re - 1/2))`
  refine ⟨C_bot * (2 * Real.exp (3 / 2 : ℝ)), by positivity, fun s hx0 hx1 hy ↦ ?_⟩
  have h1 := hQW_le s hx0 hx1 hy
  rw [norm_mul] at h1
  have hW_lo := (weight_norm_bounds hx0 hx1 hy).1
  have hmul : ‖Q s‖ * ((Real.exp (-(3 / 2 : ℝ)) / 2) * s.im ^ (-(s.re - 1 / 2))) ≤ C_bot :=
    (mul_le_mul_of_nonneg_left hW_lo (norm_nonneg _)).trans h1
  have hy_pos : 0 < s.im := by linarith
  have hfac_pos : 0 < (Real.exp (-(3 / 2 : ℝ)) / 2) * s.im ^ (-(s.re - 1 / 2)) := by positivity
  have hdiv := (le_div_iff₀ hfac_pos).mpr hmul
  refine hdiv.trans (le_of_eq ?_)
  rw [Real.rpow_neg hy_pos.le, Real.exp_neg]
  field_simp [(Real.exp_pos (3 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hy_pos (s.re - 1 / 2)).ne']

/-- Half 2 of Lindelöf R1.H2: functional-equation symmetry bound on `1/2 ≤ Re(s) ≤ 1`, `2 ≤ |Im(s)|`. -/
theorem norm_riemannZeta_one_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
      ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := by
  obtain ⟨C, hC_pos, hQ⟩ := gamma_ratio_bound_upper
  refine ⟨C, hC_pos, fun s hx0 hx1 him ↦ ?_⟩
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at him; simp at him; linarith
  have h1s0 : 1 - s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [this, abs_zero] at him; linarith
  have hG1s_ne : (1 - s).Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
    intro h0
    have hrefl := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
    rw [h0, zero_mul] at hrefl
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hpi (div_eq_zero_iff.mp hrefl.symm |>.resolve_right (by
      intro hsin; rw [Complex.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin; have := congrArg Complex.im hk; simp at this
      rw [this, abs_zero] at him; linarith))
  have hGs_ne : s.Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hfe : riemannZeta (1 - s) = (s.Gammaℝ / (1 - s).Gammaℝ) * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero h1s0, riemannZeta_def_of_ne_zero hs0,
      completedRiemannZeta_one_sub]
    field_simp [hG1s_ne, hGs_ne]
  have hpi_le1 : ‖(Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    have hexp : (-s / 2).re - (-(1 - s) / 2).re = 1 / 2 - s.re := by simp; ring
    rw [hexp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hratio_le : ‖s.Gammaℝ / (1 - s).Gammaℝ‖ ≤
      ‖Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)‖ := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hpi_le1
  have hQ_s : ‖Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)‖ ≤
      C * |s.im| ^ (s.re - 1 / 2) := by
    rcases le_or_gt 0 s.im with hy_nn | hy_neg
    · rw [abs_of_nonneg hy_nn] at him ⊢
      exact hQ s hx0 (by linarith) him
    · set s' : ℂ := (starRingEnd ℂ) s
      have hs'_re : s'.re = s.re := by simp [s']
      have hs'_im : s'.im = |s.im| := by simp [s', abs_of_neg hy_neg]
      have hconj_eq : ‖Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)‖ =
          ‖Complex.Gamma (s' / 2) / Complex.Gamma ((1 - s') / 2)‖ := by
        have h1 : s' / 2 = (starRingEnd ℂ) (s / 2) := by simp [s', map_ofNat]
        have h2 : (1 - s') / 2 = (starRingEnd ℂ) ((1 - s) / 2) := by simp [s', map_ofNat]
        rw [h1, h2, Complex.Gamma_conj, Complex.Gamma_conj, ← map_div₀, Complex.norm_conj]
      rw [hconj_eq, ← hs'_im, ← hs'_re]
      exact hQ s' (by rw [hs'_re]; exact hx0) (by rw [hs'_re]; linarith) (by rw [hs'_im]; exact him)
  calc ‖riemannZeta (1 - s)‖
      = ‖s.Gammaℝ / (1 - s).Gammaℝ‖ * ‖riemannZeta s‖ := by rw [hfe, norm_mul]
    _ ≤ ‖Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)‖ * ‖riemannZeta s‖ :=
        mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
    _ ≤ (C * |s.im| ^ (s.re - 1 / 2)) * ‖riemannZeta s‖ :=
        mul_le_mul_of_nonneg_right hQ_s (norm_nonneg _)

end ZetaFESymmetry


theorem OMA.solution :
    OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.H2 :=
  ⟨ZetaPolyGrowth.norm_riemannZeta_le_poly, ZetaFESymmetry.norm_riemannZeta_one_sub_le⟩
