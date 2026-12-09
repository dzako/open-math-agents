import OMAStatements.S_mo_394533

/-!
# Disproof of `mo-394533` (Higher Airy functions asymptotics)

Proves `¬ type_of% @OMA.S_mo_394533.main`: the conjectured WKB prefactor exponent `β = a / (2n)`
in `OMA.S_mo_394533.profile` is incorrect for `n ≥ 3` (the true WKB prefactor for
`f^(n)(x) = (-1)^n x^a f(x)` has exponent `(n - 1) a / (2n)`).

At `(n, a) = (3, 3)`, the ODE is `f'''(x) = -x^3 f(x)` and `profile 3 3 x = x^(-1/2) exp(-x^2 / 2)`.
Setting `g(x) = exp(x^2 / 2) f(x)` (so `g(x) ∼ x^(-1/2)`), we introduce two explicit combinations:
- `H(x) = g''(x)/x - (3 - 1/x^2) g'(x) + (3x - 3/x + 2/x^3) g(x)`, whose derivative via the ODE is
  `H'(x) = (3/x^2 - 6/x^4) g(x) ≤ 6/x^2`, making `H(x) + 6/x` antitone and hence `H(x) ≤ C₁`;
- `P(x) = g'(x)/x - (3 - 2/x^2) g(x)`, whose derivative is
  `P'(x) = H(x) - (3x - 3/x + 6/x^3) g(x) ≤ C₁ - √x ≤ -1` for large `x`, making `P(x) + x`
  antitone so `P(x) → -∞`;
- hence `g'(x) ≤ -x ≤ -1` for large `x`, making `g(x) + x` antitone and forcing `g` negative,
  contradicting `g(x) > 0`.
-/

open Filter Set
open scoped Topology

namespace OMA.D_mo_394533

open OMA.S_mo_394533

private lemma profile_three_three {x : ℝ} (hx : 0 < x) :
    profile 3 3 x = (Real.sqrt x)⁻¹ * (Real.exp (x ^ 2 / 2))⁻¹ := by
  unfold profile
  have h1 : -((3 : ℝ) / (2 * ((3 : ℕ) : ℝ))) = -(1 / 2 : ℝ) := by norm_num
  have h2 : (1 : ℝ) + 3 / ((3 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1, h2, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show -(x ^ 2) / ((2 : ℕ) : ℝ) = -(x ^ 2 / ((2 : ℕ) : ℝ)) by ring, Real.exp_neg]

private lemma iteratedDerivWithin_three_eq {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin 3 f (Set.Ioi 0) x = deriv (deriv (deriv f)) x := by
  have hmem : x ∈ Set.Ioi (0 : ℝ) := hx
  have h1 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDerivWithin 1 f (Set.Ioi 0) y = deriv f y := fun y hy => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero, derivWithin_of_isOpen isOpen_Ioi hy]
  have h2 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDerivWithin 2 f (Set.Ioi 0) y = deriv (deriv f) y :=
    fun y hy => by
      rw [iteratedDerivWithin_succ, derivWithin_of_isOpen isOpen_Ioi hy]
      have hev : iteratedDerivWithin 1 f (Set.Ioi 0) =ᶠ[𝓝 y] deriv f :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) h1
      exact hev.deriv_eq
  rw [iteratedDerivWithin_succ, derivWithin_of_isOpen isOpen_Ioi hmem]
  have hev : iteratedDerivWithin 2 f (Set.Ioi 0) =ᶠ[𝓝 x] deriv (deriv f) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hmem) h2
  exact hev.deriv_eq

private lemma antitone_Ici_of_hasDerivAt_nonpos {u u' : ℝ → ℝ} {R : ℝ}
    (hderiv : ∀ x ≥ R, HasDerivAt u (u' x) x)
    (hnonpos : ∀ x ≥ R, u' x ≤ 0) :
    ∀ x ≥ R, u x ≤ u R := by
  have hanti : AntitoneOn u (Set.Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici R)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hge : R ≤ x := interior_subset hx
      rw [(hderiv x hge).deriv]
      exact hnonpos x hge
  intro x hx
  exact hanti Set.self_mem_Ici hx hx

private theorem disproof_main : ¬ type_of% @OMA.S_mo_394533.main := by
  intro hmain
  obtain ⟨f, ⟨hf_c3, hf_ode, hf_asymp⟩, _⟩ := hmain 3 (by decide) 3 (by norm_num)
  let f1 : ℝ → ℝ := deriv f
  let f2 : ℝ → ℝ := deriv f1
  let f3 : ℝ → ℝ := deriv f2
  -- Extract HasDerivAt for f, f1, f2 on (0, ∞) and rewrite ODE
  have hf1_c2 : ContDiffOn ℝ (2 : ℕ) f1 (Set.Ioi 0) :=
    hf_c3.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf2_c1 : ContDiffOn ℝ (1 : ℕ) f2 (Set.Ioi 0) :=
    hf1_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_hd1 : ∀ x > (0 : ℝ), HasDerivAt f (f1 x) x := by
    intro x hx
    exact ((hf_c3.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hf_hd2 : ∀ x > (0 : ℝ), HasDerivAt f1 (f2 x) x := by
    intro x hx
    exact ((hf1_c2.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hf_hd3 : ∀ x > (0 : ℝ), HasDerivAt f2 (f3 x) x := by
    intro x hx
    exact ((hf2_c1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hf_ode' : ∀ x > (0 : ℝ), f3 x = -(x ^ 3) * f x := by
    intro x hx
    have h := hf_ode x hx
    rw [iteratedDerivWithin_three_eq hx] at h
    have hrp : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrp] at h
    dsimp only [f3, f2, f1]
    linarith [show (-1 : ℝ) ^ 3 * x ^ 3 * f x = -(x ^ 3) * f x by ring]
  -- Define g(x) = exp(x^2 / 2) * f(x) and its exact first two derivatives g1, g2
  let E : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2)
  let g : ℝ → ℝ := fun x => E x * f x
  let g1 : ℝ → ℝ := fun x => E x * (f1 x + x * f x)
  let g2 : ℝ → ℝ := fun x => E x * (f2 x + 2 * x * f1 x + (x ^ 2 + 1) * f x)
  have hE_hd : ∀ x : ℝ, HasDerivAt E (x * E x) x := by
    intro x
    have h : HasDerivAt E (Real.exp (x ^ 2 / 2) * (↑2 * x ^ (2 - 1) / 2)) x :=
      ((hasDerivAt_pow 2 x).div_const 2).exp
    exact h.congr_deriv (by dsimp only [E]; norm_num; ring)
  have hg_hd1 : ∀ x > (0 : ℝ), HasDerivAt g (g1 x) x := by
    intro x hx
    have h : HasDerivAt g (x * E x * f x + E x * f1 x) x := (hE_hd x).mul (hf_hd1 x hx)
    exact h.congr_deriv (by dsimp only [g1]; ring)
  have hg_hd2 : ∀ x > (0 : ℝ), HasDerivAt g1 (g2 x) x := by
    intro x hx
    have hinner : HasDerivAt (fun t => f1 t + t * f t) (f2 x + (1 * f x + x * f1 x)) x :=
      (hf_hd2 x hx).add ((hasDerivAt_id x).mul (hf_hd1 x hx))
    have h : HasDerivAt g1 (x * E x * (f1 x + x * f x) + E x * (f2 x + (1 * f x + x * f1 x))) x :=
      (hE_hd x).mul hinner
    exact h.congr_deriv (by dsimp only [g2]; ring)
  have hg_hd3 : ∀ x > (0 : ℝ),
      HasDerivAt g2 (3 * x * g2 x - 3 * (x ^ 2 - 1) * g1 x - 3 * x * g x) x := by
    intro x hx
    have hterm1 : HasDerivAt (fun t => 2 * t * f1 t) (2 * f1 x + 2 * x * f2 x) x := by
      have h : HasDerivAt (fun t => 2 * t * f1 t) (2 * 1 * f1 x + 2 * x * f2 x) x :=
        ((hasDerivAt_id x).const_mul 2).mul (hf_hd2 x hx)
      exact h.congr_deriv (by ring)
    have hterm2 : HasDerivAt (fun t => (t ^ 2 + 1) * f t) (2 * x * f x + (x ^ 2 + 1) * f1 x) x := by
      have h : HasDerivAt (fun t => (t ^ 2 + 1) * f t) (↑2 * x ^ (2 - 1) * f x + (x ^ 2 + 1) * f1 x) x :=
        ((hasDerivAt_pow 2 x).add_const 1).mul (hf_hd1 x hx)
      exact h.congr_deriv (by norm_num)
    have hinner : HasDerivAt (fun t => f2 t + 2 * t * f1 t + (t ^ 2 + 1) * f t)
        (f3 x + (2 * f1 x + 2 * x * f2 x) + (2 * x * f x + (x ^ 2 + 1) * f1 x)) x :=
      ((hf_hd3 x hx).add hterm1).add hterm2
    have h : HasDerivAt g2
        (x * E x * (f2 x + 2 * x * f1 x + (x ^ 2 + 1) * f x) +
          E x * (f3 x + (2 * f1 x + 2 * x * f2 x) + (2 * x * f x + (x ^ 2 + 1) * f1 x))) x :=
      (hE_hd x).mul hinner
    exact h.congr_deriv (by rw [hf_ode' x hx]; dsimp only [g2, g1, g]; ring)
  -- Define H and P and compute their exact derivatives
  let H : ℝ → ℝ := fun x => g2 x / x - (3 - 1 / x ^ 2) * g1 x + (3 * x - 3 / x + 2 / x ^ 3) * g x
  let P : ℝ → ℝ := fun x => g1 x / x - (3 - 2 / x ^ 2) * g x
  have hH_hd : ∀ x > (0 : ℝ), HasDerivAt H ((3 / x ^ 2 - 6 / x ^ 4) * g x) x := by
    intro x hx
    have hxne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t => g2 t / t)
        (((3 * x * g2 x - 3 * (x ^ 2 - 1) * g1 x - 3 * x * g x) * x - g2 x * 1) / x ^ 2) x :=
      (hg_hd3 x hx).div (hasDerivAt_id x) hxne
    have hc1 : HasDerivAt (fun t : ℝ => 3 - 1 / t ^ 2) (2 / x ^ 3) x := by
      have h := (hasDerivAt_const x (3 : ℝ)).sub
        ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hxne))
      exact h.congr_deriv (by field_simp [hxne]; ring)
    have h2 : HasDerivAt (fun t => (3 - 1 / t ^ 2) * g1 t)
        ((2 / x ^ 3) * g1 x + (3 - 1 / x ^ 2) * g2 x) x :=
      hc1.mul (hg_hd2 x hx)
    have hc2 : HasDerivAt (fun t : ℝ => 3 * t - 3 / t + 2 / t ^ 3)
        (3 + 3 / x ^ 2 - 6 / x ^ 4) x := by
      have ha := (hasDerivAt_id x).const_mul 3
      have hb := (hasDerivAt_const x (3 : ℝ)).div (hasDerivAt_id x) hxne
      have hc := (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hxne)
      have h := (ha.sub hb).add hc
      exact h.congr_deriv (by dsimp only [id]; field_simp [hxne]; ring)
    have h3 : HasDerivAt (fun t => (3 * t - 3 / t + 2 / t ^ 3) * g t)
        ((3 + 3 / x ^ 2 - 6 / x ^ 4) * g x + (3 * x - 3 / x + 2 / x ^ 3) * g1 x) x :=
      hc2.mul (hg_hd1 x hx)
    have htot : HasDerivAt H _ x := (h1.sub h2).add h3
    exact htot.congr_deriv (by field_simp [hxne]; ring)
  have hP_hd : ∀ x > (0 : ℝ), HasDerivAt P (H x - (3 * x - 3 / x + 6 / x ^ 3) * g x) x := by
    intro x hx
    have hxne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t => g1 t / t) ((g2 x * x - g1 x * 1) / x ^ 2) x :=
      (hg_hd2 x hx).div (hasDerivAt_id x) hxne
    have hc : HasDerivAt (fun t : ℝ => 3 - 2 / t ^ 2) (4 / x ^ 3) x := by
      have h := (hasDerivAt_const x (3 : ℝ)).sub
        ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hxne))
      exact h.congr_deriv (by field_simp [hxne]; ring)
    have h2 : HasDerivAt (fun t => (3 - 2 / t ^ 2) * g t)
        ((4 / x ^ 3) * g x + (3 - 2 / x ^ 2) * g1 x) x :=
      hc.mul (hg_hd1 x hx)
    have htot : HasDerivAt P _ x := h1.sub h2
    exact htot.congr_deriv (by dsimp only [H]; field_simp [hxne]; ring)
  -- Extract eventual two-sided bound 1 / (2 √x) ≤ g x ≤ 2 / √x from f ∼ profile 3 3
  have hg_ev : ∃ R : ℝ, 2 ≤ R ∧ ∀ x ≥ R,
      1 / (2 * Real.sqrt x) ≤ g x ∧ g x ≤ 2 / Real.sqrt x := by
    have hlo : ∀ᶠ x in atTop, ‖f x - profile 3 3 x‖ ≤ (1 / 2 : ℝ) * ‖profile 3 3 x‖ :=
      hf_asymp.isLittleO.bound (by norm_num)
    obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hlo
    refine ⟨max R0 2, le_max_right _ _, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := by linarith
    have hbd := hR0 x (le_trans (le_max_left _ _) hx)
    rw [profile_three_three hxpos] at hbd
    have hprof_pos : 0 < (Real.sqrt x)⁻¹ * (Real.exp (x ^ 2 / 2))⁻¹ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hprof_pos, abs_le] at hbd
    have hEpos : 0 < E x := Real.exp_pos _
    have hprod_lo : (1 / 2 : ℝ) * ((Real.sqrt x)⁻¹ * (E x)⁻¹) ≤ f x := by linarith [hbd.1]
    have hprod_hi : f x ≤ (3 / 2 : ℝ) * ((Real.sqrt x)⁻¹ * (E x)⁻¹) := by linarith [hbd.2]
    have hmul_lo := mul_le_mul_of_nonneg_left hprod_lo hEpos.le
    have hmul_hi := mul_le_mul_of_nonneg_left hprod_hi hEpos.le
    have hEcancel : E x * ((Real.sqrt x)⁻¹ * (E x)⁻¹) = (Real.sqrt x)⁻¹ := by
      field_simp [hEpos.ne']
    have hlo' : (1 / 2 : ℝ) * (Real.sqrt x)⁻¹ ≤ g x := by
      dsimp only [g]
      calc (1 / 2 : ℝ) * (Real.sqrt x)⁻¹
          = E x * ((1 / 2 : ℝ) * ((Real.sqrt x)⁻¹ * (E x)⁻¹)) := by
            rw [← mul_left_comm, hEcancel]
        _ ≤ E x * f x := hmul_lo
    have hhi' : g x ≤ (3 / 2 : ℝ) * (Real.sqrt x)⁻¹ := by
      dsimp only [g]
      calc E x * f x
          ≤ E x * ((3 / 2 : ℝ) * ((Real.sqrt x)⁻¹ * (E x)⁻¹)) := hmul_hi
        _ = (3 / 2 : ℝ) * (Real.sqrt x)⁻¹ := by
            rw [← mul_left_comm, hEcancel]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    refine ⟨?_, ?_⟩
    · rw [show 1 / (2 * Real.sqrt x) = (1 / 2 : ℝ) * (Real.sqrt x)⁻¹ by field_simp [hsqrt_pos.ne']]
      exact hlo'
    · calc g x ≤ (3 / 2 : ℝ) * (Real.sqrt x)⁻¹ := hhi'
        _ ≤ 2 * (Real.sqrt x)⁻¹ := by nlinarith [inv_pos.mpr hsqrt_pos]
        _ = 2 / Real.sqrt x := by rw [div_eq_mul_inv]
  obtain ⟨R, hR2, hg_bd⟩ := hg_ev
  -- Step 1: H(x) + 6/x is antitone on [R, ∞), so H(x) ≤ C1 := H R + 6 / R
  let C1 : ℝ := H R + 6 / R
  have hH_le : ∀ x ≥ R, H x ≤ C1 := by
    have hanti := antitone_Ici_of_hasDerivAt_nonpos (R := R)
      (u := fun x => H x + 6 / x)
      (u' := fun x => (3 / x ^ 2 - 6 / x ^ 4) * g x - 6 / x ^ 2)
      (fun x hx => by
        have hxpos : 0 < x := by linarith
        have hd := (hH_hd x hxpos).add
          ((hasDerivAt_const x (6 : ℝ)).div (hasDerivAt_id x) hxpos.ne')
        exact hd.congr_deriv (by dsimp only [id]; field_simp [hxpos.ne']; ring))
      (fun x hx => by
        have hx2 : 2 ≤ x := by linarith
        have hxpos : 0 < x := by linarith
        have hgx := hg_bd x hx
        have hsqrt1 : 1 ≤ Real.sqrt x := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hgx_le2 : g x ≤ 2 := by
          have : 2 / Real.sqrt x ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith [hgx.2]
        have hgx_pos : 0 ≤ g x := le_trans (by positivity) hgx.1
        have h1 : (3 / x ^ 2 - 6 / x ^ 4) * g x ≤ (3 / x ^ 2) * g x := by
          have : 0 ≤ 6 / x ^ 4 := by positivity
          nlinarith
        have h2 : (3 / x ^ 2) * g x ≤ (3 / x ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hgx_le2 (by positivity)
        linarith [show (3 / x ^ 2) * 2 = 6 / x ^ 2 by ring])
    intro x hx
    have hxpos : 0 < x := by linarith
    have h1 := hanti x hx
    have h2 : 0 < 6 / x := by positivity
    dsimp only [C1]
    linarith
  -- Step 2: P(x) + x is antitone on [R1, ∞), so P(x) ≤ P R1 + R1 - x
  let R1 : ℝ := max R ((max 0 C1 + 1) ^ 2)
  have hR1_ge : R ≤ R1 := le_max_left _ _
  have hP_le : ∀ x ≥ R1, P x ≤ P R1 + R1 - x := by
    have hanti := antitone_Ici_of_hasDerivAt_nonpos (R := R1)
      (u := fun x => P x + x)
      (u' := fun x => H x - (3 * x - 3 / x + 6 / x ^ 3) * g x + 1)
      (fun x hx => (hP_hd x (by linarith)).add (hasDerivAt_id x))
      (fun x hx => by
        have hxR : R ≤ x := le_trans hR1_ge hx
        have hx2 : 2 ≤ x := by linarith
        have hxpos : 0 < x := by linarith
        have hcoef : 2 * x ≤ 3 * x - 3 / x + 6 / x ^ 3 := by
          have h3x : 3 / x ≤ x := by rw [div_le_iff₀ hxpos]; nlinarith
          have h6 : 0 ≤ 6 / x ^ 3 := by positivity
          linarith
        have hgx := (hg_bd x hxR).1
        have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
        have hprod : Real.sqrt x ≤ (3 * x - 3 / x + 6 / x ^ 3) * g x := by
          calc Real.sqrt x = (2 * x) * (1 / (2 * Real.sqrt x)) := by
                have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
                field_simp [hsqrt_pos.ne']
                linarith
            _ ≤ (3 * x - 3 / x + 6 / x ^ 3) * g x :=
                mul_le_mul hcoef hgx (by positivity) (by linarith)
        have hsqrt_ge : max 0 C1 + 1 ≤ Real.sqrt x := by
          have hsq : (max 0 C1 + 1) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
          have hnn : 0 ≤ max 0 C1 + 1 := by linarith [le_max_left (0 : ℝ) C1]
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hsq
        have hH := hH_le x hxR
        linarith [le_max_right (0 : ℝ) C1])
    intro x hx
    have := hanti x hx
    linarith
  -- Step 3: g(x) + x is antitone on [R2, ∞), forcing g negative at x0 = R2 + g R2 + 1
  let R2 : ℝ := max R1 (P R1 + R1 + 7)
  have hR2_ge1 : R1 ≤ R2 := le_max_left _ _
  have hR2_geR : R ≤ R2 := le_trans hR1_ge hR2_ge1
  have hg_anti : ∀ x ≥ R2, g x + x ≤ g R2 + R2 :=
    antitone_Ici_of_hasDerivAt_nonpos (R := R2)
      (u := fun x => g x + x)
      (u' := fun x => g1 x + 1)
      (fun x hx => (hg_hd1 x (by linarith)).add (hasDerivAt_id x))
      (fun x hx => by
        have hxR1 : R1 ≤ x := le_trans hR2_ge1 hx
        have hxR : R ≤ x := le_trans hR2_geR hx
        have hx2 : 2 ≤ x := by linarith
        have hxpos : 0 < x := by linarith
        have hPx : P x ≤ -7 := by
          have h1 := hP_le x hxR1
          have h2 : P R1 + R1 + 7 ≤ x := le_trans (le_max_right _ _) hx
          linarith
        have hgx := hg_bd x hxR
        have hsqrt1 : 1 ≤ Real.sqrt x := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hgx_le2 : g x ≤ 2 := by
          have : 2 / Real.sqrt x ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith [hgx.2]
        have hgx_nn : 0 ≤ g x := le_trans (by positivity) hgx.1
        have hterm : (3 - 2 / x ^ 2) * g x ≤ 6 := by
          have hle3 : 3 - 2 / x ^ 2 ≤ 3 := by linarith [show (0 : ℝ) ≤ 2 / x ^ 2 by positivity]
          nlinarith
        have hg1_div : g1 x / x ≤ -1 := by
          have : g1 x / x = P x + (3 - 2 / x ^ 2) * g x := by dsimp only [P]; ring
          linarith
        have hg1_le : g1 x ≤ -x := by
          have := (div_le_iff₀ hxpos).mp hg1_div
          linarith
        linarith)
  have hgR2_pos : 0 < g R2 := lt_of_lt_of_le (by positivity) (hg_bd R2 hR2_geR).1
  let x0 : ℝ := R2 + g R2 + 1
  have hx0_ge : R2 ≤ x0 := by dsimp only [x0]; linarith
  have hneg : g x0 ≤ -1 := by
    have := hg_anti x0 hx0_ge
    dsimp only [x0] at this
    linarith
  have hpos : 0 < g x0 := lt_of_lt_of_le (by positivity) (hg_bd x0 (le_trans hR2_geR hx0_ge)).1
  linarith

end OMA.D_mo_394533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) :=
  OMA.D_mo_394533.disproof_main
