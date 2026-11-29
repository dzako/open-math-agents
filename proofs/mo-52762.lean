import OMAStatements.S_mo_52762

/-!
# MathOverflow 52762: proof

We take `n = 2`. Write `ρ(y) = y₀² + y₁²`, `J y = (-y₁, y₀)`, `L(y) = log ρ(y)`, and let
`φ(y) = smoothTransition (4 ρ(y) - 1)` be a smooth cutoff, equal to `0` where `ρ ≤ 1/4` and to `1`
where `ρ ≥ 1/2`.

* Vector field: `f(y) = φ(y) (-L(y)³ y + L(y) J y)`. It is `C¹`: away from the origin every piece is
  smooth, and on the open set `ρ < 1/4` around the origin `f` vanishes identically. It vanishes at
  `0` and on the whole unit circle, for instance at `(1, 0)`.
* Lyapunov function: `V(y) = (ρ(y) - 1)²`, a polynomial with `V ≥ ‖y‖ - 3`, so `V → ∞` at infinity.
  Since `y · J y = 0`, its derivative along `f` is `V̇(y) = DV(y) f(y) = -4 φ ρ (ρ - 1) L³ ≤ 0`, as
  `log ρ` has the sign of `ρ - 1`. If `V̇(y) = 0` then `φ = 0`, `ρ = 0` (so again `φ = 0`), `ρ = 1`
  or `L = 0`, and in each case `f(y) = 0`.
* Solution: with `u = √(1 + t)` and `w = 1 / (2 u)`, put `x(t) = e^(w/2) (cos (u - 1), sin (u - 1))`.
  Along it `ρ = e^w ≥ 1`, so `φ = 1` and `L = w`; since `w' = -2 w³` and `(u - 1)' = w`, `x` solves
  `ẋ = f(x)` for `t ≥ 0`. It spirals towards the circle of equilibria while its angle `u - 1` tends
  to infinity: its first coordinate is `≥ 1` at the times `(2πk + 1)² - 1` and `≤ -1` at the times
  `(2πk + π + 1)² - 1`, so `x(t)` converges to no point at all.
-/

open Filter Topology

namespace OMA.P_mo_52762

/-- Squared Euclidean norm. -/
noncomputable def rho (y : Fin 2 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2

/-- Rotation by a quarter turn. -/
noncomputable def J (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-(y 1), y 0]

/-- Logarithm of the squared norm. -/
noncomputable def L (y : Fin 2 → ℝ) : ℝ := Real.log (rho y)

/-- Smooth cutoff: `0` where `rho ≤ 1/4`, `1` where `rho ≥ 1/2`. -/
noncomputable def cut (y : Fin 2 → ℝ) : ℝ := Real.smoothTransition (4 * rho y - 1)

/-- The vector field. -/
noncomputable def F (y : Fin 2 → ℝ) : Fin 2 → ℝ := cut y • ((-(L y) ^ 3) • y + L y • J y)

/-- The Lyapunov function. -/
noncomputable def V (y : Fin 2 → ℝ) : ℝ := (rho y - 1) ^ 2

/-- `u t = √(1 + t)`. -/
noncomputable def u (t : ℝ) : ℝ := Real.sqrt (1 + t)

/-- `w t = 1 / (2 √(1 + t))`, the value of `L` along the solution. -/
noncomputable def w (t : ℝ) : ℝ := 1 / (2 * u t)

/-- The solution. -/
noncomputable def X (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (w t / 2) * Real.cos (u t - 1), Real.exp (w t / 2) * Real.sin (u t - 1)]

lemma rho_nonneg (y : Fin 2 → ℝ) : 0 ≤ rho y := by unfold rho; positivity

lemma contDiff_rho : ContDiff ℝ 1 rho := by
  unfold rho; fun_prop

lemma contDiff_J : ContDiff ℝ 1 J := by
  refine contDiff_pi.2 (fun i => ?_)
  fin_cases i <;> simp [J] <;> fun_prop

lemma contDiff_V : ContDiff ℝ 1 V := by
  unfold V rho; fun_prop

lemma cut_eq_zero {y : Fin 2 → ℝ} (h : rho y ≤ 1 / 4) : cut y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `f` is `C¹`: smooth where `rho ≠ 0`, identically zero near the origin. -/
lemma contDiff_F : ContDiff ℝ 1 F := by
  refine contDiff_iff_contDiffAt.2 (fun y => ?_)
  by_cases h : rho y = 0
  · have hev : F =ᶠ[𝓝 y] fun _ => 0 := by
      have hopen : IsOpen {z : Fin 2 → ℝ | rho z < 1 / 4} :=
        isOpen_lt contDiff_rho.continuous continuous_const
      filter_upwards [hopen.mem_nhds (show rho y < 1 / 4 by rw [h]; norm_num)] with z hz
      simp [F, cut_eq_zero (le_of_lt hz)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hL : ContDiffAt ℝ 1 L y := contDiff_rho.contDiffAt.log h
    have hcut : ContDiffAt ℝ 1 cut y :=
      (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp y
        ((contDiff_const.mul contDiff_rho).sub contDiff_const).contDiffAt
    exact hcut.smul (((hL.pow 3).neg.smul contDiffAt_id).add (hL.smul contDiff_J.contDiffAt))

lemma F_zero : F 0 = 0 := by
  have : cut 0 = 0 := cut_eq_zero (by simp [rho])
  simp [F, this]

lemma F_one : F ![1, 0] = 0 := by
  have : L ![1, 0] = 0 := by simp [L, rho]
  simp [F, this]

lemma fderiv_V_apply (y v : Fin 2 → ℝ) :
    fderiv ℝ V y v = 2 * (rho y - 1) * (2 * y 0 * v 0 + 2 * y 1 * v 1) := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y := hasFDerivAt_apply 0 y
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y := hasFDerivAt_apply 1 y
  have h : HasFDerivAt V _ y := (((h0.pow 2).add (h1.pow 2)).sub_const 1).pow 2
  rw [h.fderiv]
  simp [rho]
  ring

/-- The derivative of `V` along `f`. -/
lemma Vdot_eq (y : Fin 2 → ℝ) :
    fderiv ℝ V y (F y) = -4 * (cut y * rho y * ((rho y - 1) * L y ^ 3)) := by
  rw [fderiv_V_apply]
  simp only [F, J, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  unfold rho
  ring

/-- `log ρ` has the sign of `ρ - 1`. -/
lemma key_nonneg (y : Fin 2 → ℝ) : 0 ≤ (rho y - 1) * L y ^ 3 := by
  rcases le_total 1 (rho y) with h | h
  · have : 0 ≤ L y := Real.log_nonneg h
    exact mul_nonneg (by linarith) (pow_nonneg this 3)
  · have hL : L y ≤ 0 := Real.log_nonpos (rho_nonneg y) h
    have : L y ^ 3 ≤ 0 := by nlinarith [sq_nonneg (L y)]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this

lemma Vdot_nonpos (y : Fin 2 → ℝ) : fderiv ℝ V y (F y) ≤ 0 := by
  rw [Vdot_eq]
  have h1 : 0 ≤ cut y := Real.smoothTransition.nonneg _
  have : 0 ≤ cut y * rho y * ((rho y - 1) * L y ^ 3) :=
    mul_nonneg (mul_nonneg h1 (rho_nonneg y)) (key_nonneg y)
  linarith

lemma Vdot_eq_zero (y : Fin 2 → ℝ) (h : fderiv ℝ V y (F y) = 0) : F y = 0 := by
  rw [Vdot_eq] at h
  have h4 : cut y * rho y * ((rho y - 1) * L y ^ 3) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · simp [F, h6]
    · simp [F, cut_eq_zero (show rho y ≤ 1 / 4 by rw [h6]; norm_num)]
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · have : L y = 0 := by simp [L, show rho y = 1 by linarith]
      simp [F, this]
    · have : L y = 0 := (pow_eq_zero_iff (by norm_num)).1 h6
      simp [F, this]

lemma norm_sq_le_rho (y : Fin 2 → ℝ) : ‖y‖ ^ 2 ≤ rho y := by
  have h : ‖y‖ ≤ Real.sqrt (rho y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [rho] <;> positivity
  calc ‖y‖ ^ 2 ≤ Real.sqrt (rho y) ^ 2 := by gcongr
    _ = rho y := Real.sq_sqrt (rho_nonneg y)

lemma V_ge (y : Fin 2 → ℝ) : ‖y‖ - 3 ≤ V y := by
  have h := norm_sq_le_rho y
  unfold V
  nlinarith [sq_nonneg (rho y - 3 / 2), sq_nonneg (‖y‖ - 1 / 2)]

/-- `V` is radially unbounded. -/
lemma tendsto_V : Tendsto V (cocompact (Fin 2 → ℝ)) atTop :=
  tendsto_atTop_mono (fun y => by linarith [V_ge y])
    (tendsto_atTop_add_const_right _ (-3) tendsto_norm_cocompact_atTop)

lemma u_pos {t : ℝ} (ht : 0 ≤ t) : 0 < u t := Real.sqrt_pos.2 (by linarith)

lemma w_nonneg (t : ℝ) : 0 ≤ w t := by unfold w u; positivity

lemma hasDerivAt_u {t : ℝ} (ht : 0 ≤ t) : HasDerivAt u (w t) t := by
  have h := ((hasDerivAt_id' t).const_add 1).sqrt (by linarith : (1 + t) ≠ 0)
  exact h

lemma hasDerivAt_w {t : ℝ} (ht : 0 ≤ t) : HasDerivAt w (-2 * w t ^ 3) t := by
  have hu := hasDerivAt_u ht
  have hpos := u_pos ht
  have h : HasDerivAt w _ t := (hasDerivAt_const t (1 : ℝ)).div (hu.const_mul 2) (by positivity)
  refine h.congr_deriv ?_
  simp only [w]
  field_simp
  ring

lemma hasDerivAt_X0 {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.exp (w s / 2) * Real.cos (u s - 1))
      (-(w t ^ 3) * (Real.exp (w t / 2) * Real.cos (u t - 1)) +
        w t * (-(Real.exp (w t / 2) * Real.sin (u t - 1)))) t := by
  have hr := ((hasDerivAt_w ht).div_const 2).exp
  have hc := ((hasDerivAt_u ht).sub_const 1).cos
  refine (hr.mul hc).congr_deriv ?_
  ring

lemma hasDerivAt_X1 {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.exp (w s / 2) * Real.sin (u s - 1))
      (-(w t ^ 3) * (Real.exp (w t / 2) * Real.sin (u t - 1)) +
        w t * (Real.exp (w t / 2) * Real.cos (u t - 1))) t := by
  have hr := ((hasDerivAt_w ht).div_const 2).exp
  have hc := ((hasDerivAt_u ht).sub_const 1).sin
  refine (hr.mul hc).congr_deriv ?_
  ring

lemma rho_X (t : ℝ) : rho (X t) = Real.exp (w t) := by
  have h2 : Real.exp (w t / 2) ^ 2 = Real.exp (w t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hsc := Real.sin_sq_add_cos_sq (u t - 1)
  simp only [rho, X, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.exp (w t / 2) * Real.cos (u t - 1)) ^ 2 + (Real.exp (w t / 2) * Real.sin (u t - 1)) ^ 2
      = Real.exp (w t / 2) ^ 2 * (Real.sin (u t - 1) ^ 2 + Real.cos (u t - 1) ^ 2) := by ring
    _ = Real.exp (w t) := by rw [hsc, mul_one, h2]

/-- Along the solution the cutoff is `1` and `L = w`. -/
lemma F_X (t : ℝ) : F (X t) = (-(w t) ^ 3) • X t + w t • J (X t) := by
  have hL : L (X t) = w t := by rw [L, rho_X, Real.log_exp]
  have hc : cut (X t) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [rho_X]
    have := Real.one_le_exp (w_nonneg t)
    linarith
  rw [F, hL, hc, one_smul]

lemma hasDerivAt_X {t : ℝ} (ht : 0 ≤ t) : HasDerivAt X (F (X t)) t := by
  rw [F_X, hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [X, J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta]
    exact hasDerivAt_X0 ht
  · simp only [X, J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.mk_one]
    exact hasDerivAt_X1 ht

lemma u_sq {a : ℝ} (ha : 0 ≤ a) : u (a ^ 2 - 1) = a := by
  simp only [u]
  rw [show 1 + (a ^ 2 - 1) = a ^ 2 by ring]
  exact Real.sqrt_sq ha

lemma X_even (k : ℕ) : 1 ≤ X ((k * (2 * Real.pi) + 1) ^ 2 - 1) 0 := by
  have hk : (0 : ℝ) ≤ k * (2 * Real.pi) + 1 := by positivity
  have hw := w_nonneg ((k * (2 * Real.pi) + 1) ^ 2 - 1)
  simp only [X, Matrix.cons_val_zero]
  rw [u_sq hk, add_sub_cancel_right, Real.cos_nat_mul_two_pi, mul_one]
  exact Real.one_le_exp (by linarith)

lemma X_odd (k : ℕ) : X ((k * (2 * Real.pi) + (Real.pi + 1)) ^ 2 - 1) 0 ≤ -1 := by
  have hk : (0 : ℝ) ≤ k * (2 * Real.pi) + (Real.pi + 1) := by positivity
  have hw := w_nonneg ((k * (2 * Real.pi) + (Real.pi + 1)) ^ 2 - 1)
  simp only [X, Matrix.cons_val_zero]
  rw [u_sq hk, show (k : ℝ) * (2 * Real.pi) + (Real.pi + 1) - 1 = k * (2 * Real.pi) + Real.pi by ring,
    Real.cos_nat_mul_two_pi_add_pi, mul_neg_one]
  have := Real.one_le_exp (show 0 ≤ w ((k * (2 * Real.pi) + (Real.pi + 1)) ^ 2 - 1) / 2 by linarith)
  linarith

lemma le_time (k : ℕ) {c : ℝ} (hc : 1 ≤ c) : (k : ℝ) ≤ (k * (2 * Real.pi) + c) ^ 2 - 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (0 : ℝ) ≤ k * (2 * Real.pi) := by positivity
  have h6 : 6 * (k : ℝ) ≤ k * (2 * Real.pi) := by
    nlinarith [mul_nonneg hk (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 3)]
  nlinarith [mul_nonneg hA (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ c + 1),
    sq_nonneg ((k : ℝ) * (2 * Real.pi))]

/-- The solution converges to no point. -/
lemma not_tendsto_X (p : Fin 2 → ℝ) : ¬ Tendsto X atTop (𝓝 p) := by
  intro h
  have h0 : Tendsto (fun t => X t 0) atTop (𝓝 (p 0)) := ((continuous_apply 0).tendsto p).comp h
  have hf1 : ∃ᶠ t in atTop, X t 0 ∈ Set.Ici (1 : ℝ) := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨k, hk⟩ := exists_nat_ge a
    exact ⟨_, le_trans hk (le_time k le_rfl), X_even k⟩
  have hf2 : ∃ᶠ t in atTop, X t 0 ∈ Set.Iic (-1 : ℝ) := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨k, hk⟩ := exists_nat_ge a
    exact ⟨_, le_trans hk (le_time k (by linarith [Real.pi_pos])), X_odd k⟩
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto hf1 h0
  have h2 := isClosed_Iic.mem_of_frequently_of_tendsto hf2 h0
  simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2
  linarith

end OMA.P_mo_52762

open OMA.P_mo_52762 in
theorem OMA.solution : type_of% @OMA.S_mo_52762.main := by
  refine ⟨2, F, V, X, contDiff_F, ⟨0, ![1, 0], ?_, F_zero, F_one⟩, contDiff_V, Vdot_nonpos,
    Vdot_eq_zero, tendsto_V, fun t ht => (hasDerivAt_X ht).hasDerivWithinAt, ?_⟩
  · intro h
    have := congr_fun h 0
    simp at this
  · rintro ⟨p, -, hp⟩
    exact not_tendsto_X p hp
