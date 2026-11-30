import OMAStatements.S_mo_499573

open scoped ContDiff

namespace LimitCycleExample

open OMA.S_mo_499573

def radiusSq (x : Space 3) : ℝ := x 0 ^ 2 + x 1 ^ 2

def field (x : Space 3) : Space 3 :=
  ![2 * (1-radiusSq x) * x 0 - radiusSq x * x 1,
    2 * (1-radiusSq x) * x 1 + radiusSq x * x 0, -x 2]

lemma smooth : ContDiff ℝ ∞ field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [field, radiusSq] <;> fun_prop

def jac (x : Space 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 - 6*x 0^2 - 2*x 1^2 - 2*x 0*x 1, -(x 0^2) - 3*x 1^2 - 4*x 0*x 1, 0;
     3*x 0^2 + x 1^2 - 4*x 0*x 1, 2 - 2*x 0^2 - 6*x 1^2 + 2*x 0*x 1, 0;
     0, 0, -1]

lemma jacobian_eq (x : Space 3) : jacobian field x = jac x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [jacobian, field, radiusSq, jac, Pi.add_apply, Pi.single_apply,
      deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_fun_pow] <;>
    first | fun_prop | ring

open Polynomial in
lemma spectrum_real (x : Space 3) : (jacobian field x).charpoly.Splits := by
  have hp : (jac x).charpoly =
      (X-C (2-3*radiusSq x)) * (X-C (2-5*radiusSq x)) * (X-C (-1)) := by
    simp [Matrix.charpoly, Matrix.det_fin_three, jac,
      radiusSq, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  rw [jacobian_eq, hp]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)


noncomputable def circle (t : ℝ) : Space 3 := ![Real.cos t, Real.sin t, 0]

lemma radius_circle (t : ℝ) : radiusSq (circle t) = 1 := by
  simpa [radiusSq, circle, add_comm] using Real.sin_sq_add_cos_sq t

lemma circle_traj : IsPeriodicTrajectory field circle := by
  refine ⟨?_, ⟨2 * Real.pi, by positivity, ?_⟩, ⟨0, Real.pi, ?_⟩⟩
  · intro t i
    have hr : radiusSq ![Real.cos t, Real.sin t, 0] = 1 := radius_circle t
    fin_cases i <;> simp [field, circle, hr]
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t 0
  · intro t
    ext i
    fin_cases i <;> simp [circle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro h
    have h₀ := congrFun h 0
    norm_num [circle] at h₀

lemma mem_circle {x : Space 3} (hr : radiusSq x = 1) (hz : x 2 = 0) :
    x ∈ Set.range circle := by
  let w : ℂ := ⟨x 0, x 1⟩
  have hsq : ‖w‖^2 = 1 := by
    rw [Complex.sq_norm]
    change x 0 * x 0 + x 1 * x 1 = 1
    simpa [radiusSq, pow_two] using hr
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hne : w ≠ 0 := by intro e; simp [e] at hw
  refine ⟨w.arg, ?_⟩
  ext i
  fin_cases i
  · change Real.cos w.arg = x 0
    rw [Complex.cos_arg hne, hw, div_one]
  · change Real.sin w.arg = x 1
    rw [Complex.sin_arg, hw, div_one]
  · simpa [circle] using hz.symm

def energy (x : Space 3) : ℝ := (radiusSq x - 1)^2 + x 2 ^ 2

lemma energy_deriv {η : ℝ → Space 3}
    (h : ∀ t i, HasDerivAt (fun s => η s i) (field (η t) i) t) (t : ℝ) :
    HasDerivAt (fun s => energy (η s))
      (-8 * radiusSq (η t) * (radiusSq (η t) - 1)^2 - 2 * (η t 2)^2) t := by
  have hd := (((((h t 0).pow 2).add ((h t 1).pow 2)).sub_const 1).pow 2).add ((h t 2).pow 2)
  apply hd.congr_deriv
  simp [Pi.add_apply, Pi.pow_apply, radiusSq, field]
  ring

lemma periodic_energy_constant {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic w T) (hd : Antitone w) : w = fun _ => w 0 := by
  have same (a b : ℝ) (hab : a ≤ b) : w a = w b := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/T)
    have hbound := (div_lt_iff₀ hT).mp hn
    exact le_antisymm (calc
      w a = w (a + n*T) := (hp.nat_mul n a).symm
      _ ≤ w b := hd (by linarith)) (hd hab)
  funext t
  rcases le_total t 0 with h | h
  · exact same t 0 h
  · exact (same 0 t h).symm

lemma isolated_cycle : HasLimitCycle field := by
  refine ⟨circle, circle_traj, {x | 0 < radiusSq x}, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by unfold radiusSq; fun_prop)
  · rintro _ ⟨t, rfl⟩
    change 0 < radiusSq (circle t)
    rw [radius_circle]
    norm_num
  · rintro η ⟨hη, ⟨T, hT, hper⟩, _⟩ t (ht : 0 < radiusSq (η t))
    let w := fun s => energy (η s)
    have hp : Function.Periodic w T := fun s => congrArg energy (hper s)
    have hd : Antitone w := by
      apply antitone_of_deriv_nonpos (fun s => (energy_deriv hη s).differentiableAt)
      intro s
      rw [(energy_deriv hη s).deriv]
      have hrad : 0 ≤ radiusSq (η s) := by unfold radiusSq; positivity
      nlinarith only [mul_nonneg hrad (sq_nonneg (radiusSq (η s)-1)), sq_nonneg (η s 2)]
    have hc := periodic_energy_constant hT hp hd
    have de := (energy_deriv hη t).deriv
    change deriv w t = _ at de
    rw [hc, deriv_const] at de
    have hprod := mul_nonneg ht.le (sq_nonneg (radiusSq (η t)-1))
    have hzero : radiusSq (η t) * (radiusSq (η t)-1)^2 = 0 := by
      nlinarith only [de, hprod, sq_nonneg (η t 2)]
    have hh := (mul_eq_zero.mp hzero).resolve_left ht.ne'
    apply mem_circle
    · nlinarith [hh]
    · nlinarith [de,hzero,sq_nonneg (η t 2)]

end LimitCycleExample

open LimitCycleExample in
theorem OMA.solution : type_of% @OMA.S_mo_499573.main :=
  ⟨3, le_rfl, field, smooth, spectrum_real, isolated_cycle⟩
