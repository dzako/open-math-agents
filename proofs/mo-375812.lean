import OMAStatements.S_mo_375812
import Mathlib

/-! `f z = exp (re z + 2 arctan (im z) i)`: the map `z ↦ re z + 2 arctan (im z) i` is a continuous
injection onto the open strip `|im| < π`, on which `exp` is injective with image the slit plane
(inverse: `Complex.log`). The slit plane is dense and is not closed (it misses `0`), while a proper
map has a closed range. -/

theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  have hI : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
    intro a b
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hR : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
    intro a b
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hb : ∀ t : ℝ, -Real.pi < 2 * Real.arctan t ∧ 2 * Real.arctan t < Real.pi := by
    intro t
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor
    · linarith
    · linarith
  have hd : Dense Complex.slitPlane := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx : x ∈ Complex.slitPlane
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
    · have him : x.im = 0 := by
        by_contra h
        exact hx (Complex.mem_slitPlane_iff.2 (Or.inr h))
      have e1 : (x + ((r / 2 : ℝ) : ℂ) * Complex.I).im = r / 2 := by
        rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, him, zero_add]
      have e2 : ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ = r / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      refine ⟨x + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, e2]
        linarith
      · rw [e1]
        exact ne_of_gt (by linarith)
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, ∀ z, f z =
      Complex.exp ((z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hcont : Continuous f := by
    have hfe : f = fun z : ℂ =>
        Complex.exp ((z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * Complex.I) := funext hf
    rw [hfe]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_arctan.comp Complex.continuous_im))).mul
          continuous_const))
  have hinj : Function.Injective f := by
    intro z w h
    rw [hf z, hf w] at h
    have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [hI]; exact (hb _).1)
      (by rw [hI]; exact (hb _).2.le) (by rw [hI]; exact (hb _).1)
      (by rw [hI]; exact (hb _).2.le) h
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    rw [hR, hR] at h3
    rw [hI, hI] at h4
    exact Complex.ext h3 (Real.arctan_injective (by linarith))
  have hrange : Set.range f = Complex.slitPlane := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      rw [hf z, Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, Complex.exp_ne_zero _⟩
      rw [← Complex.log_im, Complex.log_exp (by rw [hI]; exact (hb _).1)
        (by rw [hI]; exact (hb _).2.le), hI]
      exact ne_of_lt (hb _).2
    · intro hw
      obtain ⟨h1, h2⟩ := Complex.mem_slitPlane_iff_arg.1 hw
      have h3 : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) h1
      have h4 := Complex.neg_pi_lt_arg w
      have e : 2 * Real.arctan (Real.tan (w.arg / 2)) = w.arg := by
        rw [Real.arctan_tan (by linarith) (by linarith)]
        ring
      have e2 : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w :=
        Complex.exp_log h2
      refine ⟨⟨Real.log ‖w‖, Real.tan (w.arg / 2)⟩, ?_⟩
      rw [hf]
      show Complex.exp (((Real.log ‖w‖ : ℝ) : ℂ) +
        ((2 * Real.arctan (Real.tan (w.arg / 2)) : ℝ) : ℂ) * Complex.I) = w
      rw [e]
      exact e2
  have hdr : DenseRange f := by
    show Dense (Set.range f)
    rw [hrange]
    exact hd
  refine ⟨f, hcont, hinj, hdr, hrange, ?_⟩
  intro hp
  have hc : IsClosed (Set.range f) := hp.isClosedMap.isClosed_range
  rw [hrange] at hc
  have hu : Complex.slitPlane = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact Complex.zero_notMem_slitPlane (by
    rw [hu]
    exact Set.mem_univ _)
