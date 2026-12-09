import OMAStatements.S_mo_330359
import Mathlib

namespace MO330359P

lemma const_on {g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt g 0 x) :
    ∀ x, 0 < x → g x = g 1 := by
  intro x hx
  exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (h y hy).deriv) hx (show (0:ℝ) < 1 by norm_num)

lemma forward (f f' f'' : ℝ → ℝ)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x)
    (hode : ∀ x, 0 < x → x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x = x ^ 2 - 3 * x + 1)
    (h1 : f 1 = 1) (h2 : f'' 1 = Real.exp 1) : ∀ x, 0 < x → f x = OMA.S_mo_330359.L x := by
  have hf'1 : f' 1 = Real.exp 1 + 1 := by
    have := hode 1 one_pos
    rw [h2] at this
    linarith
  -- W x = x * exp(-x) * (f' x - f x) + exp(-x) * (x^2 - x) is constant
  set W : ℝ → ℝ := fun x => x * Real.exp (-x) * (f' x - f x) + Real.exp (-x) * (x * x - x) with hW
  have hWd : ∀ x, 0 < x → HasDerivAt W 0 x := by
    intro x hx
    have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h1' := ((hasDerivAt_id x).mul he).mul ((hd x hx).2.sub (hd x hx).1)
    have h2' := he.mul (((hasDerivAt_id x).mul (hasDerivAt_id x)).sub (hasDerivAt_id x))
    have := h1'.add h2'
    refine this.congr_deriv ?_
    have := hode x hx
    simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    have e : Real.exp (-x) * (x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x - (x ^ 2 - 3 * x + 1)) = 0 := by
      rw [this]; ring
    linear_combination e
  have hW1 : W 1 = 1 := by
    simp only [hW, hf'1, h1]
    rw [Real.exp_neg]
    field_simp
    ring
  have hWx : ∀ x, 0 < x → W x = 1 := fun x hx => (const_on hWd x hx).trans hW1
  set V : ℝ → ℝ := fun x => Real.exp (-x) * f x - Real.log x - x * Real.exp (-x) with hV
  have hVd : ∀ x, 0 < x → HasDerivAt V 0 x := by
    intro x hx
    have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have := ((he.mul (hd x hx).1).sub (Real.hasDerivAt_log hx.ne')).sub ((hasDerivAt_id x).mul he)
    refine this.congr_deriv ?_
    have hw := hWx x hx
    simp only [hW] at hw
    simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    field_simp
    linear_combination hw
  have hV1 : V 1 = 0 := by
    simp only [hV, h1, Real.log_one]
    ring
  intro x hx
  have hv := (const_on hVd x hx).trans hV1
  simp only [hV] at hv
  unfold OMA.S_mo_330359.L
  have hpos : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have : f x = Real.exp x * (Real.exp (-x) * f x) := by
    rw [← mul_assoc, mul_comm (Real.exp x), hpos, one_mul]
  rw [this]
  have : Real.exp (-x) * f x = Real.log x + x * Real.exp (-x) := by linarith
  rw [this]
  linear_combination x * hpos

noncomputable def L1 (x : ℝ) : ℝ := 1 + Real.exp x * Real.log x + Real.exp x / x
noncomputable def L2 (x : ℝ) : ℝ :=
  Real.exp x * Real.log x + 2 * (Real.exp x / x) - Real.exp x / x ^ 2

lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt OMA.S_mo_330359.L (L1 x) x := by
  have := (hasDerivAt_id x).add ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))
  refine this.congr_deriv ?_
  simp only [L1]
  field_simp
  ring

lemma hasDerivAt_L1 {x : ℝ} (hx : 0 < x) : HasDerivAt L1 (L2 x) x := by
  have := ((hasDerivAt_const x (1:ℝ)).add ((Real.hasDerivAt_exp x).mul
    (Real.hasDerivAt_log hx.ne'))).add ((Real.hasDerivAt_exp x).div (hasDerivAt_id x) hx.ne')
  have h : HasDerivAt ((fun _ => (1:ℝ)) + Real.exp * Real.log + Real.exp / id) (L2 x) x :=
    this.congr_deriv (by simp only [L2, id_eq]; field_simp; ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => by simp [L1]))

lemma backward (f f' f'' : ℝ → ℝ)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x)
    (hL : ∀ x, 0 < x → f x = OMA.S_mo_330359.L x) :
    ((∀ x, 0 < x → x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x = x ^ 2 - 3 * x + 1) ∧
          f 1 = 1 ∧ f'' 1 = Real.exp 1) := by
  have hf' : ∀ x, 0 < x → f' x = L1 x := by
    intro x hx
    have hev : f =ᶠ[nhds x] OMA.S_mo_330359.L :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy => hL y hy)
    exact (hd x hx).1.unique ((hasDerivAt_L hx).congr_of_eventuallyEq hev)
  have hf'' : ∀ x, 0 < x → f'' x = L2 x := by
    intro x hx
    have hev : f' =ᶠ[nhds x] L1 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy => hf' y hy)
    exact (hd x hx).2.unique ((hasDerivAt_L1 hx).congr_of_eventuallyEq hev)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hf'' x hx, hf' x hx, hL x hx]
    simp only [L1, L2, OMA.S_mo_330359.L]
    field_simp
    ring
  · rw [hL 1 one_pos]; simp [OMA.S_mo_330359.L]
  · rw [hf'' 1 one_pos]; simp [L2]; ring

end MO330359P

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hd
  constructor
  · rintro ⟨hode, h1, h2⟩
    exact MO330359P.forward f f' f'' hd hode h1 h2
  · intro hL
    exact MO330359P.backward f f' f'' hd hL
