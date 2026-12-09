import OMAStatements.S_mo_323422
import Mathlib

namespace OMA.Aux323422

theorem key (D a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    c / a * D = c * (D * (2 / c / (a / c) / 2)) := by
  field_simp

end OMA.Aux323422

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  have hc : 0 < 1 + 2 * b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hcond : 1 + 2 * b ≤ (1 + 2 * b) * Real.exp (2 * t) := by nlinarith
    unfold OMA.S_mo_323422.sol
    rw [if_pos hcond, div_self hc.ne', Real.log_one, zero_div, add_zero, one_mul]
  · intro x hx0 hxb
    have hcond : ¬ (1 + 2 * b ≤ (1 + 2 * x) * Real.exp (2 * 0)) := by
      rw [mul_zero, Real.exp_zero, mul_one]
      linarith
    unfold OMA.S_mo_323422.sol
    rw [if_neg hcond]
  · intro t x ht hx0 hxb hne
    have ha : 0 < 1 + 2 * x := by linarith
    have hcs : ContinuousAt (fun s : ℝ => (1 + 2 * x) * Real.exp (2 * s)) t := by fun_prop
    have hcy : ContinuousAt (fun y : ℝ => (1 + 2 * y) * Real.exp (2 * t)) x := by fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev_s : ∀ᶠ s in 𝓝 t, (1 + 2 * x) * Real.exp (2 * s) < 1 + 2 * b :=
        hcs.eventually_lt continuousAt_const hlt
      have hev_y : ∀ᶠ y in 𝓝 x, (1 + 2 * y) * Real.exp (2 * t) < 1 + 2 * b :=
        hcy.eventually_lt continuousAt_const hlt
      have heq1 : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hev_s] with s hs
        unfold OMA.S_mo_323422.sol
        rw [if_neg (not_le.mpr hs)]
      have heq2 : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[𝓝 x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hev_y] with y hy
        unfold OMA.S_mo_323422.sol
        rw [if_neg (not_le.mpr hy), mul_zero]
      refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq heq1,
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq heq2, ?_⟩
      rw [heq1.deriv_eq, heq2.deriv_eq, deriv_const, deriv_const]
    · have hev_s : ∀ᶠ s in 𝓝 t, 1 + 2 * b < (1 + 2 * x) * Real.exp (2 * s) :=
        continuousAt_const.eventually_lt hcs hgt
      have hcy2 : ContinuousAt (fun y : ℝ => 1 + 2 * y) x := by fun_prop
      have hev_y1 : ∀ᶠ y in 𝓝 x, 1 + 2 * b < (1 + 2 * y) * Real.exp (2 * t) :=
        continuousAt_const.eventually_lt hcy hgt
      have hev_y2 : ∀ᶠ y in 𝓝 x, (0 : ℝ) < 1 + 2 * y :=
        continuousAt_const.eventually_lt hcy2 ha
      have heq1 : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[𝓝 t]
          fun s => (1 + 2 * b) / (1 + 2 * x) *
            g (s + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) := by
        filter_upwards [hev_s] with s hs
        unfold OMA.S_mo_323422.sol
        rw [if_pos hs.le]
      have heq2 : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[𝓝 x]
          fun y => (1 + 2 * b) * g (t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2) := by
        filter_upwards [hev_y1, hev_y2] with y hy1 hy2
        unfold OMA.S_mo_323422.sol
        rw [if_pos hy1.le]
        have hy2' : 1 + 2 * y ≠ 0 := hy2.ne'
        have e : (1 + 2 * y) * ((1 + 2 * b) / (1 + 2 * y)) = 1 + 2 * b := by
          field_simp
        rw [← mul_assoc, e]
      have hd1 : HasDerivAt (fun s => (1 + 2 * b) / (1 + 2 * x) *
            g (s + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2))
          ((1 + 2 * b) / (1 + 2 * x) *
            deriv g (t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2)) t :=
        ((hg _).hasDerivAt.comp_add_const t _).const_mul _
      have hu1 : HasDerivAt (fun y : ℝ => (1 + 2 * y) / (1 + 2 * b)) (2 / (1 + 2 * b)) x := by
        have h := (((hasDerivAt_id' x).const_mul (2 : ℝ)).const_add 1).div_const (1 + 2 * b)
        first
          | exact h.congr_deriv (by ring)
          | exact h.congr_deriv (by simp)
          | simpa using h
      have hu2 : HasDerivAt (fun y : ℝ => Real.log ((1 + 2 * y) / (1 + 2 * b)))
          (2 / (1 + 2 * b) / ((1 + 2 * x) / (1 + 2 * b))) x :=
        hu1.log (div_pos ha hc).ne'
      have hu3 : HasDerivAt (fun y : ℝ => t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2)
          (2 / (1 + 2 * b) / ((1 + 2 * x) / (1 + 2 * b)) / 2) x :=
        (hu2.div_const 2).const_add t
      have hd2 : HasDerivAt
          (fun y : ℝ => (1 + 2 * b) * g (t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2))
          ((1 + 2 * b) * (deriv g (t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) *
            (2 / (1 + 2 * b) / ((1 + 2 * x) / (1 + 2 * b)) / 2))) x :=
        (HasDerivAt.comp x (hg _).hasDerivAt hu3).const_mul _
      have hD1 := hd1.congr_of_eventuallyEq heq1
      have hD2 := hd2.congr_of_eventuallyEq heq2
      refine ⟨hD1.differentiableAt, hD2.differentiableAt, ?_⟩
      rw [hD1.deriv, hD2.deriv]
      exact OMA.Aux323422.key _ _ _ ha.ne' hc.ne'
