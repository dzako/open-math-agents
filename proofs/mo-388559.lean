import OMAStatements.S_mo_388559
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
Disproof of `OMA.S_mo_388559.main` (MathOverflow 388559 — Boundary terms in integration by parts
for the fractional Laplacian).

On `Ω = (0, π)` and for every `s ∈ (0, 1)`:
1. The global integration-by-parts identity on `(0, π)` holds for all `u, v ∈ C_c^∞((0, π))`
   under both Dirichlet and Neumann spectral fractional Laplacians (`global_ibp_dir`, `global_ibp_neu`).
2. However, the localized identity on `K ⊂ (0, π)` (`supp(v) ⊆ K`) fails strictly for BOTH
   Dirichlet and Neumann boundary conditions, even for `u = v ∈ C_c^∞((0, π))`.
   Indeed, taking nonnegative smooth bump functions `v` supported in `K = [π/8, 3π/8]` and `g`
   supported in `[5π/8, 7π/8] ⊂ (0, π) \ K`, Parseval's identity + the subordination formula
     `n^s = C_s⁻¹ ∫_0^∞ (1 - e^{-n t}) t^{-1-s} dt`
   together with the closed-form strictly positive Dirichlet and Neumann Poisson kernels on `(0, π)`
   yields
     `∫_0^π g · (-Δ_D)^{s/2} v < 0`  and  `∫_0^π g · (-Δ_N)^{s/2} v < 0`.
   Thus `(-Δ)^{s/2} v` does not vanish identically on `[3π/8, π]`, so
     `∫_K ((-Δ)^{s/2} v)² < ∫_0^π ((-Δ)^{s/2} v)² = ∫_0^π v (-Δ)^s v = ∫_K v (-Δ)^s v`.
-/

namespace OMA.P_mo_388559

open OMA.S_mo_388559 MeasureTheory Filter
open scoped ContDiff Topology

-- ============================================================================
-- Section 1: Elementary trigonometric orthogonality on `[0, π]`
-- ============================================================================

private lemma integral_cos_nat_mul (m : ℕ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * x) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun y : ℝ => Real.sin ((m : ℝ) * y) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => (m : ℝ) * y) (m : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (m : ℝ)
    have h2 := ((Real.hasDerivAt_sin ((m : ℝ) * x)).comp x h1).div_const (m : ℝ)
    have hv : Real.cos ((m : ℝ) * x) * (m : ℝ) / (m : ℝ) = Real.cos ((m : ℝ) * x) :=
      mul_div_cancel_right₀ _ hm'
    rwa [hv] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)]
  simp [Real.sin_nat_mul_pi]

private lemma integral_sin_mul_sin (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      if m = n then Real.pi / 2 else 0 := by
  have hrewrite : ∀ x : ℝ, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      (Real.cos (((m : ℝ) - (n : ℝ)) * x) - Real.cos (((m : ℝ) + (n : ℝ)) * x)) / 2 := fun x => by
    have h1 : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have h2 : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrewrite, intervalIntegral.integral_div]
  have hadd : ∫ x in (0 : ℝ)..Real.pi, Real.cos (((m : ℝ) + (n : ℝ)) * x) = 0 := by
    have hcast : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
    rw [← hcast]
    exact integral_cos_nat_mul (m + n) (by omega)
  have hint1 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) - (n : ℝ)) * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) + (n : ℝ)) * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_sub hint1 hint2, hadd, sub_zero]
  split_ifs with hmn
  · subst hmn
    simp
  · have hsub : ∫ x in (0 : ℝ)..Real.pi, Real.cos (((m : ℝ) - (n : ℝ)) * x) = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
        have hcos : ∀ x : ℝ, Real.cos (((m : ℝ) - (n : ℝ)) * x) = Real.cos (((n - m : ℕ) : ℝ) * x) := fun x => by
          rw [hcast, ← Real.cos_neg]; congr 1; ring
        simp_rw [hcos]
        exact integral_cos_nat_mul (n - m) (by omega)
      · have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hgt.le
        simp_rw [← hcast]
        exact integral_cos_nat_mul (m - n) (by omega)
    rw [hsub, zero_div]

private lemma integral_cos_mul_cos (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
      if m = n then Real.pi / 2 else 0 := by
  have hrewrite : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
      (Real.cos (((m : ℝ) - (n : ℝ)) * x) + Real.cos (((m : ℝ) + (n : ℝ)) * x)) / 2 := fun x => by
    have h1 : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have h2 : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrewrite, intervalIntegral.integral_div]
  have hadd : ∫ x in (0 : ℝ)..Real.pi, Real.cos (((m : ℝ) + (n : ℝ)) * x) = 0 := by
    have hcast : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
    rw [← hcast]
    exact integral_cos_nat_mul (m + n) (by omega)
  have hint1 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) - (n : ℝ)) * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) + (n : ℝ)) * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add hint1 hint2, hadd, add_zero]
  split_ifs with hmn
  · subst hmn
    simp
  · have hsub : ∫ x in (0 : ℝ)..Real.pi, Real.cos (((m : ℝ) - (n : ℝ)) * x) = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
        have hcos : ∀ x : ℝ, Real.cos (((m : ℝ) - (n : ℝ)) * x) = Real.cos (((n - m : ℕ) : ℝ) * x) := fun x => by
          rw [hcast, ← Real.cos_neg]; congr 1; ring
        simp_rw [hcos]
        exact integral_cos_nat_mul (n - m) (by omega)
      · have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hgt.le
        simp_rw [← hcast]
        exact integral_cos_nat_mul (m - n) (by omega)
    rw [hsub, zero_div]

private lemma dirEig_orthonormal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, dirEig m x * dirEig n x = if m = n then 1 else 0 := by
  have hrew : ∀ x : ℝ, dirEig m x * dirEig n x =
      (2 / Real.pi) * (Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) := fun x => by
    unfold dirEig
    calc
      Real.sqrt (2 / Real.pi) * Real.sin ((m : ℝ) * x) *
          (Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) := by ring
      _ = (2 / Real.pi) * (Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_sin m n hm hn]
  split_ifs
  · field_simp [Real.pi_pos.ne']
  · simp

private lemma neuEig_orthonormal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, neuEig m x * neuEig n x = if m = n then 1 else 0 := by
  have hrew : ∀ x : ℝ, neuEig m x * neuEig n x =
      (2 / Real.pi) * (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) := fun x => by
    unfold neuEig
    calc
      Real.sqrt (2 / Real.pi) * Real.cos ((m : ℝ) * x) *
          (Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) := by ring
      _ = (2 / Real.pi) * (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_cos_mul_cos m n hm hn]
  split_ifs
  · field_simp [Real.pi_pos.ne']
  · simp

-- ============================================================================
-- Section 2: Decay `O(n⁻⁴)` of Fourier coefficients for `w ∈ C_c^∞((0, π))`
-- ============================================================================

private lemma deriv_isSmoothCompactlySupported {w : ℝ → ℝ}
    (hw : IsSmoothCompactlySupportedInIoo w) :
    IsSmoothCompactlySupportedInIoo (deriv w) := by
  rcases hw with ⟨hsm, c, d, hc, hcd, hd, hzero⟩
  refine ⟨contDiffOn_univ.mp (hsm.contDiffOn.deriv_of_isOpen isOpen_univ (by rfl : (∞ : WithTop ℕ∞) + 1 ≤ ∞)),
    c, d, hc, hcd, hd, ?_⟩
  intro x hx
  have hopen : IsOpen (Set.Icc c d)ᶜ := isClosed_Icc.isOpen_compl
  have hev : w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hzero y hy
  rw [hev.deriv_eq, deriv_const]

private lemma vanishes_at_endpoints {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) :
    w 0 = 0 ∧ w Real.pi = 0 := by
  rcases hw with ⟨_, c, d, hc, _, hd, hzero⟩
  refine ⟨hzero 0 (fun h => by linarith [h.1]), hzero Real.pi (fun h => by linarith [h.2])⟩

private lemma dirCoeff_ibp2 {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) (k : ℕ) :
    dirCoeff w (k + 1) = -(((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * dirCoeff (deriv (deriv w)) (k + 1) := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn : n ≠ 0 := by positivity
  have hw1 := deriv_isSmoothCompactlySupported hw
  have hw2 := deriv_isSmoothCompactlySupported hw1
  have hw_end := vanishes_at_endpoints hw
  have hw1_end := vanishes_at_endpoints hw1
  have hstep1 : ∫ y in (0 : ℝ)..Real.pi, w y * Real.sin (n * y) =
      n⁻¹ * ∫ y in (0 : ℝ)..Real.pi, deriv w y * Real.cos (n * y) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := w) (u' := deriv w)
      (v := fun y => -Real.cos (n * y) / n) (v' := fun y => Real.sin (n * y))
      (a := 0) (b := Real.pi)
      (fun y _ => (hw.1.differentiable (by simp) y).hasDerivAt)
      (fun y _ => by
        have hd1 : HasDerivAt (fun t : ℝ => n * t) n y := by
          simpa using (hasDerivAt_id y).const_mul n
        have hd2 := (((Real.hasDerivAt_cos (n * y)).comp y hd1).neg).div_const n
        have hv : -(-Real.sin (n * y) * n) / n = Real.sin (n * y) := by field_simp [hn]
        rwa [hv] at hd2)
      (hw1.1.continuous.intervalIntegrable 0 Real.pi)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)
    rw [hw_end.1, hw_end.2] at h1
    simp only [zero_mul, sub_zero] at h1
    have hrew : ∀ y : ℝ, deriv w y * (-Real.cos (n * y) / n) = -(n⁻¹ * (deriv w y * Real.cos (n * y))) := fun y => by
      field_simp [hn]
    simp_rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    linarith
  have hstep2 : ∫ y in (0 : ℝ)..Real.pi, deriv w y * Real.cos (n * y) =
      -(n⁻¹ * ∫ y in (0 : ℝ)..Real.pi, deriv (deriv w) y * Real.sin (n * y)) := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := deriv w) (u' := deriv (deriv w))
      (v := fun y => Real.sin (n * y) / n) (v' := fun y => Real.cos (n * y))
      (a := 0) (b := Real.pi)
      (fun y _ => (hw1.1.differentiable (by simp) y).hasDerivAt)
      (fun y _ => by
        have hd1 : HasDerivAt (fun t : ℝ => n * t) n y := by
          simpa using (hasDerivAt_id y).const_mul n
        have hd2 := ((Real.hasDerivAt_sin (n * y)).comp y hd1).div_const n
        have hv : Real.cos (n * y) * n / n = Real.cos (n * y) := by field_simp [hn]
        rwa [hv] at hd2)
      (hw2.1.continuous.intervalIntegrable 0 Real.pi)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)
    rw [hw1_end.1, hw1_end.2] at h2
    simp only [zero_mul, sub_zero] at h2
    have hrew : ∀ y : ℝ, deriv (deriv w) y * (Real.sin (n * y) / n) =
        n⁻¹ * (deriv (deriv w) y * Real.sin (n * y)) := fun y => by field_simp [hn]
    simp_rw [hrew, intervalIntegral.integral_const_mul] at h2
    linarith
  unfold dirCoeff dirEig
  have hrew_dir : ∀ (f : ℝ → ℝ) (y : ℝ), f y * (Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * y)) =
      Real.sqrt (2 / Real.pi) * (f y * Real.sin (n * y)) := fun f y => by dsimp [n]; ring
  simp_rw [hrew_dir, intervalIntegral.integral_const_mul]
  rw [hstep1, hstep2]
  field_simp [hn]

private lemma neuCoeff_ibp2 {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) (k : ℕ) :
    neuCoeff w (k + 1) = -(((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * neuCoeff (deriv (deriv w)) (k + 1) := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn : n ≠ 0 := by positivity
  have hw1 := deriv_isSmoothCompactlySupported hw
  have hw2 := deriv_isSmoothCompactlySupported hw1
  have hw_end := vanishes_at_endpoints hw
  have hw1_end := vanishes_at_endpoints hw1
  have hstep1 : ∫ y in (0 : ℝ)..Real.pi, w y * Real.cos (n * y) =
      -(n⁻¹ * ∫ y in (0 : ℝ)..Real.pi, deriv w y * Real.sin (n * y)) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := w) (u' := deriv w)
      (v := fun y => Real.sin (n * y) / n) (v' := fun y => Real.cos (n * y))
      (a := 0) (b := Real.pi)
      (fun y _ => (hw.1.differentiable (by simp) y).hasDerivAt)
      (fun y _ => by
        have hd1 : HasDerivAt (fun t : ℝ => n * t) n y := by
          simpa using (hasDerivAt_id y).const_mul n
        have hd2 := ((Real.hasDerivAt_sin (n * y)).comp y hd1).div_const n
        have hv : Real.cos (n * y) * n / n = Real.cos (n * y) := by field_simp [hn]
        rwa [hv] at hd2)
      (hw1.1.continuous.intervalIntegrable 0 Real.pi)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)
    rw [hw_end.1, hw_end.2] at h1
    simp only [zero_mul, sub_zero] at h1
    have hrew : ∀ y : ℝ, deriv w y * (Real.sin (n * y) / n) =
        n⁻¹ * (deriv w y * Real.sin (n * y)) := fun y => by field_simp [hn]
    simp_rw [hrew, intervalIntegral.integral_const_mul] at h1
    linarith
  have hstep2 : ∫ y in (0 : ℝ)..Real.pi, deriv w y * Real.sin (n * y) =
      n⁻¹ * ∫ y in (0 : ℝ)..Real.pi, deriv (deriv w) y * Real.cos (n * y) := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := deriv w) (u' := deriv (deriv w))
      (v := fun y => -Real.cos (n * y) / n) (v' := fun y => Real.sin (n * y))
      (a := 0) (b := Real.pi)
      (fun y _ => (hw1.1.differentiable (by simp) y).hasDerivAt)
      (fun y _ => by
        have hd1 : HasDerivAt (fun t : ℝ => n * t) n y := by
          simpa using (hasDerivAt_id y).const_mul n
        have hd2 := (((Real.hasDerivAt_cos (n * y)).comp y hd1).neg).div_const n
        have hv : -(-Real.sin (n * y) * n) / n = Real.sin (n * y) := by field_simp [hn]
        rwa [hv] at hd2)
      (hw2.1.continuous.intervalIntegrable 0 Real.pi)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi)
    rw [hw1_end.1, hw1_end.2] at h2
    simp only [zero_mul, sub_zero] at h2
    have hrew : ∀ y : ℝ, deriv (deriv w) y * (-Real.cos (n * y) / n) =
        -(n⁻¹ * (deriv (deriv w) y * Real.cos (n * y))) := fun y => by field_simp [hn]
    simp_rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h2
    linarith
  unfold neuCoeff neuEig
  have hrew_neu : ∀ (f : ℝ → ℝ) (y : ℝ), f y * (Real.sqrt (2 / Real.pi) * Real.cos (((k + 1 : ℕ) : ℝ) * y)) =
      Real.sqrt (2 / Real.pi) * (f y * Real.cos (n * y)) := fun f y => by dsimp [n]; ring
  simp_rw [hrew_neu, intervalIntegral.integral_const_mul]
  rw [hstep1, hstep2]
  field_simp [hn]

private lemma dirCoeff_decay4 {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |dirCoeff w (k + 1)| ≤ C / ((k + 1 : ℕ) : ℝ) ^ 4 := by
  have hw2 := deriv_isSmoothCompactlySupported (deriv_isSmoothCompactlySupported hw)
  have hw4 := deriv_isSmoothCompactlySupported (deriv_isSmoothCompactlySupported hw2)
  let w4 := deriv (deriv (deriv (deriv w)))
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (0 : ℝ) Real.pi, |w4 y| ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hw4.1.continuous.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩
  rcases hbdd with ⟨M, hM0, hM⟩
  refine ⟨M * Real.sqrt (2 / Real.pi) * Real.pi, by positivity, fun k => ?_⟩
  have h1 := dirCoeff_ibp2 hw k
  have h2 := dirCoeff_ibp2 hw2 k
  rw [h2] at h1
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn : 0 < n := by positivity
  have hrew : dirCoeff w (k + 1) = (n ^ 4)⁻¹ * dirCoeff w4 (k + 1) := by
    dsimp [w4]; rw [h1]; field_simp [hn.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hn 4))]
  have hint_le : |dirCoeff w4 (k + 1)| ≤ M * Real.sqrt (2 / Real.pi) * Real.pi := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := M * Real.sqrt (2 / Real.pi)) (f := fun y => w4 y * dirEig (k + 1) y) (fun y hy => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hy
        rw [Real.norm_eq_abs, abs_mul, dirEig, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsin : |Real.sin (((k + 1 : ℕ) : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
        have hw4y : |w4 y| ≤ M := hM y ⟨hy.1.le, hy.2⟩
        calc |w4 y| * (Real.sqrt (2 / Real.pi) * |Real.sin (((k + 1 : ℕ) : ℝ) * y)|)
            ≤ M * (Real.sqrt (2 / Real.pi) * 1) := by gcongr
          _ = M * Real.sqrt (2 / Real.pi) := by ring)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hnorm
    exact hnorm
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

private lemma neuCoeff_decay4 {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |neuCoeff w (k + 1)| ≤ C / ((k + 1 : ℕ) : ℝ) ^ 4 := by
  have hw2 := deriv_isSmoothCompactlySupported (deriv_isSmoothCompactlySupported hw)
  have hw4 := deriv_isSmoothCompactlySupported (deriv_isSmoothCompactlySupported hw2)
  let w4 := deriv (deriv (deriv (deriv w)))
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (0 : ℝ) Real.pi, |w4 y| ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hw4.1.continuous.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩
  rcases hbdd with ⟨M, hM0, hM⟩
  refine ⟨M * Real.sqrt (2 / Real.pi) * Real.pi, by positivity, fun k => ?_⟩
  have h1 := neuCoeff_ibp2 hw k
  have h2 := neuCoeff_ibp2 hw2 k
  rw [h2] at h1
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn : 0 < n := by positivity
  have hrew : neuCoeff w (k + 1) = (n ^ 4)⁻¹ * neuCoeff w4 (k + 1) := by
    dsimp [w4]; rw [h1]; field_simp [hn.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hn 4))]
  have hint_le : |neuCoeff w4 (k + 1)| ≤ M * Real.sqrt (2 / Real.pi) * Real.pi := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := M * Real.sqrt (2 / Real.pi)) (f := fun y => w4 y * neuEig (k + 1) y) (fun y hy => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hy
        rw [Real.norm_eq_abs, abs_mul, neuEig, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hcos : |Real.cos (((k + 1 : ℕ) : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
        have hw4y : |w4 y| ≤ M := hM y ⟨hy.1.le, hy.2⟩
        calc |w4 y| * (Real.sqrt (2 / Real.pi) * |Real.cos (((k + 1 : ℕ) : ℝ) * y)|)
            ≤ M * (Real.sqrt (2 / Real.pi) * 1) := by gcongr
          _ = M * Real.sqrt (2 / Real.pi) := by ring)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hnorm
    exact hnorm
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

private lemma summable_inv_sq_succ : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  exact h.comp_injective Nat.succ_injective

private lemma summable_rpow_dirCoeff {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w)
    {p : ℝ} (hp : p ≤ 2) :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p) * |dirCoeff w (k + 1)|) := by
  rcases dirCoeff_decay4 hw with ⟨C, hC0, hC⟩
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_inv_sq_succ.mul_left C)
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
  have hpow : n ^ p ≤ n ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hp
  have hpow2 : n ^ (2 : ℝ) = n ^ (2 : ℕ) := Real.rpow_two n
  calc
    n ^ p * |dirCoeff w (k + 1)| ≤ n ^ (2 : ℕ) * (C / n ^ 4) := by
      rw [← hpow2]
      exact mul_le_mul hpow (hC k) (abs_nonneg _) (by positivity)
    _ = C * (n ^ 2)⁻¹ := by
      have hn0 : n ≠ 0 := by positivity
      field_simp [hn0]

private lemma summable_rpow_neuCoeff {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w)
    {p : ℝ} (hp : p ≤ 2) :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p) * |neuCoeff w (k + 1)|) := by
  rcases neuCoeff_decay4 hw with ⟨C, hC0, hC⟩
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_inv_sq_succ.mul_left C)
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
  have hpow : n ^ p ≤ n ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hp
  have hpow2 : n ^ (2 : ℝ) = n ^ (2 : ℕ) := Real.rpow_two n
  calc
    n ^ p * |neuCoeff w (k + 1)| ≤ n ^ (2 : ℕ) * (C / n ^ 4) := by
      rw [← hpow2]
      exact mul_le_mul hpow (hC k) (abs_nonneg _) (by positivity)
    _ = C * (n ^ 2)⁻¹ := by
      have hn0 : n ≠ 0 := by positivity
      field_simp [hn0]

private lemma sq_rpow_eq {n : ℝ} (hn : 0 ≤ n) (s : ℝ) : (n ^ 2) ^ s = n ^ (2 * s) := by
  rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn]
  norm_cast

private lemma continuous_specFracDir {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w)
    {s : ℝ} (hs : s ≤ 1) : Continuous (specFracDir s w) := by
  unfold specFracDir
  have hsum : Summable (fun k : ℕ =>
      Real.sqrt (2 / Real.pi) * ((((k + 1 : ℕ) : ℝ) ^ (2 * s)) * |dirCoeff w (k + 1)|)) :=
    (summable_rpow_dirCoeff hw (by linarith)).mul_left _
  refine continuous_tsum (fun k =>
      continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))) hsum (fun k x => ?_)
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn0 : 0 ≤ n := by positivity
  rw [sq_rpow_eq hn0, Real.norm_eq_abs, abs_mul, abs_mul, dirEig, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hn0 _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsin : |Real.sin (n * x)| ≤ 1 := Real.abs_sin_le_one _
  have hA : 0 ≤ n ^ (2 * s) * |dirCoeff w (k + 1)| * Real.sqrt (2 / Real.pi) := by positivity
  nlinarith

private lemma continuous_specFracNeu {w : ℝ → ℝ} (hw : IsSmoothCompactlySupportedInIoo w)
    {s : ℝ} (hs : s ≤ 1) : Continuous (specFracNeu s w) := by
  unfold specFracNeu
  have hsum : Summable (fun k : ℕ =>
      Real.sqrt (2 / Real.pi) * ((((k + 1 : ℕ) : ℝ) ^ (2 * s)) * |neuCoeff w (k + 1)|)) :=
    (summable_rpow_neuCoeff hw (by linarith)).mul_left _
  refine continuous_tsum (fun k =>
      continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))) hsum (fun k x => ?_)
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn0 : 0 ≤ n := by positivity
  rw [sq_rpow_eq hn0, Real.norm_eq_abs, abs_mul, abs_mul, neuEig, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hn0 _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcos : |Real.cos (n * x)| ≤ 1 := Real.abs_cos_le_one _
  have hA : 0 ≤ n ^ (2 * s) * |neuCoeff w (k + 1)| * Real.sqrt (2 / Real.pi) := by positivity
  nlinarith

-- Helper: integrate a continuous `f` against `specFracDir s w` on `[0, π]`.
private lemma integral_mul_specFracDir {f w : ℝ → ℝ} (hf : Continuous f)
    (hw : IsSmoothCompactlySupportedInIoo w) {s : ℝ} (hs : s ≤ 1) :
    ∫ x in (0 : ℝ)..Real.pi, f x * specFracDir s w x =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirCoeff f (k + 1) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hf.continuousOn with ⟨M, hM⟩
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  let M' := max M 0
  have hF_int : ∀ k : ℕ, Integrable
      (fun x => f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x))
      (volume.restrict (Set.Ioc 0 Real.pi)) := fun k => by
    have hc : Continuous (fun x =>
        f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x)) :=
      hf.mul (continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun k : ℕ =>
      ∫ x in Set.Ioc (0 : ℝ) Real.pi,
        ‖f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x)‖) := by
    have hdom : Summable (fun k : ℕ =>
        (M' * Real.sqrt (2 / Real.pi) * Real.pi) *
          ((((k + 1 : ℕ) : ℝ) ^ (2 * s)) * |dirCoeff w (k + 1)|)) :=
      (summable_rpow_dirCoeff hw (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_) hdom
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hle : ∫ x in Set.Ioc (0 : ℝ) Real.pi,
        ‖f x * ((n ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x)‖ ≤
        ∫ _ in Set.Ioc (0 : ℝ) Real.pi,
          (M' * Real.sqrt (2 / Real.pi) * (n ^ (2 * s) * |dirCoeff w (k + 1)|)) := by
      refine setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp)) measurableSet_Ioc ?_
      intro x hx
      rw [sq_rpow_eq (by positivity : (0 : ℝ) ≤ n), Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        dirEig, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfx : |f x| ≤ M' := by
        rw [← Real.norm_eq_abs]; exact (hM x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
      have hsin : |Real.sin (n * x)| ≤ 1 := Real.abs_sin_le_one _
      have h1 : |f x| * (n ^ (2 * s) * |dirCoeff w (k + 1)| * (Real.sqrt (2 / Real.pi) * |Real.sin (n * x)|)) ≤
          M' * (n ^ (2 * s) * |dirCoeff w (k + 1)| * (Real.sqrt (2 / Real.pi) * 1)) := by
        gcongr
      linarith
    calc
      ∫ x in Set.Ioc (0 : ℝ) Real.pi,
          ‖f x * ((n ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x)‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) Real.pi,
            (M' * Real.sqrt (2 / Real.pi) * (n ^ (2 * s) * |dirCoeff w (k + 1)|)) := hle
      _ = (M' * Real.sqrt (2 / Real.pi) * Real.pi) * (n ^ (2 * s) * |dirCoeff w (k + 1)|) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero]
          ring
  have htsum_mul : ∀ x : ℝ, f x * specFracDir s w x =
      ∑' k : ℕ, f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x) := fun x => by
    unfold specFracDir
    rw [tsum_mul_left]
  simp_rw [htsum_mul]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1
  ext k
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hrew : ∀ x : ℝ, f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x) =
      ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1)) * (f x * dirEig (k + 1) x) := fun x => by ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  rfl

private lemma integral_mul_specFracNeu {f w : ℝ → ℝ} (hf : Continuous f)
    (hw : IsSmoothCompactlySupportedInIoo w) {s : ℝ} (hs : s ≤ 1) :
    ∫ x in (0 : ℝ)..Real.pi, f x * specFracNeu s w x =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuCoeff f (k + 1) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hf.continuousOn with ⟨M, hM⟩
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  let M' := max M 0
  have hF_int : ∀ k : ℕ, Integrable
      (fun x => f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x))
      (volume.restrict (Set.Ioc 0 Real.pi)) := fun k => by
    have hc : Continuous (fun x =>
        f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x)) :=
      hf.mul (continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun k : ℕ =>
      ∫ x in Set.Ioc (0 : ℝ) Real.pi,
        ‖f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x)‖) := by
    have hdom : Summable (fun k : ℕ =>
        (M' * Real.sqrt (2 / Real.pi) * Real.pi) *
          ((((k + 1 : ℕ) : ℝ) ^ (2 * s)) * |neuCoeff w (k + 1)|)) :=
      (summable_rpow_neuCoeff hw (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_) hdom
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hle : ∫ x in Set.Ioc (0 : ℝ) Real.pi,
        ‖f x * ((n ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x)‖ ≤
        ∫ _ in Set.Ioc (0 : ℝ) Real.pi,
          (M' * Real.sqrt (2 / Real.pi) * (n ^ (2 * s) * |neuCoeff w (k + 1)|)) := by
      refine setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp)) measurableSet_Ioc ?_
      intro x hx
      rw [sq_rpow_eq (by positivity : (0 : ℝ) ≤ n), Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        neuEig, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfx : |f x| ≤ M' := by
        rw [← Real.norm_eq_abs]; exact (hM x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
      have hcos : |Real.cos (n * x)| ≤ 1 := Real.abs_cos_le_one _
      have h1 : |f x| * (n ^ (2 * s) * |neuCoeff w (k + 1)| * (Real.sqrt (2 / Real.pi) * |Real.cos (n * x)|)) ≤
          M' * (n ^ (2 * s) * |neuCoeff w (k + 1)| * (Real.sqrt (2 / Real.pi) * 1)) := by
        gcongr
      linarith
    calc
      ∫ x in Set.Ioc (0 : ℝ) Real.pi,
          ‖f x * ((n ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x)‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) Real.pi,
            (M' * Real.sqrt (2 / Real.pi) * (n ^ (2 * s) * |neuCoeff w (k + 1)|)) := hle
      _ = (M' * Real.sqrt (2 / Real.pi) * Real.pi) * (n ^ (2 * s) * |neuCoeff w (k + 1)|) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero]
          ring
  have htsum_mul : ∀ x : ℝ, f x * specFracNeu s w x =
      ∑' k : ℕ, f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x) := fun x => by
    unfold specFracNeu
    rw [tsum_mul_left]
  simp_rw [htsum_mul]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1
  ext k
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hrew : ∀ x : ℝ, f x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x) =
      ((((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1)) * (f x * neuEig (k + 1) x) := fun x => by ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  rfl

-- Global integration by parts on `(0, π)` holds for BOTH Dirichlet and Neumann!
private lemma global_ibp_dir {u v : ℝ → ℝ} (hu : IsSmoothCompactlySupportedInIoo u)
    (hv : IsSmoothCompactlySupportedInIoo v) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in (0 : ℝ)..Real.pi, v x * specFracDir s u x =
      ∫ x in (0 : ℝ)..Real.pi, specFracDir (s / 2) v x * specFracDir (s / 2) u x := by
  rw [integral_mul_specFracDir hv.1.continuous hu hs1.le]
  rw [integral_mul_specFracDir (continuous_specFracDir hv (by linarith)) hu (by linarith)]
  congr 1
  ext k
  have hcoeff : dirCoeff (specFracDir (s / 2) v) (k + 1) =
      (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * dirCoeff v (k + 1) := by
    unfold dirCoeff
    simp_rw [mul_comm (specFracDir (s / 2) v _)]
    have hc : Continuous (dirEig (k + 1)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [integral_mul_specFracDir hc hv (by linarith)]
    have hterm : ∀ j : ℕ, dirCoeff (dirEig (k + 1)) (j + 1) = if j = k then 1 else 0 := fun j => by
      unfold dirCoeff
      rw [dirEig_orthonormal (k + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    simp_rw [hterm, mul_ite, mul_one, mul_zero]
    exact tsum_ite_eq k _
  rw [hcoeff]
  have hrpow : (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) =
      (((k + 1 : ℕ) : ℝ) ^ 2) ^ s := by
    rw [← Real.rpow_add (by positivity), add_halves]
  linear_combination (dirCoeff u (k + 1) * dirCoeff v (k + 1)) * hrpow.symm

private lemma global_ibp_neu {u v : ℝ → ℝ} (hu : IsSmoothCompactlySupportedInIoo u)
    (hv : IsSmoothCompactlySupportedInIoo v) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in (0 : ℝ)..Real.pi, v x * specFracNeu s u x =
      ∫ x in (0 : ℝ)..Real.pi, specFracNeu (s / 2) v x * specFracNeu (s / 2) u x := by
  rw [integral_mul_specFracNeu hv.1.continuous hu hs1.le]
  rw [integral_mul_specFracNeu (continuous_specFracNeu hv (by linarith)) hu (by linarith)]
  congr 1
  ext k
  have hcoeff : neuCoeff (specFracNeu (s / 2) v) (k + 1) =
      (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * neuCoeff v (k + 1) := by
    unfold neuCoeff
    simp_rw [mul_comm (specFracNeu (s / 2) v _)]
    have hc : Continuous (neuEig (k + 1)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [integral_mul_specFracNeu hc hv (by linarith)]
    have hterm : ∀ j : ℕ, neuCoeff (neuEig (k + 1)) (j + 1) = if j = k then 1 else 0 := fun j => by
      unfold neuCoeff
      rw [neuEig_orthonormal (k + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    simp_rw [hterm, mul_ite, mul_one, mul_zero]
    exact tsum_ite_eq k _
  rw [hcoeff]
  have hrpow : (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) =
      (((k + 1 : ℕ) : ℝ) ^ 2) ^ s := by
    rw [← Real.rpow_add (by positivity), add_halves]
  linear_combination (neuCoeff u (k + 1) * neuCoeff v (k + 1)) * hrpow.symm

-- ============================================================================
-- Section 3: Parseval identity & polarization via `tsum_sq_fourierCoeffOn`
-- ============================================================================

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
  have h1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun a b h => by omega)
  rw [h1.tsum_add h2]
  have heq := tsum_int_eq_zero_add_tsum_pnat (f := f) hf
  have hpos : ∑' n : ℕ+, f n = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => f n)).symm
  have hneg : ∑' n : ℕ+, f (-(n : ℤ)) = ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => f (-(n : ℤ)))).symm
  rw [heq, hpos, hneg]
  ring

private lemma fourier_neg_pi (n : ℤ) (x : ℝ) :
    fourier (T := Real.pi - (-Real.pi)) (-n) (x : AddCircle (Real.pi - (-Real.pi))) =
      Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have h2pi : ((Real.pi - (-Real.pi) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [h2pi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma dirCoeff_parseval {f : ℝ → ℝ} (hf : IsSmoothCompactlySupportedInIoo f) :
    ∑' k : ℕ, (dirCoeff f (k + 1)) ^ 2 = ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let fodd : ℝ → ℂ := fun x => ((f x - f (-x) : ℝ) : ℂ)
  have hfodd_cont : Continuous fodd :=
    Complex.continuous_ofReal.comp (hf.1.continuous.sub (hf.1.continuous.comp continuous_neg))
  have hL2 : MemLp fodd 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hfodd_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hfodd_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hparseval := tsum_sq_fourierCoeffOn hpi hL2
  have hf_neg_zero : ∀ x : ℝ, 0 ≤ x → f (-x) = 0 := by
    intro x hx
    rcases hf with ⟨_, c, d, hc, _, _, hzero⟩
    exact hzero (-x) (fun h => by linarith [h.1])
  have hf_pos_zero : ∀ x : ℝ, x ≤ 0 → f x = 0 := by
    intro x hx
    rcases hf with ⟨_, c, d, hc, _, _, hzero⟩
    exact hzero x (fun h => by linarith [h.1])
  -- Compute `fourierCoeffOn hpi fodd n`.
  have hfc : ∀ n : ℤ, fourierCoeffOn hpi fodd n =
      (-Complex.I / (Real.pi : ℂ)) * ∫ x in (0 : ℝ)..Real.pi, ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have hsplit : ∫ x in (-Real.pi)..Real.pi,
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x =
        (∫ x in (-Real.pi)..(0 : ℝ), fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x) +
        (∫ x in (0 : ℝ)..Real.pi, fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x) := by
      have hc : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x) :=
        ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).smul hfodd_cont
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)).symm
    rw [hsplit]
    have hneg_part : ∫ x in (-Real.pi)..(0 : ℝ),
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x =
        ∫ x in (0 : ℝ)..Real.pi, -Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun x : ℝ => fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x) (a := 0) (b := Real.pi)
      rw [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [fourier_neg_pi, smul_eq_mul]
      have hfx : f (-x) = 0 := hf_neg_zero x hx.1
      have hfodd_neg : fodd (-x) = -(f x : ℂ) := by simp [fodd, hfx]
      rw [hfodd_neg]
      have hexp : -Complex.I * (n : ℂ) * ((-x : ℝ) : ℂ) = Complex.I * (n : ℂ) * (x : ℂ) := by
        push_cast; ring
      rw [hexp]; ring
    have hpos_part : ∫ x in (0 : ℝ)..Real.pi,
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • fodd x =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [fourier_neg_pi, smul_eq_mul]
      have hfx : f (-x) = 0 := hf_neg_zero x hx.1
      simp [fodd, hfx]
    rw [hneg_part, hpos_part]
    have hint1 : IntervalIntegrable (fun x : ℝ => -Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ))
        volume 0 Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg.mul
        (Complex.continuous_ofReal.comp hf.1.continuous)).intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ))
        volume 0 Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hf.1.continuous)).intervalIntegrable 0 Real.pi
    rw [← intervalIntegral.integral_add hint1 hint2]
    have hcomb : ∀ x : ℝ,
        -Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) +
        Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) =
        (-2 * Complex.I) * ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := fun x => by
      have hsin : (Real.sin ((n : ℝ) * x) : ℂ) =
          (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) - Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ))) /
            (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : (((n : ℝ) * x : ℝ) : ℂ) * Complex.I = Complex.I * (n : ℂ) * (x : ℂ) := by push_cast; ring
        have h2 : -(((n : ℝ) * x : ℝ) : ℂ) * Complex.I = -Complex.I * (n : ℂ) * (x : ℂ) := by push_cast; ring
        rw [h2, h1]
        have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        field_simp [hI]
        rw [Complex.I_sq]
        ring
      rw [Complex.ofReal_mul, hsin]
      have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hI]
      ring
    simp_rw [hcomb, intervalIntegral.integral_const_mul]
    rw [Complex.real_smul]
    have h2pi : ((1 / (Real.pi - -Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
      rw [Complex.ofReal_div, Complex.ofReal_one]; congr 1; push_cast; ring
    rw [h2pi]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi0]
  -- Compute norms of Fourier coefficients.
  have hnorm_zero : ‖fourierCoeffOn hpi fodd 0‖ ^ 2 = 0 := by
    rw [hfc 0]; simp
  have hnorm_pos : ∀ k : ℕ, ‖fourierCoeffOn hpi fodd ((k + 1 : ℕ) : ℤ)‖ ^ 2 =
      (1 / (2 * Real.pi)) * (dirCoeff f (k + 1)) ^ 2 := fun k => by
    rw [hfc ((k + 1 : ℕ) : ℤ), intervalIntegral.integral_ofReal]
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
    have hdir : dirCoeff f (k + 1) =
        Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
      unfold dirCoeff dirEig
      simp_rw [show ∀ x : ℝ, f x * (Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
          Real.sqrt (2 / Real.pi) * (f x * Real.sin (((k + 1 : ℕ) : ℝ) * x)) by intros; ring,
        intervalIntegral.integral_const_mul]
    rw [hdir, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp [Real.pi_pos.ne']
  have hnorm_neg : ∀ k : ℕ, ‖fourierCoeffOn hpi fodd (-((k + 1 : ℕ) : ℤ))‖ ^ 2 =
      (1 / (2 * Real.pi)) * (dirCoeff f (k + 1)) ^ 2 := fun k => by
    rw [hfc (-((k + 1 : ℕ) : ℤ))]
    set m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hInt : (∫ x in (0 : ℝ)..Real.pi, ((f x * Real.sin ((m : ℝ) * x) : ℝ) : ℂ)) =
        -(((∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((k + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      rw [← Complex.ofReal_neg]; congr 1
      dsimp [m]; push_cast; rw [neg_mul, Real.sin_neg]; ring
    rw [hInt]
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
    have hdir : dirCoeff f (k + 1) =
        Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
      unfold dirCoeff dirEig
      simp_rw [show ∀ x : ℝ, f x * (Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) =
          Real.sqrt (2 / Real.pi) * (f x * Real.sin (((k + 1 : ℕ) : ℝ) * x)) by intros; ring,
        intervalIntegral.integral_const_mul]
    rw [hdir, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  -- Compute RHS of `hparseval`.
  have hRHS : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖fodd x‖ ^ 2 =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
    have hnorm_eq : ∀ x : ℝ, ‖fodd x‖ ^ 2 = (f x - f (-x)) ^ 2 := fun x => by
      dsimp [fodd]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    have hc : Continuous (fun x : ℝ => (f x - f (-x)) ^ 2) :=
      (hf.1.continuous.sub (hf.1.continuous.comp continuous_neg)).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), (f x - f (-x)) ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg (fun x : ℝ => (f x - f (-x)) ^ 2)
        (a := 0) (b := Real.pi)
      rw [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [hf_neg_zero x hx.1]; ring
    have hpos_int : ∫ x in (0 : ℝ)..Real.pi, (f x - f (-x)) ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [hf_neg_zero x hx.1]; ring
    rw [hneg_int, hpos_int, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
    ring
  rw [tsum_int_split (hasSum_sq_fourierCoeffOn hpi hL2).summable, hnorm_zero, zero_add] at hparseval
  simp_rw [hnorm_pos, hnorm_neg] at hparseval
  have hcombine : ∀ k : ℕ, (1 / (2 * Real.pi)) * (dirCoeff f (k + 1)) ^ 2 +
      (1 / (2 * Real.pi)) * (dirCoeff f (k + 1)) ^ 2 = (1 / Real.pi) * (dirCoeff f (k + 1)) ^ 2 := fun k => by
    ring
  simp_rw [hcombine, tsum_mul_left] at hparseval
  rw [hRHS] at hparseval
  exact mul_left_cancel₀ (one_div_ne_zero Real.pi_pos.ne') hparseval

private lemma neuCoeff_parseval {f : ℝ → ℝ} (hf : IsSmoothCompactlySupportedInIoo f) :
    (1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, f x) ^ 2 + ∑' k : ℕ, (neuCoeff f (k + 1)) ^ 2 =
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let feven : ℝ → ℂ := fun x => ((f x + f (-x) : ℝ) : ℂ)
  have hfeven_cont : Continuous feven :=
    Complex.continuous_ofReal.comp (hf.1.continuous.add (hf.1.continuous.comp continuous_neg))
  have hL2 : MemLp feven 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hfeven_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hfeven_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hparseval := tsum_sq_fourierCoeffOn hpi hL2
  have hf_neg_zero : ∀ x : ℝ, 0 ≤ x → f (-x) = 0 := by
    intro x hx
    rcases hf with ⟨_, c, d, hc, _, _, hzero⟩
    exact hzero (-x) (fun h => by linarith [h.1])
  have hfc : ∀ n : ℤ, fourierCoeffOn hpi feven n =
      (1 / (Real.pi : ℂ)) * ∫ x in (0 : ℝ)..Real.pi, ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have hsplit : ∫ x in (-Real.pi)..Real.pi,
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x =
        (∫ x in (-Real.pi)..(0 : ℝ), fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x) +
        (∫ x in (0 : ℝ)..Real.pi, fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x) := by
      have hc : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x) :=
        ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).smul hfeven_cont
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)).symm
    rw [hsplit]
    have hneg_part : ∫ x in (-Real.pi)..(0 : ℝ),
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun x : ℝ => fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x) (a := 0) (b := Real.pi)
      rw [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [fourier_neg_pi, smul_eq_mul]
      have hfx : f (-x) = 0 := hf_neg_zero x hx.1
      have hfeven_neg : feven (-x) = (f x : ℂ) := by simp [feven, hfx]
      rw [hfeven_neg]
      have hexp : -Complex.I * (n : ℂ) * ((-x : ℝ) : ℂ) = Complex.I * (n : ℂ) * (x : ℂ) := by
        push_cast; ring
      rw [hexp]
    have hpos_part : ∫ x in (0 : ℝ)..Real.pi,
        fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • feven x =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [fourier_neg_pi, smul_eq_mul]
      have hfx : f (-x) = 0 := hf_neg_zero x hx.1
      simp [feven, hfx]
    rw [hneg_part, hpos_part]
    have hint1 : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ))
        volume 0 Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hf.1.continuous)).intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ))
        volume 0 Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hf.1.continuous)).intervalIntegrable 0 Real.pi
    rw [← intervalIntegral.integral_add hint1 hint2]
    have hcomb : ∀ x : ℝ,
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) +
        Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (f x : ℂ) =
        (2 : ℂ) * ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) := fun x => by
      have hcos : (Real.cos ((n : ℝ) * x) : ℂ) =
          (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) + Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : (((n : ℝ) * x : ℝ) : ℂ) * Complex.I = Complex.I * (n : ℂ) * (x : ℂ) := by push_cast; ring
        have h2 : -(((n : ℝ) * x : ℝ) : ℂ) * Complex.I = -Complex.I * (n : ℂ) * (x : ℂ) := by push_cast; ring
        rw [h2, h1]
      rw [Complex.ofReal_mul, hcos]
      ring
    simp_rw [hcomb, intervalIntegral.integral_const_mul]
    rw [Complex.real_smul]
    have h2pi : ((1 / (Real.pi - -Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
      rw [Complex.ofReal_div, Complex.ofReal_one]; congr 1; push_cast; ring
    rw [h2pi]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi0]
  have hnorm_zero : ‖fourierCoeffOn hpi feven 0‖ ^ 2 =
      (1 / Real.pi) * ((1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, f x) ^ 2) := by
    rw [hfc 0]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_ofReal]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
    field_simp [Real.pi_pos.ne']
  have hnorm_pos : ∀ k : ℕ, ‖fourierCoeffOn hpi feven ((k + 1 : ℕ) : ℤ)‖ ^ 2 =
      (1 / (2 * Real.pi)) * (neuCoeff f (k + 1)) ^ 2 := fun k => by
    rw [hfc ((k + 1 : ℕ) : ℤ), intervalIntegral.integral_ofReal]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
    have hneu : neuCoeff f (k + 1) =
        Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
      unfold neuCoeff neuEig
      simp_rw [show ∀ x : ℝ, f x * (Real.sqrt (2 / Real.pi) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
          Real.sqrt (2 / Real.pi) * (f x * Real.cos (((k + 1 : ℕ) : ℝ) * x)) by intros; ring,
        intervalIntegral.integral_const_mul]
    rw [hneu, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp [Real.pi_pos.ne']
  have hnorm_neg : ∀ k : ℕ, ‖fourierCoeffOn hpi feven (-((k + 1 : ℕ) : ℤ))‖ ^ 2 =
      (1 / (2 * Real.pi)) * (neuCoeff f (k + 1)) ^ 2 := fun k => by
    rw [hfc (-((k + 1 : ℕ) : ℤ))]
    set m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hInt : (∫ x in (0 : ℝ)..Real.pi, ((f x * Real.cos ((m : ℝ) * x) : ℝ) : ℂ)) =
        (((∫ x in (0 : ℝ)..Real.pi, f x * Real.cos (((k + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      congr 1; dsimp [m]; push_cast; rw [neg_mul, Real.cos_neg]
    rw [hInt]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
    have hneu : neuCoeff f (k + 1) =
        Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
      unfold neuCoeff neuEig
      simp_rw [show ∀ x : ℝ, f x * (Real.sqrt (2 / Real.pi) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
          Real.sqrt (2 / Real.pi) * (f x * Real.cos (((k + 1 : ℕ) : ℝ) * x)) by intros; ring,
        intervalIntegral.integral_const_mul]
    rw [hneu, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hRHS : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖feven x‖ ^ 2 =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
    have hnorm_eq : ∀ x : ℝ, ‖feven x‖ ^ 2 = (f x + f (-x)) ^ 2 := fun x => by
      dsimp [feven]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    have hc : Continuous (fun x : ℝ => (f x + f (-x)) ^ 2) :=
      (hf.1.continuous.add (hf.1.continuous.comp continuous_neg)).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), (f x + f (-x)) ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg (fun x : ℝ => (f x + f (-x)) ^ 2)
        (a := 0) (b := Real.pi)
      rw [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [hf_neg_zero x hx.1]; ring
    have hpos_int : ∫ x in (0 : ℝ)..Real.pi, (f x + f (-x)) ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [hf_neg_zero x hx.1]; ring
    rw [hneg_int, hpos_int, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
    ring
  rw [tsum_int_split (hasSum_sq_fourierCoeffOn hpi hL2).summable, hnorm_zero] at hparseval
  simp_rw [hnorm_pos, hnorm_neg] at hparseval
  have hcombine : ∀ k : ℕ, (1 / (2 * Real.pi)) * (neuCoeff f (k + 1)) ^ 2 +
      (1 / (2 * Real.pi)) * (neuCoeff f (k + 1)) ^ 2 = (1 / Real.pi) * (neuCoeff f (k + 1)) ^ 2 := fun k => by
    ring
  simp_rw [hcombine, tsum_mul_left] at hparseval
  rw [← mul_add, hRHS] at hparseval
  exact mul_left_cancel₀ (one_div_ne_zero Real.pi_pos.ne') hparseval

private lemma add_isSmoothCompactlySupported {v g : ℝ → ℝ}
    (hv : IsSmoothCompactlySupportedInIoo v) (hg : IsSmoothCompactlySupportedInIoo g) :
    IsSmoothCompactlySupportedInIoo (fun x => v x + g x) := by
  rcases hv with ⟨hv_sm, c1, d1, hc1, hcd1, hd1, hv0⟩
  rcases hg with ⟨hg_sm, c2, d2, hc2, hcd2, hd2, hg0⟩
  refine ⟨hv_sm.add hg_sm, min c1 c2, max d1 d2, lt_min hc1 hc2,
    le_trans (min_le_left _ _) (hcd1.trans (le_max_left _ _)), max_lt hd1 hd2, ?_⟩
  intro x hx
  have h1 : x ∉ Set.Icc c1 d1 := fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  have h2 : x ∉ Set.Icc c2 d2 := fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  simp [hv0 x h1, hg0 x h2]

private lemma dirCoeff_orth_of_disjoint {v g : ℝ → ℝ}
    (hv : IsSmoothCompactlySupportedInIoo v) (hg : IsSmoothCompactlySupportedInIoo g)
    (hdisj : ∀ x : ℝ, v x * g x = 0) :
    ∑' k : ℕ, dirCoeff v (k + 1) * dirCoeff g (k + 1) = 0 := by
  have hv_sq : Summable (fun k : ℕ => (dirCoeff v (k + 1)) ^ 2) := by
    rcases dirCoeff_decay4 hv with ⟨C, hC0, hC⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (C ^ 2))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have h1 : (dirCoeff v (k + 1)) ^ 2 ≤ (C / n ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (C / n ^ 4) ^ 2 ≤ C ^ 2 * (n ^ 2)⁻¹ := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (sq_nonneg C)
    exact h1.trans h3
  have hg_sq : Summable (fun k : ℕ => (dirCoeff g (k + 1)) ^ 2) := by
    rcases dirCoeff_decay4 hg with ⟨C, hC0, hC⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (C ^ 2))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have h1 : (dirCoeff g (k + 1)) ^ 2 ≤ (C / n ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (C / n ^ 4) ^ 2 ≤ C ^ 2 * (n ^ 2)⁻¹ := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (sq_nonneg C)
    exact h1.trans h3
  have hprod : Summable (fun k : ℕ => dirCoeff v (k + 1) * dirCoeff g (k + 1)) := by
    refine Summable.of_norm_bounded (g := fun k => (dirCoeff v (k + 1)) ^ 2 + (dirCoeff g (k + 1)) ^ 2)
      (hv_sq.add hg_sq) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (dirCoeff v (k + 1)), sq_abs (dirCoeff g (k + 1)),
      sq_nonneg (|dirCoeff v (k + 1)| - |dirCoeff g (k + 1)|)]
  have hp_v := dirCoeff_parseval hv
  have hp_g := dirCoeff_parseval hg
  have hp_vg := dirCoeff_parseval (add_isSmoothCompactlySupported hv hg)
  have hadd_c : ∀ k : ℕ, dirCoeff (fun x => v x + g x) (k + 1) =
      dirCoeff v (k + 1) + dirCoeff g (k + 1) := fun k => by
    unfold dirCoeff
    simp_rw [add_mul]
    exact intervalIntegral.integral_add
      ((hv.1.continuous.mul (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi)
      ((hg.1.continuous.mul (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi)
  have hLHS : ∑' k : ℕ, (dirCoeff (fun x => v x + g x) (k + 1)) ^ 2 =
      (∑' k : ℕ, (dirCoeff v (k + 1)) ^ 2) +
      2 * (∑' k : ℕ, dirCoeff v (k + 1) * dirCoeff g (k + 1)) +
      (∑' k : ℕ, (dirCoeff g (k + 1)) ^ 2) := by
    have hrew : ∀ k : ℕ, (dirCoeff (fun x => v x + g x) (k + 1)) ^ 2 =
        ((dirCoeff v (k + 1)) ^ 2 + 2 * (dirCoeff v (k + 1) * dirCoeff g (k + 1))) +
        (dirCoeff g (k + 1)) ^ 2 := fun k => by rw [hadd_c k]; ring
    simp_rw [hrew]
    rw [((hv_sq.add (hprod.mul_left 2)).tsum_add hg_sq), hv_sq.tsum_add (hprod.mul_left 2), tsum_mul_left]
  have hRHS : ∫ x in (0 : ℝ)..Real.pi, (v x + g x) ^ 2 =
      (∫ x in (0 : ℝ)..Real.pi, (v x) ^ 2) + (∫ x in (0 : ℝ)..Real.pi, (g x) ^ 2) := by
    have hrew : ∀ x : ℝ, (v x + g x) ^ 2 = (v x) ^ 2 + (g x) ^ 2 := fun x => by
      have := hdisj x; nlinarith
    simp_rw [hrew]
    exact intervalIntegral.integral_add
      ((hv.1.continuous.pow 2).intervalIntegrable 0 Real.pi)
      ((hg.1.continuous.pow 2).intervalIntegrable 0 Real.pi)
  rw [hLHS, hRHS] at hp_vg
  linarith

private lemma neuCoeff_orth_of_disjoint {v g : ℝ → ℝ}
    (hv : IsSmoothCompactlySupportedInIoo v) (hg : IsSmoothCompactlySupportedInIoo g)
    (hdisj : ∀ x : ℝ, v x * g x = 0) :
    (1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, v x) * (∫ x in (0 : ℝ)..Real.pi, g x) +
      ∑' k : ℕ, neuCoeff v (k + 1) * neuCoeff g (k + 1) = 0 := by
  have hv_sq : Summable (fun k : ℕ => (neuCoeff v (k + 1)) ^ 2) := by
    rcases neuCoeff_decay4 hv with ⟨C, hC0, hC⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (C ^ 2))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have h1 : (neuCoeff v (k + 1)) ^ 2 ≤ (C / n ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (C / n ^ 4) ^ 2 ≤ C ^ 2 * (n ^ 2)⁻¹ := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (sq_nonneg C)
    exact h1.trans h3
  have hg_sq : Summable (fun k : ℕ => (neuCoeff g (k + 1)) ^ 2) := by
    rcases neuCoeff_decay4 hg with ⟨C, hC0, hC⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (C ^ 2))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have h1 : (neuCoeff g (k + 1)) ^ 2 ≤ (C / n ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (C / n ^ 4) ^ 2 ≤ C ^ 2 * (n ^ 2)⁻¹ := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (sq_nonneg C)
    exact h1.trans h3
  have hprod : Summable (fun k : ℕ => neuCoeff v (k + 1) * neuCoeff g (k + 1)) := by
    refine Summable.of_norm_bounded (g := fun k => (neuCoeff v (k + 1)) ^ 2 + (neuCoeff g (k + 1)) ^ 2)
      (hv_sq.add hg_sq) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (neuCoeff v (k + 1)), sq_abs (neuCoeff g (k + 1)),
      sq_nonneg (|neuCoeff v (k + 1)| - |neuCoeff g (k + 1)|)]
  have hp_v := neuCoeff_parseval hv
  have hp_g := neuCoeff_parseval hg
  have hp_vg := neuCoeff_parseval (add_isSmoothCompactlySupported hv hg)
  have hadd_c : ∀ k : ℕ, neuCoeff (fun x => v x + g x) (k + 1) =
      neuCoeff v (k + 1) + neuCoeff g (k + 1) := fun k => by
    unfold neuCoeff
    simp_rw [add_mul]
    exact intervalIntegral.integral_add
      ((hv.1.continuous.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi)
      ((hg.1.continuous.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi)
  have hadd_int : ∫ x in (0 : ℝ)..Real.pi, (v x + g x) =
      (∫ x in (0 : ℝ)..Real.pi, v x) + (∫ x in (0 : ℝ)..Real.pi, g x) :=
    intervalIntegral.integral_add
      (hv.1.continuous.intervalIntegrable 0 Real.pi) (hg.1.continuous.intervalIntegrable 0 Real.pi)
  have hLHS : ∑' k : ℕ, (neuCoeff (fun x => v x + g x) (k + 1)) ^ 2 =
      (∑' k : ℕ, (neuCoeff v (k + 1)) ^ 2) +
      2 * (∑' k : ℕ, neuCoeff v (k + 1) * neuCoeff g (k + 1)) +
      (∑' k : ℕ, (neuCoeff g (k + 1)) ^ 2) := by
    have hrew : ∀ k : ℕ, (neuCoeff (fun x => v x + g x) (k + 1)) ^ 2 =
        ((neuCoeff v (k + 1)) ^ 2 + 2 * (neuCoeff v (k + 1) * neuCoeff g (k + 1))) +
        (neuCoeff g (k + 1)) ^ 2 := fun k => by rw [hadd_c k]; ring
    simp_rw [hrew]
    rw [((hv_sq.add (hprod.mul_left 2)).tsum_add hg_sq), hv_sq.tsum_add (hprod.mul_left 2), tsum_mul_left]
  have hRHS : ∫ x in (0 : ℝ)..Real.pi, (v x + g x) ^ 2 =
      (∫ x in (0 : ℝ)..Real.pi, (v x) ^ 2) + (∫ x in (0 : ℝ)..Real.pi, (g x) ^ 2) := by
    have hrew : ∀ x : ℝ, (v x + g x) ^ 2 = (v x) ^ 2 + (g x) ^ 2 := fun x => by
      have := hdisj x; nlinarith
    simp_rw [hrew]
    exact intervalIntegral.integral_add
      ((hv.1.continuous.pow 2).intervalIntegrable 0 Real.pi)
      ((hg.1.continuous.pow 2).intervalIntegrable 0 Real.pi)
  rw [hadd_int, hLHS, hRHS] at hp_vg
  linarith

-- ============================================================================
-- Section 4: Closed-form Dirichlet and Neumann Poisson kernels
-- ============================================================================

private lemma poisson_denom_pos {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

private lemma tsum_r_pow_cos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ∑' k : ℕ, r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) - 1) / 2 := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hznorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hgeom : HasSum (fun k : ℕ => z ^ (k + 1)) (z * (1 - z)⁻¹) := by
    have h := (hasSum_geometric_of_norm_lt_one hznorm).mul_left z
    simpa [pow_succ'] using h
  have hre := Complex.reCLM.hasSum hgeom
  have hterm : ∀ k : ℕ, (z ^ (k + 1)).re = r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := fun k => by
    have hpow : z ^ (k + 1) = ((r ^ (k + 1) : ℝ) : ℂ) * Complex.exp (((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hpow, Complex.exp_mul_I]
    rw [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have hval : (z * (1 - z)⁻¹).re = ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) - 1) / 2 := by
    have hz_re : z.re = r * Real.cos θ := by
      dsimp [z]; rw [Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero]
    have hz_im : z.im = r * Real.sin θ := by
      dsimp [z]; rw [Complex.exp_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.cos_ofReal_im, zero_add, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re,
        mul_zero, add_zero]
    have h1z_re : (1 - z).re = 1 - r * Real.cos θ := by simp [hz_re]
    have h1z_im : (1 - z).im = -(r * Real.sin θ) := by simp [hz_im]
    have hnsq : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      rw [Complex.normSq_apply, h1z_re, h1z_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hden : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := (poisson_denom_pos hr0.le hr1).ne'
    have hinv_re : (1 - z)⁻¹.re = (1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
      rw [Complex.inv_re, h1z_re, hnsq]
    have hinv_im : (1 - z)⁻¹.im = (r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
      rw [Complex.inv_im, h1z_im, hnsq]; ring
    rw [Complex.mul_re, hz_re, hz_im, hinv_re, hinv_im]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hnum : 2 * (r * Real.cos θ * (1 - r * Real.cos θ) - r * Real.sin θ * (r * Real.sin θ)) =
        (1 - r ^ 2) - (1 - 2 * r * Real.cos θ + r ^ 2) := by
      linear_combination (-2 * r ^ 2) * hsc
    calc
      r * Real.cos θ * ((1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2)) -
          r * Real.sin θ * (r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2))
        = (2 * (r * Real.cos θ * (1 - r * Real.cos θ) - r * Real.sin θ * (r * Real.sin θ))) /
            (2 * (1 - 2 * r * Real.cos θ + r ^ 2)) := by field_simp [hden]
      _ = ((1 - r ^ 2) - (1 - 2 * r * Real.cos θ + r ^ 2)) /
            (2 * (1 - 2 * r * Real.cos θ + r ^ 2)) := by rw [hnum]
      _ = ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) - 1) / 2 := by
            rw [div_mul_eq_div_div_swap, sub_div, div_self hden]
  have hsum_eq := hre.tsum_eq
  simp only [Complex.reCLM_apply] at hsum_eq
  simp_rw [hterm] at hsum_eq
  rw [hsum_eq, hval]

private lemma tsum_r_pow_sin_mul_sin {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x y : ℝ) :
    ∑' k : ℕ, r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.sin (((k + 1 : ℕ) : ℝ) * y) =
      r * (1 - r ^ 2) * Real.sin x * Real.sin y /
        ((1 - 2 * r * Real.cos (x - y) + r ^ 2) * (1 - 2 * r * Real.cos (x + y) + r ^ 2)) := by
  have hsum_cos : ∀ θ : ℝ, Summable (fun k : ℕ => r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := fun θ => by
    refine Summable.of_norm_bounded (g := fun k => r ^ (k + 1))
      ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
    calc r ^ (k + 1) * |Real.cos _| ≤ r ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hr0.le _)
      _ = r ^ (k + 1) := mul_one _
  have hrew : ∀ k : ℕ,
      r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.sin (((k + 1 : ℕ) : ℝ) * y) =
      (1 / 2) * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (x - y)) -
        r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (x + y))) := fun k => by
    have h1 : ((k + 1 : ℕ) : ℝ) * (x - y) = ((k + 1 : ℕ) : ℝ) * x - ((k + 1 : ℕ) : ℝ) * y := by ring
    have h2 : ((k + 1 : ℕ) : ℝ) * (x + y) = ((k + 1 : ℕ) : ℝ) * x + ((k + 1 : ℕ) : ℝ) * y := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrew, tsum_mul_left]
  rw [(hsum_cos (x - y)).tsum_sub (hsum_cos (x + y)),
    tsum_r_pow_cos hr0 hr1 (x - y), tsum_r_pow_cos hr0 hr1 (x + y)]
  have hd1 : 1 - 2 * r * Real.cos (x - y) + r ^ 2 ≠ 0 := (poisson_denom_pos hr0.le hr1).ne'
  have hd2 : 1 - 2 * r * Real.cos (x + y) + r ^ 2 ≠ 0 := (poisson_denom_pos hr0.le hr1).ne'
  have hdiff : Real.cos (x - y) - Real.cos (x + y) = 2 * Real.sin x * Real.sin y := by
    rw [Real.cos_sub, Real.cos_add]; ring
  field_simp [hd1, hd2]
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma tsum_r_pow_cos_mul_cos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x y : ℝ) :
    1 / 2 + ∑' k : ℕ, r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((k + 1 : ℕ) : ℝ) * y) =
      (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x - y) + r ^ 2)) +
      (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x + y) + r ^ 2)) := by
  have hsum_cos : ∀ θ : ℝ, Summable (fun k : ℕ => r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := fun θ => by
    refine Summable.of_norm_bounded (g := fun k => r ^ (k + 1))
      ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
    calc r ^ (k + 1) * |Real.cos _| ≤ r ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hr0.le _)
      _ = r ^ (k + 1) := mul_one _
  have hrew : ∀ k : ℕ,
      r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((k + 1 : ℕ) : ℝ) * y) =
      (1 / 2) * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (x - y)) +
        r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (x + y))) := fun k => by
    have h1 : ((k + 1 : ℕ) : ℝ) * (x - y) = ((k + 1 : ℕ) : ℝ) * x - ((k + 1 : ℕ) : ℝ) * y := by ring
    have h2 : ((k + 1 : ℕ) : ℝ) * (x + y) = ((k + 1 : ℕ) : ℝ) * x + ((k + 1 : ℕ) : ℝ) * y := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrew, tsum_mul_left]
  rw [(hsum_cos (x - y)).tsum_add (hsum_cos (x + y)),
    tsum_r_pow_cos hr0 hr1 (x - y), tsum_r_pow_cos hr0 hr1 (x + y)]
  have hd1 : 1 - 2 * r * Real.cos (x - y) + r ^ 2 ≠ 0 := (poisson_denom_pos hr0.le hr1).ne'
  have hd2 : 1 - 2 * r * Real.cos (x + y) + r ^ 2 ≠ 0 := (poisson_denom_pos hr0.le hr1).ne'
  field_simp [hd1, hd2]
  ring

-- ============================================================================
-- Section 5: Subordination formula `n^s = C_s⁻¹ ∫_0^∞ (1 - e^{-nt}) t^{-1-s} dt`
-- ============================================================================

private lemma integrableOn_subord_scaled {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-(a * t))) * t ^ (-1 - s)) (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; rcases le_or_gt t 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr h
    · rintro (⟨ht, _⟩ | ht); exact ht; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ => a * t ^ (-s)) (Set.Ioc (0 : ℝ) 1) := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (r := -s) (a := 0) (b := 1) (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul a
    refine hdom.mono' ?_ ?_
    · exact ((continuousOn_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const (fun t ht => Or.inl ht.1.ne'))).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have h1 : 0 ≤ 1 - Real.exp (-(a * t)) := by
        have : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h2 : 1 - Real.exp (-(a * t)) ≤ a * t := by
        have := Real.add_one_le_exp (-(a * t))
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht0.le _))]
      calc (1 - Real.exp (-(a * t))) * t ^ (-1 - s) ≤ (a * t) * t ^ (-1 - s) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)
        _ = a * (t ^ (1 : ℝ) * t ^ (-1 - s)) := by rw [Real.rpow_one]; ring
        _ = a * t ^ (-s) := by rw [← Real.rpow_add ht0]; congr 2; ring
  · have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 - s)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · exact ((continuousOn_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const (fun t ht => Or.inl (lt_trans zero_lt_one ht).ne'))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have h1 : 0 ≤ 1 - Real.exp (-(a * t)) := by
        have : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h2 : 1 - Real.exp (-(a * t)) ≤ 1 := by linarith [Real.exp_pos (-(a * t))]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht0.le _))]
      calc (1 - Real.exp (-(a * t))) * t ^ (-1 - s) ≤ 1 * t ^ (-1 - s) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-1 - s) := one_mul _

private lemma integrableOn_subord_base {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) * t ^ (-1 - s)) (Set.Ioi (0 : ℝ)) := by
  simpa [one_mul] using integrableOn_subord_scaled hs0 hs1 zero_lt_one

private lemma subord_const_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-1 - s) := by
  have hint := integrableOn_subord_base hs0 hs1
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans zero_lt_one ht.1
  have hge : ∫ t in Set.Ioc (1 : ℝ) 2, (1 - Real.exp (-t)) * t ^ (-1 - s) ≤
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-1 - s) := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (by linarith [ht.out] : -t ≤ 0)]
    exact mul_nonneg h1 (Real.rpow_nonneg ht.out.le _)
  have hc : 0 < (1 - Real.exp (-1)) * (2 : ℝ) ^ (-1 - s) := by
    have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 0 < (2 : ℝ) ^ (-1 - s) := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (by linarith) h2
  have hlow : (1 - Real.exp (-1)) * (2 : ℝ) ^ (-1 - s) ≤
      ∫ t in Set.Ioc (1 : ℝ) 2, (1 - Real.exp (-t)) * t ^ (-1 - s) := by
    have hmono : ∫ _ in Set.Ioc (1 : ℝ) 2, ((1 - Real.exp (-1)) * (2 : ℝ) ^ (-1 - s)) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, (1 - Real.exp (-t)) * t ^ (-1 - s) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc ?_
      intro t ht
      have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) := by
        have := Real.exp_le_exp.mpr (by linarith [ht.1] : -t ≤ -1)
        linarith
      have h2 : (2 : ℝ) ^ (-1 - s) ≤ t ^ (-1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
      have h10 : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (by linarith)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hmono
    linarith
  linarith

private lemma subord_identity {s a : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1) (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(a * t))) * t ^ (-1 - s) =
      a ^ s * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-1 - s) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-1 - s)) 0 ha
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(a * t))) * (a * t) ^ (-1 - s) =
      a ^ (-1 - s) * ((1 - Real.exp (-(a * t))) * t ^ (-1 - s)) := fun t ht => by
    rw [Real.mul_rpow ha.le ht.out.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul] at hcomp
  have ha1 : a ^ (-1 - s) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hpow : a⁻¹ / a ^ (-1 - s) = a ^ s := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_sub ha]
    congr 1; ring
  have hres := congr_arg (fun z => z / a ^ (-1 - s)) hcomp
  rw [mul_div_cancel_left₀ _ ha1, mul_div_right_comm, hpow] at hres
  exact hres

-- ============================================================================
-- Section 6: Explicit bump functions & strict negativity on `(0, π) \ K`
-- ============================================================================

private noncomputable def bumpV : ContDiffBump (Real.pi / 4 : ℝ) where
  rIn := Real.pi / 16
  rOut := Real.pi / 8
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

private noncomputable def bumpG : ContDiffBump (3 * Real.pi / 4 : ℝ) where
  rIn := Real.pi / 16
  rOut := Real.pi / 8
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

private lemma bumpV_zero_outside {x : ℝ} (hx : x ∉ Set.Icc (Real.pi / 8) (3 * Real.pi / 8)) :
    bumpV x = 0 := by
  apply bumpV.zero_of_le_dist
  rw [Real.dist_eq]
  change Real.pi / 8 ≤ |x - Real.pi / 4|
  by_cases h1 : x < Real.pi / 8
  · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
  · push Not at h1
    have h2 : 3 * Real.pi / 8 < x := by
      by_contra hle; push Not at hle; exact hx ⟨h1, hle⟩
    rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith

private lemma bumpG_zero_outside {x : ℝ} (hx : x ∉ Set.Icc (5 * Real.pi / 8) (7 * Real.pi / 8)) :
    bumpG x = 0 := by
  apply bumpG.zero_of_le_dist
  rw [Real.dist_eq]
  change Real.pi / 8 ≤ |x - 3 * Real.pi / 4|
  by_cases h1 : x < 5 * Real.pi / 8
  · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
  · push Not at h1
    have h2 : 7 * Real.pi / 8 < x := by
      by_contra hle; push Not at hle; exact hx ⟨h1, hle⟩
    rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith

private lemma bumpV_smooth : IsSmoothCompactlySupportedInIoo bumpV :=
  ⟨bumpV.contDiff, Real.pi / 8, 3 * Real.pi / 8, by positivity, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], fun _ hx => bumpV_zero_outside hx⟩

private lemma bumpG_smooth : IsSmoothCompactlySupportedInIoo bumpG :=
  ⟨bumpG.contDiff, 5 * Real.pi / 8, 7 * Real.pi / 8, by positivity, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], fun _ hx => bumpG_zero_outside hx⟩

private lemma bumpV_one_on {x : ℝ} (hx : x ∈ Set.Icc (3 * Real.pi / 16) (5 * Real.pi / 16)) :
    bumpV x = 1 := by
  apply bumpV.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - Real.pi / 4| ≤ Real.pi / 16
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

private lemma bumpG_one_on {x : ℝ} (hx : x ∈ Set.Icc (11 * Real.pi / 16) (13 * Real.pi / 16)) :
    bumpG x = 1 := by
  apply bumpG.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - 3 * Real.pi / 4| ≤ Real.pi / 16
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

private lemma bumpV_bumpG_disjoint (x : ℝ) : bumpV x * bumpG x = 0 := by
  by_cases hx : x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8)
  · have hg : x ∉ Set.Icc (5 * Real.pi / 8) (7 * Real.pi / 8) := fun h => by
      linarith [hx.2, h.1, Real.pi_pos]
    rw [bumpG_zero_outside hg, mul_zero]
  · rw [bumpV_zero_outside hx, zero_mul]

-- Positive lower bound on the Dirichlet Poisson quadratic form for `t > 0`.
private lemma dir_poisson_quad_eq (t : ℝ) (ht : 0 < t) :
    ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1) =
      (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        bumpG x * bumpV y *
          (Real.exp (-t) * (1 - Real.exp (-t) ^ 2) * Real.sin x * Real.sin y /
            ((1 - 2 * Real.exp (-t) * Real.cos (x - y) + Real.exp (-t) ^ 2) *
             (1 - 2 * Real.exp (-t) * Real.cos (x + y) + Real.exp (-t) ^ 2))) := by
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrpow : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) = r ^ (k + 1) := fun k => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hrpow]
  -- Swap `tsum` with double integral on `[0, π] × [0, π]`.
  let μπ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc 0 Real.pi)).prod (volume.restrict (Set.Ioc 0 Real.pi))
  have hterm : ∀ k : ℕ,
      r ^ (k + 1) * dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1) =
      (2 / Real.pi) * ∫ p : ℝ × ℝ,
        (bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) ∂μπ := by
    intro k
    have hsplit : ∫ p : ℝ × ℝ,
        (bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) ∂μπ =
        ∫ x in Set.Ioc (0 : ℝ) Real.pi, ∫ y in Set.Ioc (0 : ℝ) Real.pi,
          (bumpG x * bumpV y *
            (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.sin (((k + 1 : ℕ) : ℝ) * y))) := by
      have hc : Continuous (fun p : ℝ × ℝ =>
          bumpG p.1 * bumpV p.2 *
            (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) :=
        ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul
          ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
      have hint : Integrable (fun p : ℝ × ℝ =>
          bumpG p.1 * bumpV p.2 *
            (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) μπ := by
        dsimp [μπ]; rw [Measure.prod_restrict]
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_prod _ hint
    rw [hsplit]
    simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hfactor : ∀ x : ℝ, (∫ y in (0 : ℝ)..Real.pi,
        bumpG x * bumpV y * (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) *
          Real.sin (((k + 1 : ℕ) : ℝ) * y))) =
        (r ^ (k + 1) * (bumpG x * Real.sin (((k + 1 : ℕ) : ℝ) * x))) *
          ∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.sin (((k + 1 : ℕ) : ℝ) * y) := fun x => by
      simp_rw [show ∀ y : ℝ, bumpG x * bumpV y * (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) *
          Real.sin (((k + 1 : ℕ) : ℝ) * y)) =
          (r ^ (k + 1) * (bumpG x * Real.sin (((k + 1 : ℕ) : ℝ) * x))) *
          (bumpV y * Real.sin (((k + 1 : ℕ) : ℝ) * y)) by intros; ring,
        intervalIntegral.integral_const_mul]
    simp_rw [hfactor, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    unfold dirCoeff dirEig
    simp_rw [show ∀ (f : ℝ → ℝ) (y : ℝ), f y * (Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * y)) =
        Real.sqrt (2 / Real.pi) * (f y * Real.sin (((k + 1 : ℕ) : ℝ) * y)) by intros; ring,
      intervalIntegral.integral_const_mul]
    have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc
      r ^ (k + 1) * (Real.sqrt (2 / Real.pi) * ∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.sin (((k + 1 : ℕ) : ℝ) * y)) *
          (Real.sqrt (2 / Real.pi) * ∫ y in (0 : ℝ)..Real.pi, bumpG y * Real.sin (((k + 1 : ℕ) : ℝ) * y))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (r ^ (k + 1) * (∫ y in (0 : ℝ)..Real.pi, bumpG y * Real.sin (((k + 1 : ℕ) : ℝ) * y)) *
              (∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.sin (((k + 1 : ℕ) : ℝ) * y))) := by ring
      _ = (2 / Real.pi) * _ := by rw [hsq]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hF_int : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) μπ := fun k => by
    dsimp [μπ]; rw [Measure.prod_restrict]
    have hc : Continuous (fun p : ℝ × ℝ =>
        bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))) :=
      ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF_sum : Summable (fun k : ℕ => ∫ p : ℝ × ℝ,
      ‖bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))‖ ∂μπ) := by
    have hgeom : Summable (fun k : ℕ => (Real.pi ^ 2) * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_) hgeom
    have hle : ∫ p : ℝ × ℝ, ‖bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2))‖ ∂μπ ≤
        ∫ _ : ℝ × ℝ, r ^ (k + 1) ∂μπ := by
      have hfin : IsFiniteMeasure μπ := by
        dsimp [μπ]; infer_instance
      refine integral_mono (hF_int k).norm (integrable_const _) (fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg bumpG.nonneg, abs_of_nonneg bumpV.nonneg, abs_of_pos (pow_pos hr0 _)]
      have h1 : bumpG p.1 ≤ 1 := bumpG.le_one
      have h2 : bumpV p.2 ≤ 1 := bumpV.le_one
      have h3 : |Real.sin (((k + 1 : ℕ) : ℝ) * p.1)| ≤ 1 := Real.abs_sin_le_one _
      have h4 : |Real.sin (((k + 1 : ℕ) : ℝ) * p.2)| ≤ 1 := Real.abs_sin_le_one _
      have hprod1 : bumpG p.1 * bumpV p.2 ≤ 1 := by nlinarith [bumpG.nonneg (x := p.1), bumpV.nonneg (x := p.2)]
      have hprod2 : |Real.sin (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * p.2)| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin (((k + 1 : ℕ) : ℝ) * p.1)), abs_nonneg (Real.sin (((k + 1 : ℕ) : ℝ) * p.2))]
      have hmul : r ^ (k + 1) * |Real.sin (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * p.2)| ≤
          r ^ (k + 1) := by nlinarith [pow_pos hr0 (k + 1)]
      calc bumpG p.1 * bumpV p.2 *
            (r ^ (k + 1) * |Real.sin (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * p.2)|)
          ≤ 1 * r ^ (k + 1) := mul_le_mul hprod1 hmul (by positivity) zero_le_one
        _ = r ^ (k + 1) := one_mul _
    calc
      ∫ p : ℝ × ℝ, _ ∂μπ ≤ ∫ _ : ℝ × ℝ, r ^ (k + 1) ∂μπ := hle
      _ = Real.pi ^ 2 * r ^ (k + 1) := by
          dsimp [μπ]; rw [integral_const, smul_eq_mul, Measure.prod_restrict, Measure.real_def]
          simp [Measure.prod_prod, Real.volume_Ioc, Real.pi_pos.le, ENNReal.toReal_mul, sq]
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have htsum_pt : ∀ p : ℝ × ℝ,
      ∑' k : ℕ, bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.1) * Real.sin (((k + 1 : ℕ) : ℝ) * p.2)) =
      bumpG p.1 * bumpV p.2 *
        (r * (1 - r ^ 2) * Real.sin p.1 * Real.sin p.2 /
          ((1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2) * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2))) := fun p => by
    rw [tsum_mul_left, tsum_r_pow_sin_mul_sin hr0 hr1 p.1 p.2]
  simp_rw [htsum_pt]
  have hc_lim : Continuous (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        (r * (1 - r ^ 2) * Real.sin p.1 * Real.sin p.2 /
          ((1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2) * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2)))) := by
    refine ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul ?_
    refine Continuous.div
      (((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
        (Real.continuous_sin.comp continuous_snd)))
      (((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
          (continuous_fst.sub continuous_snd)))).add continuous_const).mul
       ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
          (continuous_fst.add continuous_snd)))).add continuous_const))
      (fun p => mul_ne_zero (poisson_denom_pos hr0.le hr1).ne' (poisson_denom_pos hr0.le hr1).ne')
  have hint_lim : Integrable (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        (r * (1 - r ^ 2) * Real.sin p.1 * Real.sin p.2 /
          ((1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2) * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2)))) μπ := by
    dsimp [μπ]; rw [Measure.prod_restrict]
    exact (hc_lim.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_prod _ hint_lim]
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]

private lemma neu_poisson_quad_eq (t : ℝ) (ht : 0 < t) :
    (1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, bumpV x) * (∫ x in (0 : ℝ)..Real.pi, bumpG x) +
      ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1) =
      (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        bumpG x * bumpV y *
          ((1 - Real.exp (-t) ^ 2) / (4 * (1 - 2 * Real.exp (-t) * Real.cos (x - y) + Real.exp (-t) ^ 2)) +
           (1 - Real.exp (-t) ^ 2) / (4 * (1 - 2 * Real.exp (-t) * Real.cos (x + y) + Real.exp (-t) ^ 2))) := by
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrpow : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) = r ^ (k + 1) := fun k => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hrpow]
  let μπ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc 0 Real.pi)).prod (volume.restrict (Set.Ioc 0 Real.pi))
  have hterm : ∀ k : ℕ,
      r ^ (k + 1) * neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1) =
      (2 / Real.pi) * ∫ p : ℝ × ℝ,
        (bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) ∂μπ := by
    intro k
    have hc : Continuous (fun p : ℝ × ℝ =>
        bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) :=
      ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
    have hint : Integrable (fun p : ℝ × ℝ =>
        bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) μπ := by
      dsimp [μπ]; rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_prod _ hint]
    simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hfactor : ∀ x : ℝ, (∫ y in (0 : ℝ)..Real.pi,
        bumpG x * bumpV y * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) *
          Real.cos (((k + 1 : ℕ) : ℝ) * y))) =
        (r ^ (k + 1) * (bumpG x * Real.cos (((k + 1 : ℕ) : ℝ) * x))) *
          ∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.cos (((k + 1 : ℕ) : ℝ) * y) := fun x => by
      simp_rw [show ∀ y : ℝ, bumpG x * bumpV y * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * x) *
          Real.cos (((k + 1 : ℕ) : ℝ) * y)) =
          (r ^ (k + 1) * (bumpG x * Real.cos (((k + 1 : ℕ) : ℝ) * x))) *
          (bumpV y * Real.cos (((k + 1 : ℕ) : ℝ) * y)) by intros; ring,
        intervalIntegral.integral_const_mul]
    simp_rw [hfactor, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    unfold neuCoeff neuEig
    simp_rw [show ∀ (f : ℝ → ℝ) (y : ℝ), f y * (Real.sqrt (2 / Real.pi) * Real.cos (((k + 1 : ℕ) : ℝ) * y)) =
        Real.sqrt (2 / Real.pi) * (f y * Real.cos (((k + 1 : ℕ) : ℝ) * y)) by intros; ring,
      intervalIntegral.integral_const_mul]
    have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc
      r ^ (k + 1) * (Real.sqrt (2 / Real.pi) * ∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.cos (((k + 1 : ℕ) : ℝ) * y)) *
          (Real.sqrt (2 / Real.pi) * ∫ y in (0 : ℝ)..Real.pi, bumpG y * Real.cos (((k + 1 : ℕ) : ℝ) * y))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (r ^ (k + 1) * (∫ y in (0 : ℝ)..Real.pi, bumpG y * Real.cos (((k + 1 : ℕ) : ℝ) * y)) *
              (∫ y in (0 : ℝ)..Real.pi, bumpV y * Real.cos (((k + 1 : ℕ) : ℝ) * y))) := by ring
      _ = (2 / Real.pi) * _ := by rw [hsq]
  have hconst_part : (1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, bumpV x) * (∫ x in (0 : ℝ)..Real.pi, bumpG x) =
      (2 / Real.pi) * ∫ p : ℝ × ℝ, (bumpG p.1 * bumpV p.2 * (1 / 2)) ∂μπ := by
    have hc : Continuous (fun p : ℝ × ℝ => bumpG p.1 * bumpV p.2 * (1 / 2 : ℝ)) :=
      ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul continuous_const
    have hint : Integrable (fun p : ℝ × ℝ => bumpG p.1 * bumpV p.2 * (1 / 2 : ℝ)) μπ := by
      dsimp [μπ]; rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_prod _ hint]
    simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hfac : ∀ x : ℝ, (∫ y in (0 : ℝ)..Real.pi, bumpG x * bumpV y * (1 / 2 : ℝ)) =
        (bumpG x * (1 / 2 : ℝ)) * ∫ y in (0 : ℝ)..Real.pi, bumpV y := fun x => by
      simp_rw [show ∀ y : ℝ, bumpG x * bumpV y * (1 / 2 : ℝ) = (bumpG x * (1 / 2 : ℝ)) * bumpV y by intros; ring,
        intervalIntegral.integral_const_mul]
    simp_rw [hfac, intervalIntegral.integral_mul_const]
    ring
  rw [hconst_part]
  simp_rw [hterm, tsum_mul_left]
  rw [← mul_add]
  congr 1
  have hF_int : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) μπ := fun k => by
    dsimp [μπ]; rw [Measure.prod_restrict]
    have hc : Continuous (fun p : ℝ × ℝ =>
        bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) :=
      ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF_sum : Summable (fun k : ℕ => ∫ p : ℝ × ℝ,
      ‖bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))‖ ∂μπ) := by
    have hgeom : Summable (fun k : ℕ => (Real.pi ^ 2) * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_) hgeom
    have hle : ∫ p : ℝ × ℝ, ‖bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))‖ ∂μπ ≤
        ∫ _ : ℝ × ℝ, r ^ (k + 1) ∂μπ := by
      have hfin : IsFiniteMeasure μπ := by dsimp [μπ]; infer_instance
      refine integral_mono (hF_int k).norm (integrable_const _) (fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg bumpG.nonneg, abs_of_nonneg bumpV.nonneg, abs_of_pos (pow_pos hr0 _)]
      have h1 : bumpG p.1 ≤ 1 := bumpG.le_one
      have h2 : bumpV p.2 ≤ 1 := bumpV.le_one
      have h3 : |Real.cos (((k + 1 : ℕ) : ℝ) * p.1)| ≤ 1 := Real.abs_cos_le_one _
      have h4 : |Real.cos (((k + 1 : ℕ) : ℝ) * p.2)| ≤ 1 := Real.abs_cos_le_one _
      have hprod1 : bumpG p.1 * bumpV p.2 ≤ 1 := by nlinarith [bumpG.nonneg (x := p.1), bumpV.nonneg (x := p.2)]
      have hprod2 : |Real.cos (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * p.2)| ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos (((k + 1 : ℕ) : ℝ) * p.1)), abs_nonneg (Real.cos (((k + 1 : ℕ) : ℝ) * p.2))]
      have hmul : r ^ (k + 1) * |Real.cos (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * p.2)| ≤
          r ^ (k + 1) := by nlinarith [pow_pos hr0 (k + 1)]
      calc bumpG p.1 * bumpV p.2 *
            (r ^ (k + 1) * |Real.cos (((k + 1 : ℕ) : ℝ) * p.1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * p.2)|)
          ≤ 1 * r ^ (k + 1) := mul_le_mul hprod1 hmul (by positivity) zero_le_one
        _ = r ^ (k + 1) := one_mul _
    calc
      ∫ p : ℝ × ℝ, _ ∂μπ ≤ ∫ _ : ℝ × ℝ, r ^ (k + 1) ∂μπ := hle
      _ = Real.pi ^ 2 * r ^ (k + 1) := by
          dsimp [μπ]; rw [integral_const, smul_eq_mul, Measure.prod_restrict, Measure.real_def]
          simp [Measure.prod_prod, Real.volume_Ioc, Real.pi_pos.le, ENNReal.toReal_mul, sq]
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hint_const : Integrable (fun p : ℝ × ℝ => bumpG p.1 * bumpV p.2 * (1 / 2 : ℝ)) μπ := by
    dsimp [μπ]; rw [Measure.prod_restrict]
    have hc : Continuous (fun p : ℝ × ℝ => bumpG p.1 * bumpV p.2 * (1 / 2 : ℝ)) :=
      ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul continuous_const
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hc_sum : Continuous (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        ((1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2)) +
         (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2)))) := by
    refine ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul ?_
    refine Continuous.add
      (Continuous.div continuous_const
        (continuous_const.mul ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
          (continuous_fst.sub continuous_snd)))).add continuous_const))
        (fun p => mul_ne_zero (by norm_num) (poisson_denom_pos hr0.le hr1).ne'))
      (Continuous.div continuous_const
        (continuous_const.mul ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
          (continuous_fst.add continuous_snd)))).add continuous_const))
        (fun p => mul_ne_zero (by norm_num) (poisson_denom_pos hr0.le hr1).ne'))
  have hint_lim : Integrable (fun p : ℝ × ℝ =>
      bumpG p.1 * bumpV p.2 *
        ((1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2)) +
         (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2)))) μπ := by
    dsimp [μπ]; rw [Measure.prod_restrict]
    exact (hc_sum.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have htsum_pt : ∀ p : ℝ × ℝ,
      bumpG p.1 * bumpV p.2 * (1 / 2) +
      ∑' k : ℕ, bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2)) =
      bumpG p.1 * bumpV p.2 *
        ((1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2)) +
         (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2))) := fun p => by
    rw [tsum_mul_left, ← mul_add, tsum_r_pow_cos_mul_cos hr0 hr1 p.1 p.2]
  have hint_tsum : Integrable (fun p : ℝ × ℝ =>
      ∑' k : ℕ, bumpG p.1 * bumpV p.2 *
        (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) μπ := by
    have heq : (fun p : ℝ × ℝ =>
        ∑' k : ℕ, bumpG p.1 * bumpV p.2 *
          (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.1) * Real.cos (((k + 1 : ℕ) : ℝ) * p.2))) =
        fun p => (bumpG p.1 * bumpV p.2 *
          ((1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 - p.2) + r ^ 2)) +
           (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (p.1 + p.2) + r ^ 2)))) -
          bumpG p.1 * bumpV p.2 * (1 / 2) := by
      ext p; linarith [htsum_pt p]
    rw [heq]
    exact hint_lim.sub hint_const
  rw [← integral_add hint_const hint_tsum]
  simp_rw [htsum_pt]
  rw [MeasureTheory.integral_prod _ hint_lim]
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]

-- Helper: integrability of `(∑' k, (1 - e^{-(k+1)t}) a k) * t^{-1-s}` on `(0, ∞)` when `∑ (k+1)|a k| < ∞`.
private lemma integrableOn_subord_tsum {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {a : ℕ → ℝ}
    (ha_lin : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |a k|)) :
    IntegrableOn (fun t : ℝ => (∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k) * t ^ (-1 - s))
      (Set.Ioi (0 : ℝ)) := by
  have ha_abs : Summable (fun k : ℕ => |a k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) ha_lin
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    nlinarith [abs_nonneg (a k)]
  have hcont_S : ContinuousOn (fun t : ℝ => ∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k)
      (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_tsum (u := fun k => |a k|)
      (fun k => ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).mul continuous_const).continuousOn)
      ha_abs (fun k t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : 0 ≤ 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
      have : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.out, (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)])
      linarith
    have h2 : 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) * t))]
    rw [abs_of_nonneg h1]
    nlinarith [abs_nonneg (a k)]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; rcases le_or_gt t 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr h
    · rintro (⟨ht, _⟩ | ht); exact ht; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · let C1 : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * |a k|
    have hdom : IntegrableOn (fun t : ℝ => C1 * t ^ (-s)) (Set.Ioc (0 : ℝ) 1) := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (r := -s) (a := 0) (b := 1) (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul C1
    refine hdom.mono' ?_ ?_
    · exact ((hcont_S.mono (fun t ht => ht.1)).mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const (fun t ht => Or.inl ht.1.ne'))).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hts : |∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k| ≤ C1 * t := by
        have hsum_bd : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |a k| * t) := ha_lin.mul_right t
        have hsum_norm : Summable (fun k : ℕ => ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_bd
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : 0 ≤ 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
            linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht0, (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)] :
              -(((k + 1 : ℕ) : ℝ) * t) ≤ 0)]
          have h2 : 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ ((k + 1 : ℕ) : ℝ) * t := by
            have := Real.add_one_le_exp (-(((k + 1 : ℕ) : ℝ) * t)); linarith
          rw [abs_of_nonneg h1]
          nlinarith [abs_nonneg (a k)]
        calc |∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k|
            = ‖∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * |a k| * t := by
              refine hsum_norm.tsum_le_tsum (fun k => ?_) hsum_bd
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : 0 ≤ 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
                linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht0, (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)] :
                  -(((k + 1 : ℕ) : ℝ) * t) ≤ 0)]
              have h2 : 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ ((k + 1 : ℕ) : ℝ) * t := by
                have := Real.add_one_le_exp (-(((k + 1 : ℕ) : ℝ) * t)); linarith
              rw [abs_of_nonneg h1]; nlinarith [abs_nonneg (a k)]
          _ = C1 * t := by rw [tsum_mul_right]
      calc |∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k| * t ^ (-1 - s)
          ≤ (C1 * t) * t ^ (-1 - s) := mul_le_mul_of_nonneg_right hts (Real.rpow_nonneg ht0.le _)
        _ = C1 * (t ^ (1 : ℝ) * t ^ (-1 - s)) := by rw [Real.rpow_one]; ring
        _ = C1 * t ^ (-s) := by rw [← Real.rpow_add ht0]; congr 2; ring
  · let C2 : ℝ := ∑' k : ℕ, |a k|
    have hdom : IntegrableOn (fun t : ℝ => C2 * t ^ (-1 - s)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C2
    refine hdom.mono' ?_ ?_
    · exact ((hcont_S.mono (fun t ht => lt_trans zero_lt_one ht)).mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const (fun t ht => Or.inl (lt_trans zero_lt_one ht).ne'))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hts : |∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k| ≤ C2 := by
        have hsum_norm : Summable (fun k : ℕ => ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha_abs
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : 0 ≤ 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
            linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht0, (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)] :
              -(((k + 1 : ℕ) : ℝ) * t) ≤ 0)]
          have h2 : 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) * t))]
          rw [abs_of_nonneg h1]; nlinarith [abs_nonneg (a k)]
        calc |∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k|
            = ‖∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' k : ℕ, |a k| := by
              refine hsum_norm.tsum_le_tsum (fun k => ?_) ha_abs
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : 0 ≤ 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
                linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht0, (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)] :
                  -(((k + 1 : ℕ) : ℝ) * t) ≤ 0)]
              have h2 : 1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) * t))]
              rw [abs_of_nonneg h1]; nlinarith [abs_nonneg (a k)]
      exact mul_le_mul_of_nonneg_right hts (Real.rpow_nonneg ht0.le _)

-- Strict negativity of `∫_0^π bumpG * specFracDir (s/2) bumpV` for any `s ∈ (0, 1)`.
private lemma integral_bumpG_specFracDir_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in (0 : ℝ)..Real.pi, bumpG x * specFracDir (s / 2) bumpV x < 0 := by
  rw [integral_mul_specFracDir bumpG.continuous bumpV_smooth (by linarith)]
  let a : ℕ → ℝ := fun k => dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1)
  have ha_orth : ∑' k : ℕ, a k = 0 := dirCoeff_orth_of_disjoint bumpV_smooth bumpG_smooth bumpV_bumpG_disjoint
  have hsum_a : Summable a := by
    rcases dirCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
    rcases dirCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
    refine Summable.of_norm_bounded (g := fun k => (Cv * Cg) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (summable_inv_sq_succ.mul_left _) (fun k => ?_)
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |dirCoeff bumpV (k + 1)| * |dirCoeff bumpG (k + 1)| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) :=
      mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (Cv / n ^ 4) * (Cg / n ^ 4) ≤ Cv * Cg * (n ^ 2)⁻¹ := by
      have hn0 : n ≠ 0 := by positivity
      have hrew : (Cv / n ^ 4) * (Cg / n ^ 4) = Cv * Cg * (n ^ 8)⁻¹ := by field_simp [hn0]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (mul_nonneg hCv0 hCg0)
    exact h1.trans h3
  let Cs : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-1 - s)
  have hCs_pos : 0 < Cs := subord_const_pos hs0 hs1
  -- Show `Cs * (∑' k, ((k+1)^2)^(s/2) * a k) = - ∫ t in Ioi 0, Q(t) * t^{-1-s} < 0`.
  have hF_int : ∀ k : ℕ, Integrable
      (fun t : ℝ => (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k)
      (volume.restrict (Set.Ioi 0)) := fun k =>
    (integrableOn_subord_scaled hs0 hs1 (by positivity)).mul_const (a k)
  have hF_sum : Summable (fun k : ℕ => ∫ t in Set.Ioi (0 : ℝ),
      ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖) := by
    have hterm_eq : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖ =
        Cs * ((((k + 1 : ℕ) : ℝ) ^ s) * |a k|) := fun k => by
      have hcongr : Set.EqOn
          (fun t : ℝ => ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖)
          (fun t : ℝ => ((1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s)) * |a k|)
          (Set.Ioi 0) := fun t ht => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
          (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht.out, (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)] : -(((k+1:ℕ):ℝ) * t) ≤ 0)])
          (Real.rpow_nonneg ht.out.le _))]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
        subord_identity hs0 hs1 (by positivity)]
      ring
    simp_rw [hterm_eq]
    rcases dirCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
    rcases dirCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
    refine Summable.mul_left Cs ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (Cv * Cg))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have hns : n ^ s ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hs1.le
    rw [Real.rpow_one] at hns
    have h1 : |a k| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) := by
      dsimp [a]; rw [abs_mul]; exact mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
    have h2 : n ^ 3 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    calc n ^ s * |a k| ≤ n * ((Cv / n ^ 4) * (Cg / n ^ 4)) :=
          mul_le_mul hns h1 (abs_nonneg _) (by positivity)
      _ = Cv * Cg * (n ^ 7)⁻¹ := by
          have hn0 : n ≠ 0 := by positivity
          field_simp [hn0]
      _ ≤ Cv * Cg * (n ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num)))
            (mul_nonneg hCv0 hCg0)
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hLHS_eq : ∑' k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
      Cs * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1) := by
    have h1 : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
        Cs * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1)) := fun k => by
      rw [integral_mul_const, subord_identity hs0 hs1 (by positivity),
        sq_rpow_eq (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      have hs2 : 2 * (s / 2) = s := by ring
      rw [hs2]; dsimp [a]; ring
    simp_rw [h1, tsum_mul_left]
  -- Simplify integrand on `Ioi 0`: `∑' k, (1 - e^{-(k+1)t}) t^{-1-s} a k = - Q(t) t^{-1-s}`.
  let Q : ℝ → ℝ := fun t =>
    ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * dirCoeff bumpV (k + 1) * dirCoeff bumpG (k + 1)
  have hRHS_eq : Set.EqOn
      (fun t : ℝ => ∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k)
      (fun t : ℝ => -(Q t * t ^ (-1 - s))) (Set.Ioi 0) := by
    intro t ht
    have hsum_e : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * a k) := by
      refine Summable.of_norm_bounded (g := fun k => ‖a k‖) hsum_a.norm (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      have hle : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.out, (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)])
      nlinarith [abs_nonneg (a k)]
    have hrew : ∀ k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
        t ^ (-1 - s) * (a k - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * a k) := fun k => by ring
    simp_rw [hrew, tsum_mul_left]
    rw [hsum_a.tsum_sub hsum_e, ha_orth, zero_sub]
    dsimp [Q, a]
    simp_rw [mul_assoc]
    ring
  rw [hLHS_eq, setIntegral_congr_fun measurableSet_Ioi hRHS_eq, integral_neg] at hswap
  -- Show `∫ t in Ioi 0, Q t * t ^ (-1 - s) > 0`!
  have hQ_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Q t := fun t ht => by
    dsimp [Q]; rw [dir_poisson_quad_eq t ht.out]
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg Real.pi_pos.le (fun x hx => ?_)
    refine intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy => ?_)
    have hr0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.out])
    have h1r2 : 0 ≤ 1 - Real.exp (-t) ^ 2 := by nlinarith
    have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
    have hden : 0 < (1 - 2 * Real.exp (-t) * Real.cos (x - y) + Real.exp (-t) ^ 2) *
        (1 - 2 * Real.exp (-t) * Real.cos (x + y) + Real.exp (-t) ^ 2) :=
      mul_pos (poisson_denom_pos hr0.le hr1) (poisson_denom_pos hr0.le hr1)
    exact mul_nonneg (mul_nonneg bumpG.nonneg bumpV.nonneg) (div_nonneg (by positivity) hden.le)
  have hQ_int : IntegrableOn (fun t : ℝ => Q t * t ^ (-1 - s)) (Set.Ioi 0) := by
    have ha_lin : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |a k|) := by
      rcases dirCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
      rcases dirCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (summable_inv_sq_succ.mul_left (Cv * Cg))
      set n : ℝ := ((k + 1 : ℕ) : ℝ)
      have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
      have h1 : |a k| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) := by
        dsimp [a]; rw [abs_mul]; exact mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
      calc n * |a k| ≤ n * ((Cv / n ^ 4) * (Cg / n ^ 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Cv * Cg * (n ^ 7)⁻¹ := by
            have hn0 : n ≠ 0 := by positivity
            field_simp [hn0]
        _ ≤ Cv * Cg * (n ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num)))
              (mul_nonneg hCv0 hCg0)
    have htot := integrableOn_subord_tsum hs0 hs1 ha_lin
    have hcongr : Set.EqOn
        (fun t : ℝ => (∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k) * t ^ (-1 - s))
        (fun t : ℝ => -(Q t * t ^ (-1 - s))) (Set.Ioi 0) := by
      intro t ht
      have h1 := hRHS_eq ht
      dsimp only at h1 ⊢
      have hrew : (∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k) * t ^ (-1 - s) =
          ∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k := by
        rw [← tsum_mul_right]; congr 1; ext k; ring
      rw [hrew, h1]
    have hneg := htot.congr_fun hcongr measurableSet_Ioi
    simpa using hneg.neg
  -- Lower bound on `t ∈ (1, 2]`: on `x ∈ [11π/16, 13π/16]`, `y ∈ [3π/16, 5π/16]`, `bumpG = bumpV = 1`, `sin ≥ 1/2`.
  have hQ_pos_on : ∀ t ∈ Set.Ioc (1 : ℝ) 2,
      (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) *
        (Real.exp (-2) * (1 - Real.exp (-1) ^ 2) * (1 / 2) * (1 / 2) / 16) ≤ Q t := by
    intro t ht
    set r : ℝ := Real.exp (-t)
    have hr_lo : Real.exp (-2) ≤ r := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hr_hi : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [ht.1])
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
    have h1r2 : 1 - Real.exp (-1) ^ 2 ≤ 1 - r ^ 2 := by nlinarith
    have h1e1 : 0 < 1 - Real.exp (-1) ^ 2 := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-1)]
    let Kxy : ℝ → ℝ → ℝ := fun x y =>
      bumpG x * bumpV y *
        (r * (1 - r ^ 2) * Real.sin x * Real.sin y /
          ((1 - 2 * r * Real.cos (x - y) + r ^ 2) * (1 - 2 * r * Real.cos (x + y) + r ^ 2)))
    have hK_cont : Continuous (fun p : ℝ × ℝ => Kxy p.1 p.2) := by
      refine ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul ?_
      refine Continuous.div
        (((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
          (Real.continuous_sin.comp continuous_snd)))
        (((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
            (continuous_fst.sub continuous_snd)))).add continuous_const).mul
         ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
            (continuous_fst.add continuous_snd)))).add continuous_const))
        (fun p => mul_ne_zero (poisson_denom_pos hr0.le hr1).ne' (poisson_denom_pos hr0.le hr1).ne')
    have hK_nn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Kxy x y := fun x hx y hy => by
      have hden : 0 < (1 - 2 * r * Real.cos (x - y) + r ^ 2) * (1 - 2 * r * Real.cos (x + y) + r ^ 2) :=
        mul_pos (poisson_denom_pos hr0.le hr1) (poisson_denom_pos hr0.le hr1)
      exact mul_nonneg (mul_nonneg bumpG.nonneg bumpV.nonneg)
        (div_nonneg (by
          have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
          have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
          have hsy := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
          positivity) hden.le)
    let c0 : ℝ := Real.exp (-2) * (1 - Real.exp (-1) ^ 2) * (1 / 2) * (1 / 2) / 16
    have hK_box : ∀ x ∈ Set.Icc (11 * Real.pi / 16) (13 * Real.pi / 16),
        ∀ y ∈ Set.Icc (3 * Real.pi / 16) (5 * Real.pi / 16), c0 ≤ Kxy x y := by
      intro x hx y hy
      have hGx : bumpG x = 1 := bumpG_one_on hx
      have hVy : bumpV y = 1 := bumpV_one_on hy
      have hsin_x : 1 / 2 ≤ Real.sin x := by
        rw [← Real.sin_pi_sub]
        have harg : Real.pi / 6 ≤ Real.pi - x := by linarith [hx.2, Real.pi_pos]
        have harg2 : Real.pi - x ≤ Real.pi / 2 := by linarith [hx.1, Real.pi_pos]
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harg2 harg
        rwa [Real.sin_pi_div_six] at hmono
      have hsin_y : 1 / 2 ≤ Real.sin y := by
        have harg : Real.pi / 6 ≤ y := by linarith [hy.1, Real.pi_pos]
        have harg2 : y ≤ Real.pi / 2 := by linarith [hy.2, Real.pi_pos]
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harg2 harg
        rwa [Real.sin_pi_div_six] at hmono
      have hnum : Real.exp (-2) * (1 - Real.exp (-1) ^ 2) * (1 / 2) * (1 / 2) ≤
          r * (1 - r ^ 2) * Real.sin x * Real.sin y := by
        have h1 : Real.exp (-2) * (1 - Real.exp (-1) ^ 2) ≤ r * (1 - r ^ 2) :=
          mul_le_mul hr_lo h1r2 h1e1.le hr0.le
        have h2 : (1 / 2 : ℝ) * (1 / 2) ≤ Real.sin x * Real.sin y :=
          mul_le_mul hsin_x hsin_y (by norm_num) (by linarith)
        have h3 := mul_le_mul h1 h2 (by norm_num) (by nlinarith)
        linarith
      have hden_le : (1 - 2 * r * Real.cos (x - y) + r ^ 2) * (1 - 2 * r * Real.cos (x + y) + r ^ 2) ≤ 16 := by
        have hd1 : 1 - 2 * r * Real.cos (x - y) + r ^ 2 ≤ 4 := by
          have := Real.neg_one_le_cos (x - y); nlinarith
        have hd2 : 1 - 2 * r * Real.cos (x + y) + r ^ 2 ≤ 4 := by
          have := Real.neg_one_le_cos (x + y); nlinarith
        nlinarith [poisson_denom_pos (θ := x - y) hr0.le hr1, poisson_denom_pos (θ := x + y) hr0.le hr1]
      have hden_pos : 0 < (1 - 2 * r * Real.cos (x - y) + r ^ 2) * (1 - 2 * r * Real.cos (x + y) + r ^ 2) :=
        mul_pos (poisson_denom_pos hr0.le hr1) (poisson_denom_pos hr0.le hr1)
      dsimp [Kxy, c0]
      rw [hGx, hVy, one_mul, one_mul]
      exact div_le_div₀ (by nlinarith [Real.exp_pos (-2)]) hnum hden_pos hden_le
    dsimp [Q]; rw [dir_poisson_quad_eq t (by linarith [ht.1])]
    have hinner : ∀ x ∈ Set.Icc (11 * Real.pi / 16) (13 * Real.pi / 16),
        (Real.pi / 8) * c0 ≤ ∫ y in (0 : ℝ)..Real.pi, Kxy x y := by
      intro x hx
      have hcx : Continuous (fun y => Kxy x y) := hK_cont.comp (continuous_const.prodMk continuous_id)
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcx.intervalIntegrable 0 (3 * Real.pi / 16))
        (hcx.intervalIntegrable (3 * Real.pi / 16) Real.pi)).symm
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcx.intervalIntegrable (3 * Real.pi / 16) (5 * Real.pi / 16))
        (hcx.intervalIntegrable (5 * Real.pi / 16) Real.pi)).symm
      have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..(3 * Real.pi / 16), Kxy x y :=
        intervalIntegral.integral_nonneg (by positivity) (fun y hy =>
          hK_nn x ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩ y ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)
      have hnn2 : 0 ≤ ∫ y in (5 * Real.pi / 16)..Real.pi, Kxy x y :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun y hy =>
          hK_nn x ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩ y ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
      have hmid : (∫ _ in (3 * Real.pi / 16)..(5 * Real.pi / 16), c0) ≤
          ∫ y in (3 * Real.pi / 16)..(5 * Real.pi / 16), Kxy x y :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hcx.intervalIntegrable _ _) (fun y hy => hK_box x hx y hy)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
      have hlen : 5 * Real.pi / 16 - 3 * Real.pi / 16 = Real.pi / 8 := by ring
      rw [hlen] at hmid
      linarith
    have houter_cont : Continuous (fun x => ∫ y in (0 : ℝ)..Real.pi, Kxy x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont 0 Real.pi
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (houter_cont.intervalIntegrable 0 (11 * Real.pi / 16))
      (houter_cont.intervalIntegrable (11 * Real.pi / 16) Real.pi)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (houter_cont.intervalIntegrable (11 * Real.pi / 16) (13 * Real.pi / 16))
      (houter_cont.intervalIntegrable (13 * Real.pi / 16) Real.pi)).symm
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(11 * Real.pi / 16), ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_nonneg (by positivity) (fun x hx =>
        intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy =>
          hK_nn x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ y hy))
    have hnn2 : 0 ≤ ∫ x in (13 * Real.pi / 16)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun x hx =>
        intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy =>
          hK_nn x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ y hy))
    have hmid : (∫ _ in (11 * Real.pi / 16)..(13 * Real.pi / 16), (Real.pi / 8) * c0) ≤
        ∫ x in (11 * Real.pi / 16)..(13 * Real.pi / 16), ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const (houter_cont.intervalIntegrable _ _) hinner
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
    have hlen : 13 * Real.pi / 16 - 11 * Real.pi / 16 = Real.pi / 8 := by ring
    rw [hlen] at hmid
    have htot : (Real.pi / 8) * ((Real.pi / 8) * c0) ≤
        ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, Kxy x y := by linarith
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hcalc : (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) * c0 =
        (2 / Real.pi) * ((Real.pi / 8) * ((Real.pi / 8) * c0)) := by ring
    rw [hcalc]
    exact hmul
  -- Integrate `Q t * t ^ (-1 - s)` on `(0, ∞)` and lower-bound by `(1, 2]`.
  let cQ : ℝ := (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) *
    (Real.exp (-2) * (1 - Real.exp (-1) ^ 2) * (1 / 2) * (1 / 2) / 16)
  have hcQ_pos : 0 < cQ := by
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 0 < 1 - Real.exp (-1) ^ 2 := by nlinarith [Real.exp_pos (-1)]
    dsimp [cQ]; positivity
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans zero_lt_one ht.1
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), Q t * t ^ (-1 - s) := by
    have hge : ∫ t in Set.Ioc (1 : ℝ) 2, Q t * t ^ (-1 - s) ≤
        ∫ t in Set.Ioi (0 : ℝ), Q t * t ^ (-1 - s) := by
      refine setIntegral_mono_set hQ_int ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (hQ_nonneg t ht) (Real.rpow_nonneg ht.out.le _)
    have hlow : ∫ _ in Set.Ioc (1 : ℝ) 2, (cQ * (2 : ℝ) ^ (-1 - s)) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, Q t * t ^ (-1 - s) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hQ_int.mono_set hsub) measurableSet_Ioc ?_
      intro t ht
      have h1 : cQ ≤ Q t := hQ_pos_on t ht
      have h2 : (2 : ℝ) ^ (-1 - s) ≤ t ^ (-1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (hcQ_pos.le.trans h1)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hlow
    have hpos : 0 < cQ * (2 : ℝ) ^ (-1 - s) := mul_pos hcQ_pos (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  nlinarith

-- Strict negativity of `∫_0^π bumpG * specFracNeu (s/2) bumpV` for any `s ∈ (0, 1)`.
private lemma integral_bumpG_specFracNeu_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in (0 : ℝ)..Real.pi, bumpG x * specFracNeu (s / 2) bumpV x < 0 := by
  rw [integral_mul_specFracNeu bumpG.continuous bumpV_smooth (by linarith)]
  let a : ℕ → ℝ := fun k => neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1)
  let c0_orth : ℝ := (1 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, bumpV x) * (∫ x in (0 : ℝ)..Real.pi, bumpG x)
  have ha_orth : c0_orth + ∑' k : ℕ, a k = 0 :=
    neuCoeff_orth_of_disjoint bumpV_smooth bumpG_smooth bumpV_bumpG_disjoint
  have hsum_a : Summable a := by
    rcases neuCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
    rcases neuCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
    refine Summable.of_norm_bounded (g := fun k => (Cv * Cg) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (summable_inv_sq_succ.mul_left _) (fun k => ?_)
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |neuCoeff bumpV (k + 1)| * |neuCoeff bumpG (k + 1)| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) :=
      mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
    have h2 : n ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    have h3 : (Cv / n ^ 4) * (Cg / n ^ 4) ≤ Cv * Cg * (n ^ 2)⁻¹ := by
      have hn0 : n ≠ 0 := by positivity
      have hrew : (Cv / n ^ 4) * (Cg / n ^ 4) = Cv * Cg * (n ^ 8)⁻¹ := by field_simp [hn0]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (mul_nonneg hCv0 hCg0)
    exact h1.trans h3
  let Cs : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-1 - s)
  have hCs_pos : 0 < Cs := subord_const_pos hs0 hs1
  have hF_int : ∀ k : ℕ, Integrable
      (fun t : ℝ => (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k)
      (volume.restrict (Set.Ioi 0)) := fun k =>
    (integrableOn_subord_scaled hs0 hs1 (by positivity)).mul_const (a k)
  have hF_sum : Summable (fun k : ℕ => ∫ t in Set.Ioi (0 : ℝ),
      ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖) := by
    have hterm_eq : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖ =
        Cs * ((((k + 1 : ℕ) : ℝ) ^ s) * |a k|) := fun k => by
      have hcongr : Set.EqOn
          (fun t : ℝ => ‖(1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k‖)
          (fun t : ℝ => ((1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s)) * |a k|)
          (Set.Ioi 0) := fun t ht => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
          (by linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht.out, (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)] : -(((k+1:ℕ):ℝ) * t) ≤ 0)])
          (Real.rpow_nonneg ht.out.le _))]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
        subord_identity hs0 hs1 (by positivity)]
      ring
    simp_rw [hterm_eq]
    rcases neuCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
    rcases neuCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
    refine Summable.mul_left Cs ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (summable_inv_sq_succ.mul_left (Cv * Cg))
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have hns : n ^ s ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hs1.le
    rw [Real.rpow_one] at hns
    have h1 : |a k| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) := by
      dsimp [a]; rw [abs_mul]; exact mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
    calc n ^ s * |a k| ≤ n * ((Cv / n ^ 4) * (Cg / n ^ 4)) :=
          mul_le_mul hns h1 (abs_nonneg _) (by positivity)
      _ = Cv * Cg * (n ^ 7)⁻¹ := by
          have hn0 : n ≠ 0 := by positivity
          field_simp [hn0]
      _ ≤ Cv * Cg * (n ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num)))
            (mul_nonneg hCv0 hCg0)
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hLHS_eq : ∑' k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
      Cs * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1) := by
    have h1 : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
        Cs * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1)) := fun k => by
      rw [integral_mul_const, subord_identity hs0 hs1 (by positivity),
        sq_rpow_eq (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      have hs2 : 2 * (s / 2) = s := by ring
      rw [hs2]; dsimp [a]; ring
    simp_rw [h1, tsum_mul_left]
  let Q : ℝ → ℝ := fun t =>
    c0_orth + ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * neuCoeff bumpV (k + 1) * neuCoeff bumpG (k + 1)
  have hRHS_eq : Set.EqOn
      (fun t : ℝ => ∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k)
      (fun t : ℝ => -(Q t * t ^ (-1 - s))) (Set.Ioi 0) := by
    intro t ht
    have hsum_e : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * a k) := by
      refine Summable.of_norm_bounded (g := fun k => ‖a k‖) hsum_a.norm (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      have hle : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.out, (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)])
      nlinarith [abs_nonneg (a k)]
    have hrew : ∀ k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k =
        t ^ (-1 - s) * (a k - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * a k) := fun k => by ring
    simp_rw [hrew, tsum_mul_left]
    rw [hsum_a.tsum_sub hsum_e]
    have hsum_a_eq : ∑' k : ℕ, a k = -c0_orth := by linarith
    rw [hsum_a_eq]
    dsimp [Q, a]
    simp_rw [mul_assoc]
    ring
  rw [hLHS_eq, setIntegral_congr_fun measurableSet_Ioi hRHS_eq, integral_neg] at hswap
  have hQ_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Q t := fun t ht => by
    dsimp [Q, c0_orth]; rw [neu_poisson_quad_eq t ht.out]
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg Real.pi_pos.le (fun x _ => ?_)
    refine intervalIntegral.integral_nonneg Real.pi_pos.le (fun y _ => ?_)
    have hr0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.out])
    have h1r2 : 0 ≤ 1 - Real.exp (-t) ^ 2 := by nlinarith
    have h1 : 0 ≤ (1 - Real.exp (-t) ^ 2) / (4 * (1 - 2 * Real.exp (-t) * Real.cos (x - y) + Real.exp (-t) ^ 2)) :=
      div_nonneg h1r2 (by linarith [poisson_denom_pos (θ := x - y) hr0.le hr1])
    have h2 : 0 ≤ (1 - Real.exp (-t) ^ 2) / (4 * (1 - 2 * Real.exp (-t) * Real.cos (x + y) + Real.exp (-t) ^ 2)) :=
      div_nonneg h1r2 (by linarith [poisson_denom_pos (θ := x + y) hr0.le hr1])
    exact mul_nonneg (mul_nonneg bumpG.nonneg bumpV.nonneg) (add_nonneg h1 h2)
  have hQ_int : IntegrableOn (fun t : ℝ => Q t * t ^ (-1 - s)) (Set.Ioi 0) := by
    have ha_lin : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |a k|) := by
      rcases neuCoeff_decay4 bumpV_smooth with ⟨Cv, hCv0, hCv⟩
      rcases neuCoeff_decay4 bumpG_smooth with ⟨Cg, hCg0, hCg⟩
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (summable_inv_sq_succ.mul_left (Cv * Cg))
      set n : ℝ := ((k + 1 : ℕ) : ℝ)
      have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
      have h1 : |a k| ≤ (Cv / n ^ 4) * (Cg / n ^ 4) := by
        dsimp [a]; rw [abs_mul]; exact mul_le_mul (hCv k) (hCg k) (abs_nonneg _) (by positivity)
      calc n * |a k| ≤ n * ((Cv / n ^ 4) * (Cg / n ^ 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Cv * Cg * (n ^ 7)⁻¹ := by
            have hn0 : n ≠ 0 := by positivity
            field_simp [hn0]
        _ ≤ Cv * Cg * (n ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num)))
              (mul_nonneg hCv0 hCg0)
    have htot := integrableOn_subord_tsum hs0 hs1 ha_lin
    have hcongr : Set.EqOn
        (fun t : ℝ => (∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k) * t ^ (-1 - s))
        (fun t : ℝ => -(Q t * t ^ (-1 - s))) (Set.Ioi 0) := by
      intro t ht
      have h1 := hRHS_eq ht
      dsimp only at h1 ⊢
      have hrew : (∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * a k) * t ^ (-1 - s) =
          ∑' k : ℕ, (1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) * t ^ (-1 - s) * a k := by
        rw [← tsum_mul_right]; congr 1; ext k; ring
      rw [hrew, h1]
    have hneg := htot.congr_fun hcongr measurableSet_Ioi
    simpa using hneg.neg
  have hQ_pos_on : ∀ t ∈ Set.Ioc (1 : ℝ) 2,
      (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) * ((1 - Real.exp (-1) ^ 2) / 8) ≤ Q t := by
    intro t ht
    set r : ℝ := Real.exp (-t)
    have hr_hi : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [ht.1])
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
    have h1r2 : 1 - Real.exp (-1) ^ 2 ≤ 1 - r ^ 2 := by nlinarith
    have h1e1 : 0 < 1 - Real.exp (-1) ^ 2 := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-1)]
    let Kxy : ℝ → ℝ → ℝ := fun x y =>
      bumpG x * bumpV y *
        ((1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x - y) + r ^ 2)) +
         (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x + y) + r ^ 2)))
    have hK_cont : Continuous (fun p : ℝ × ℝ => Kxy p.1 p.2) := by
      refine ((bumpG.continuous.comp continuous_fst).mul (bumpV.continuous.comp continuous_snd)).mul ?_
      refine Continuous.add
        (Continuous.div continuous_const
          (continuous_const.mul ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
            (continuous_fst.sub continuous_snd)))).add continuous_const))
          (fun p => mul_ne_zero (by norm_num) (poisson_denom_pos hr0.le hr1).ne'))
        (Continuous.div continuous_const
          (continuous_const.mul ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
            (continuous_fst.add continuous_snd)))).add continuous_const))
          (fun p => mul_ne_zero (by norm_num) (poisson_denom_pos hr0.le hr1).ne'))
    have hK_nn : ∀ x y : ℝ, 0 ≤ Kxy x y := fun x y => by
      have h1 : 0 ≤ (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x - y) + r ^ 2)) :=
        div_nonneg (by nlinarith) (by linarith [poisson_denom_pos (θ := x - y) hr0.le hr1])
      have h2 : 0 ≤ (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x + y) + r ^ 2)) :=
        div_nonneg (by nlinarith) (by linarith [poisson_denom_pos (θ := x + y) hr0.le hr1])
      exact mul_nonneg (mul_nonneg bumpG.nonneg bumpV.nonneg) (add_nonneg h1 h2)
    let c0 : ℝ := (1 - Real.exp (-1) ^ 2) / 8
    have hK_box : ∀ x ∈ Set.Icc (11 * Real.pi / 16) (13 * Real.pi / 16),
        ∀ y ∈ Set.Icc (3 * Real.pi / 16) (5 * Real.pi / 16), c0 ≤ Kxy x y := by
      intro x hx y hy
      have hGx : bumpG x = 1 := bumpG_one_on hx
      have hVy : bumpV y = 1 := bumpV_one_on hy
      have hd1 : 4 * (1 - 2 * r * Real.cos (x - y) + r ^ 2) ≤ 16 := by
        have := Real.neg_one_le_cos (x - y); nlinarith
      have hd2 : 4 * (1 - 2 * r * Real.cos (x + y) + r ^ 2) ≤ 16 := by
        have := Real.neg_one_le_cos (x + y); nlinarith
      have h1 : (1 - Real.exp (-1) ^ 2) / 16 ≤
          (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x - y) + r ^ 2)) :=
        div_le_div₀ (by linarith) h1r2 (by linarith [poisson_denom_pos (θ := x - y) hr0.le hr1]) hd1
      have h2 : (1 - Real.exp (-1) ^ 2) / 16 ≤
          (1 - r ^ 2) / (4 * (1 - 2 * r * Real.cos (x + y) + r ^ 2)) :=
        div_le_div₀ (by linarith) h1r2 (by linarith [poisson_denom_pos (θ := x + y) hr0.le hr1]) hd2
      dsimp [Kxy, c0]
      rw [hGx, hVy, one_mul, one_mul]
      linarith
    dsimp [Q, c0_orth]; rw [neu_poisson_quad_eq t (by linarith [ht.1])]
    have hinner : ∀ x ∈ Set.Icc (11 * Real.pi / 16) (13 * Real.pi / 16),
        (Real.pi / 8) * c0 ≤ ∫ y in (0 : ℝ)..Real.pi, Kxy x y := by
      intro x hx
      have hcx : Continuous (fun y => Kxy x y) := hK_cont.comp (continuous_const.prodMk continuous_id)
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcx.intervalIntegrable 0 (3 * Real.pi / 16))
        (hcx.intervalIntegrable (3 * Real.pi / 16) Real.pi)).symm
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcx.intervalIntegrable (3 * Real.pi / 16) (5 * Real.pi / 16))
        (hcx.intervalIntegrable (5 * Real.pi / 16) Real.pi)).symm
      have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..(3 * Real.pi / 16), Kxy x y :=
        intervalIntegral.integral_nonneg (by positivity) (fun y _ => hK_nn x y)
      have hnn2 : 0 ≤ ∫ y in (5 * Real.pi / 16)..Real.pi, Kxy x y :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun y _ => hK_nn x y)
      have hmid : (∫ _ in (3 * Real.pi / 16)..(5 * Real.pi / 16), c0) ≤
          ∫ y in (3 * Real.pi / 16)..(5 * Real.pi / 16), Kxy x y :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hcx.intervalIntegrable _ _) (fun y hy => hK_box x hx y hy)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
      have hlen : 5 * Real.pi / 16 - 3 * Real.pi / 16 = Real.pi / 8 := by ring
      rw [hlen] at hmid
      linarith
    have houter_cont : Continuous (fun x => ∫ y in (0 : ℝ)..Real.pi, Kxy x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont 0 Real.pi
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (houter_cont.intervalIntegrable 0 (11 * Real.pi / 16))
      (houter_cont.intervalIntegrable (11 * Real.pi / 16) Real.pi)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (houter_cont.intervalIntegrable (11 * Real.pi / 16) (13 * Real.pi / 16))
      (houter_cont.intervalIntegrable (13 * Real.pi / 16) Real.pi)).symm
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(11 * Real.pi / 16), ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_nonneg (by positivity) (fun x _ =>
        intervalIntegral.integral_nonneg Real.pi_pos.le (fun y _ => hK_nn x y))
    have hnn2 : 0 ≤ ∫ x in (13 * Real.pi / 16)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun x _ =>
        intervalIntegral.integral_nonneg Real.pi_pos.le (fun y _ => hK_nn x y))
    have hmid : (∫ _ in (11 * Real.pi / 16)..(13 * Real.pi / 16), (Real.pi / 8) * c0) ≤
        ∫ x in (11 * Real.pi / 16)..(13 * Real.pi / 16), ∫ y in (0 : ℝ)..Real.pi, Kxy x y :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const (houter_cont.intervalIntegrable _ _) hinner
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
    have hlen : 13 * Real.pi / 16 - 11 * Real.pi / 16 = Real.pi / 8 := by ring
    rw [hlen] at hmid
    have htot : (Real.pi / 8) * ((Real.pi / 8) * c0) ≤
        ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, Kxy x y := by linarith
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hcalc : (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) * c0 =
        (2 / Real.pi) * ((Real.pi / 8) * ((Real.pi / 8) * c0)) := by ring
    rw [hcalc]
    exact hmul
  let cQ : ℝ := (2 / Real.pi) * (Real.pi / 8) * (Real.pi / 8) * ((1 - Real.exp (-1) ^ 2) / 8)
  have hcQ_pos : 0 < cQ := by
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 0 < 1 - Real.exp (-1) ^ 2 := by nlinarith [Real.exp_pos (-1)]
    dsimp [cQ]; positivity
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans zero_lt_one ht.1
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), Q t * t ^ (-1 - s) := by
    have hge : ∫ t in Set.Ioc (1 : ℝ) 2, Q t * t ^ (-1 - s) ≤
        ∫ t in Set.Ioi (0 : ℝ), Q t * t ^ (-1 - s) := by
      refine setIntegral_mono_set hQ_int ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (hQ_nonneg t ht) (Real.rpow_nonneg ht.out.le _)
    have hlow : ∫ _ in Set.Ioc (1 : ℝ) 2, (cQ * (2 : ℝ) ^ (-1 - s)) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, Q t * t ^ (-1 - s) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hQ_int.mono_set hsub) measurableSet_Ioc ?_
      intro t ht
      have h1 : cQ ≤ Q t := hQ_pos_on t ht
      have h2 : (2 : ℝ) ^ (-1 - s) ≤ t ^ (-1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (hcQ_pos.le.trans h1)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hlow
    have hpos : 0 < cQ * (2 : ℝ) ^ (-1 - s) := mul_pos hcQ_pos (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  nlinarith

-- Helper: `bumpV x = 0` whenever `x ≤ π/8` or `3π/8 ≤ x`.
private lemma bumpV_zero_of_le {x : ℝ} (hx : x ≤ Real.pi / 8 ∨ 3 * Real.pi / 8 ≤ x) :
    bumpV x = 0 := by
  apply bumpV.zero_of_le_dist
  rw [Real.dist_eq]
  change Real.pi / 8 ≤ |x - Real.pi / 4|
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
  · rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith

private lemma integral_bumpV_mul_eq {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ x in (Real.pi / 8)..(3 * Real.pi / 8), bumpV x * F x =
      ∫ x in (0 : ℝ)..Real.pi, bumpV x * F x := by
  have hc : Continuous (fun x => bumpV x * F x) := bumpV.continuous.mul hF
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (Real.pi / 8))
    (hc.intervalIntegrable (Real.pi / 8) Real.pi)).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (Real.pi / 8) (3 * Real.pi / 8))
    (hc.intervalIntegrable (3 * Real.pi / 8) Real.pi)).symm
  have hz1 : ∫ x in (0 : ℝ)..(Real.pi / 8), bumpV x * F x = 0 := by
    have hc0 : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 8), bumpV x * F x = 0 := fun x hx => by
      rw [Set.uIcc_of_le (by positivity)] at hx
      rw [bumpV_zero_of_le (Or.inl hx.2), zero_mul]
    rw [intervalIntegral.integral_congr hc0, intervalIntegral.integral_zero]
  have hz2 : ∫ x in (3 * Real.pi / 8)..Real.pi, bumpV x * F x = 0 := by
    have hc0 : ∀ x ∈ Set.uIcc (3 * Real.pi / 8) Real.pi, bumpV x * F x = 0 := fun x hx => by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      rw [bumpV_zero_of_le (Or.inr hx.1), zero_mul]
    rw [intervalIntegral.integral_congr hc0, intervalIntegral.integral_zero]
  linarith

-- Helper: if a continuous nonnegative function has zero integral on `[a, b]` (`a < b`), it vanishes on `[a, b]`.
private lemma eq_zero_of_integral_sq_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab_lt : a < b)
    (h0 : ∫ x in a..b, f x * f x = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx
  have hsq : ∀ y : ℝ, f y * f y = (f y) ^ 2 := fun y => (sq (f y)).symm
  simp_rw [hsq] at h0
  by_contra hfx
  have hpos : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hfx
  rcases Metric.continuous_iff.mp (hf.pow 2) x ((f x) ^ 2 / 2) (by linarith) with ⟨δ, hδ, hball⟩
  let lo := max a (x - δ / 2)
  let hi := min b (x + δ / 2)
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hab_lt, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hc2 : Continuous (fun y => (f y) ^ 2) := hf.pow 2
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc2.intervalIntegrable a lo) (hc2.intervalIntegrable lo b)).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc2.intervalIntegrable lo hi) (hc2.intervalIntegrable hi b)).symm
  have hnn1 : 0 ≤ ∫ y in a..lo, (f y) ^ 2 :=
    intervalIntegral.integral_nonneg (le_max_left _ _) (fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∫ y in hi..b, (f y) ^ 2 :=
    intervalIntegral.integral_nonneg (min_le_left _ _) (fun _ _ => sq_nonneg _)
  have hmid : (∫ _ in lo..hi, ((f x) ^ 2 / 2)) ≤ ∫ y in lo..hi, (f y) ^ 2 := by
    refine intervalIntegral.integral_mono_on hlo_lt_hi.le intervalIntegrable_const
      (hc2.intervalIntegrable lo hi) (fun y hy => ?_)
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : x - δ / 2 ≤ y := (le_max_right _ _).trans hy.1
        linarith
      · have : y ≤ x + δ / 2 := hy.2.trans (min_le_right _ _)
        linarith
    have hbd := hball y hdist
    rw [Real.dist_eq, abs_lt] at hbd
    simp only [Pi.pow_apply] at hbd
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  have hmid_pos : 0 < (hi - lo) * ((f x) ^ 2 / 2) := mul_pos (sub_pos.mpr hlo_lt_hi) (by linarith)
  linarith

private lemma disproof_main :
    ¬ ((∀ s : ℝ, 0 < s → s < 1 →
        ∀ (a b : ℝ), 0 < a → a < b → b < Real.pi →
        ∀ (u v : ℝ → ℝ),
          IsSmoothCompactlySupportedInIoo u →
          IsSmoothCompactlySupportedInIoo v →
          (∀ x, x ∉ Set.Icc a b → v x = 0) →
          (∫ x in (0 : ℝ)..Real.pi, v x * specFracDir s u x =
            ∫ x in (0 : ℝ)..Real.pi, specFracDir (s / 2) v x * specFracDir (s / 2) u x) ∧
          (∫ x in a..b, v x * specFracDir s u x =
            ∫ x in a..b, specFracDir (s / 2) v x * specFracDir (s / 2) u x)) ∨
      (∀ s : ℝ, 0 < s → s < 1 →
        ∀ (a b : ℝ), 0 < a → a < b → b < Real.pi →
        ∀ (u v : ℝ → ℝ),
          IsSmoothCompactlySupportedInIoo u →
          IsSmoothCompactlySupportedInIoo v →
          (∀ x, x ∉ Set.Icc a b → v x = 0) →
          (∫ x in (0 : ℝ)..Real.pi, v x * specFracNeu s u x =
            ∫ x in (0 : ℝ)..Real.pi, specFracNeu (s / 2) v x * specFracNeu (s / 2) u x) ∧
          (∫ x in a..b, v x * specFracNeu s u x =
            ∫ x in a..b, specFracNeu (s / 2) v x * specFracNeu (s / 2) u x))) := by
  rintro (hDir | hNeu)
  · have h := (hDir (1 / 2) (by norm_num) (by norm_num)
      (Real.pi / 8) (3 * Real.pi / 8) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      bumpV bumpV bumpV_smooth bumpV_smooth (fun _ hx => bumpV_zero_outside hx)).2
    have hglob := global_ibp_dir bumpV_smooth bumpV_smooth (s := 1 / 2) (by norm_num) (by norm_num)
    have hLHS_eq := integral_bumpV_mul_eq (continuous_specFracDir bumpV_smooth (s := 1 / 2) (by norm_num))
    have hc_sq : Continuous (fun x => specFracDir ((1 / 2) / 2) bumpV x * specFracDir ((1 / 2) / 2) bumpV x) :=
      (continuous_specFracDir bumpV_smooth (by norm_num)).mul (continuous_specFracDir bumpV_smooth (by norm_num))
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_sq.intervalIntegrable 0 (Real.pi / 8))
      (hc_sq.intervalIntegrable (Real.pi / 8) Real.pi)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_sq.intervalIntegrable (Real.pi / 8) (3 * Real.pi / 8))
      (hc_sq.intervalIntegrable (3 * Real.pi / 8) Real.pi)).symm
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(Real.pi / 8),
        specFracDir ((1 / 2) / 2) bumpV x * specFracDir ((1 / 2) / 2) bumpV x :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => mul_self_nonneg _)
    have hnn2 : 0 ≤ ∫ x in (3 * Real.pi / 8)..Real.pi,
        specFracDir ((1 / 2) / 2) bumpV x * specFracDir ((1 / 2) / 2) bumpV x :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => mul_self_nonneg _)
    have hzero_tail : ∫ x in (3 * Real.pi / 8)..Real.pi,
        specFracDir ((1 / 2) / 2) bumpV x * specFracDir ((1 / 2) / 2) bumpV x = 0 := by linarith
    have hvan := eq_zero_of_integral_sq_zero (continuous_specFracDir bumpV_smooth (by norm_num))
      (by linarith [Real.pi_pos]) hzero_tail
    have hneg := integral_bumpG_specFracDir_neg (s := 1 / 2) (by norm_num) (by norm_num)
    have hzero_g : ∫ x in (0 : ℝ)..Real.pi, bumpG x * specFracDir ((1 / 2) / 2) bumpV x = 0 := by
      have hc0 : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, bumpG x * specFracDir ((1 / 2) / 2) bumpV x = 0 := fun x hx => by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hx
        by_cases hmem : x ∈ Set.Icc (5 * Real.pi / 8) (7 * Real.pi / 8)
        · rw [hvan x ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩, mul_zero]
        · rw [bumpG_zero_outside hmem, zero_mul]
      rw [intervalIntegral.integral_congr hc0, intervalIntegral.integral_zero]
    linarith
  · have h := (hNeu (1 / 2) (by norm_num) (by norm_num)
      (Real.pi / 8) (3 * Real.pi / 8) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      bumpV bumpV bumpV_smooth bumpV_smooth (fun _ hx => bumpV_zero_outside hx)).2
    have hglob := global_ibp_neu bumpV_smooth bumpV_smooth (s := 1 / 2) (by norm_num) (by norm_num)
    have hLHS_eq := integral_bumpV_mul_eq (continuous_specFracNeu bumpV_smooth (s := 1 / 2) (by norm_num))
    have hc_sq : Continuous (fun x => specFracNeu ((1 / 2) / 2) bumpV x * specFracNeu ((1 / 2) / 2) bumpV x) :=
      (continuous_specFracNeu bumpV_smooth (by norm_num)).mul (continuous_specFracNeu bumpV_smooth (by norm_num))
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_sq.intervalIntegrable 0 (Real.pi / 8))
      (hc_sq.intervalIntegrable (Real.pi / 8) Real.pi)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_sq.intervalIntegrable (Real.pi / 8) (3 * Real.pi / 8))
      (hc_sq.intervalIntegrable (3 * Real.pi / 8) Real.pi)).symm
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(Real.pi / 8),
        specFracNeu ((1 / 2) / 2) bumpV x * specFracNeu ((1 / 2) / 2) bumpV x :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => mul_self_nonneg _)
    have hnn2 : 0 ≤ ∫ x in (3 * Real.pi / 8)..Real.pi,
        specFracNeu ((1 / 2) / 2) bumpV x * specFracNeu ((1 / 2) / 2) bumpV x :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => mul_self_nonneg _)
    have hzero_tail : ∫ x in (3 * Real.pi / 8)..Real.pi,
        specFracNeu ((1 / 2) / 2) bumpV x * specFracNeu ((1 / 2) / 2) bumpV x = 0 := by linarith
    have hvan := eq_zero_of_integral_sq_zero (continuous_specFracNeu bumpV_smooth (by norm_num))
      (by linarith [Real.pi_pos]) hzero_tail
    have hneg := integral_bumpG_specFracNeu_neg (s := 1 / 2) (by norm_num) (by norm_num)
    have hzero_g : ∫ x in (0 : ℝ)..Real.pi, bumpG x * specFracNeu ((1 / 2) / 2) bumpV x = 0 := by
      have hc0 : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, bumpG x * specFracNeu ((1 / 2) / 2) bumpV x = 0 := fun x hx => by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hx
        by_cases hmem : x ∈ Set.Icc (5 * Real.pi / 8) (7 * Real.pi / 8)
        · rw [hvan x ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩, mul_zero]
        · rw [bumpG_zero_outside hmem, zero_mul]
      rw [intervalIntegral.integral_congr hc0, intervalIntegral.integral_zero]
    linarith

end OMA.P_mo_388559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388559.main) :=
  OMA.P_mo_388559.disproof_main
