import OMAStatements.S_mo_235381
import Mathlib

namespace OMA.P_mo_235381
open MeasureTheory Set OMA.S_mo_235381
open scoped BoundedContinuousFunction

noncomputable def F (n : ℕ) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2

theorem int_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ tests n) :
    Integrable (fun x => u x ^ 2) := by
  have hc : Continuous u := hu.1.continuous
  have hc2 : Continuous (fun x => u x ^ 2) := hc.pow 2
  have hcs : HasCompactSupport (fun x => u x ^ 2) := by
    have h := hu.2.1.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
    exact h
  exact hc2.integrable_of_hasCompactSupport hcs

theorem int_V {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) : Integrable (fun x => V x * u x ^ 2) := by
  have hc : Continuous u := hu.1.continuous
  have hc2 : Continuous (fun x => V x * u x ^ 2) := V.continuous.mul (hc.pow 2)
  have hcs : HasCompactSupport (fun x => u x ^ 2) := by
    have h := hu.2.1.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
    exact h
  have hcs2 : HasCompactSupport (fun x => V x * u x ^ 2) := hcs.mul_left
  exact hc2.integrable_of_hasCompactSupport hcs2

theorem F_le {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) : F n V u ≤ F n W u + ‖V - W‖ := by
  unfold F
  have h1 : ∫ x, V x * u x ^ 2 ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
    have hmono : ∫ x, V x * u x ^ 2 ≤ ∫ x, (W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) := by
      apply integral_mono (int_V V hu) ((int_V W hu).add ((int_sq hu).const_mul _))
      intro x
      have hd : V x - W x ≤ ‖V - W‖ := by
        have := (V - W).norm_coe_le_norm x
        rw [Real.norm_eq_abs] at this
        have h' : (V - W) x = V x - W x := rfl
        rw [h'] at this
        exact (le_abs_self _).trans this
      have hsq : 0 ≤ u x ^ 2 := sq_nonneg _
      show V x * u x ^ 2 ≤ W x * u x ^ 2 + ‖V - W‖ * u x ^ 2
      nlinarith
    rw [integral_add (int_V W hu) ((int_sq hu).const_mul _), integral_const_mul, hu.2.2,
      mul_one] at hmono
    exact hmono
  linarith

theorem F_ge {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) : -‖V‖ ≤ F n V u := by
  unfold F
  have h0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h1 : ∫ x, (-‖V‖) * u x ^ 2 ≤ ∫ x, V x * u x ^ 2 := by
    apply integral_mono ((int_sq hu).const_mul _) (int_V V hu)
    intro x
    have hd : -‖V‖ ≤ V x := by
      have := V.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at this
      exact (neg_le_neg this).trans (neg_abs_le _)
    have hsq : 0 ≤ u x ^ 2 := sq_nonneg _
    show -‖V‖ * u x ^ 2 ≤ V x * u x ^ 2
    nlinarith
  rw [integral_const_mul, hu.2.2, mul_one] at h1
  linarith

theorem half {n : ℕ} (hne : (tests n).Nonempty) (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ground n V - ‖V - W‖ ≤ ground n W := by
  unfold ground
  apply le_csInf (hne.image _)
  rintro _ ⟨u, hu, rfl⟩
  have hb : BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
    refine ⟨-‖V‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact F_ge V hv
  have := csInf_le hb ⟨u, hu, rfl⟩
  have h2 := F_le V W hu
  unfold F at h2
  linarith

end OMA.P_mo_235381

open OMA.P_mo_235381 in
theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  have h1 := half hne V W
  have h2 := half hne W V
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor <;> linarith
