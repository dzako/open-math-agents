import OMAStatements.S_mo_420697
import Mathlib

/-!
Proof of mo-420697. The monotonicity hypothesis forces `g` to be the identity: for a unit
vector `v`, let `v0 = g⁻¹ v`. If `v0 = -v`, compare the values at `-v` and `v` on the line
through `v` in direction `v`; otherwise compare the values at `v0` and `v0 + v` on the line
through `v0` in direction `v`. In both cases a unit vector has inner product at least `1`
with `v`, so it equals `v`. With `g = id`, the closed unit ball is the required body.
-/

open Metric NormedSpace Set
open scoped InnerProductSpace

namespace OMA.P_mo_420697

open OMA.S_mo_420697

theorem eq_of_inner_ge {n : ℕ} {a w : E n} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (h : 1 ≤ ⟪a, w⟫_ℝ) : a = w := by
  have h2 : ‖a - w‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real a w
  rw [ha, hw] at h2
  have h3 : ‖a - w‖ ^ 2 ≤ 0 := by nlinarith
  have h4 : ‖a - w‖ = 0 := by nlinarith [norm_nonneg (a - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

theorem radial_apply {n : ℕ} (g : SphereDiffeomorph n) (x : E n) (hx : x ≠ 0) :
    radialExtension g x =
      (g ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩ : E n) := by
  rw [radialExtension, dif_neg hx]

theorem g_id {n : ℕ} (g : SphereDiffeomorph n) (hg : MonotoneRadialExtension g)
    (v : Sphere n) : g v = v := by
  have hv1 : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hv0 : (v : E n) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  set v0 := g.symm v with hv0def
  have hgv0 : g v0 = v := g.apply_symm_apply v
  have hn01 : ‖(v0 : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v0.2
  have hnz0 : (v0 : E n) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn01; exact zero_ne_one hn01
  have hgv1 : ‖((g v : Sphere n) : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp (g v).2
  by_cases hneg : (v0 : E n) = -(v : E n)
  · -- line through v in direction v, compare t = -2 and t = 0
    have hm := hg (v : E n) hv0 (v : E n) hv0
    have hA : (v : E n) + (-2 : ℝ) • (v : E n) ≠ 0 := by
      have : (v : E n) + (-2 : ℝ) • (v : E n) = -(v : E n) := by module
      rw [this]; exact neg_ne_zero.mpr hv0
    have hB : (v : E n) + (0 : ℝ) • (v : E n) ≠ 0 := by simpa using hv0
    have key := hm hA hB (by norm_num)
    simp only at key
    have e1 : (v : E n) + (-2 : ℝ) • (v : E n) = (v0 : E n) := by rw [hneg]; module
    have e2 : (v : E n) + (0 : ℝ) • (v : E n) = (v : E n) := by simp
    rw [e1, e2, radial_apply g _ hnz0, radial_apply g _ hv0] at key
    have s1 : (⟨normalize (v0 : E n), mem_sphere_zero_iff_norm.mpr (norm_normalize hnz0)⟩ :
        Sphere n) = v0 := Subtype.ext (normalize_eq_self_of_norm_eq_one hn01)
    have s2 : (⟨normalize (v : E n), mem_sphere_zero_iff_norm.mpr (norm_normalize hv0)⟩ :
        Sphere n) = v := Subtype.ext (normalize_eq_self_of_norm_eq_one hv1)
    rw [s1, s2, hgv0, real_inner_self_eq_norm_sq, hv1] at key
    exact Subtype.ext (eq_of_inner_ge hgv1 hv1 (by simpa using key))
  · have hsum : (v0 : E n) + (v : E n) ≠ 0 := by
      intro h; exact hneg (eq_neg_of_add_eq_zero_left h)
    have hm := hg (v0 : E n) hnz0 (v : E n) hv0
    have hA : (v0 : E n) + (0 : ℝ) • (v : E n) ≠ 0 := by simpa using hnz0
    have hB : (v0 : E n) + (1 : ℝ) • (v : E n) ≠ 0 := by simpa using hsum
    have key := hm hA hB (by norm_num)
    simp only at key
    have e1 : (v0 : E n) + (0 : ℝ) • (v : E n) = (v0 : E n) := by simp
    have e2 : (v0 : E n) + (1 : ℝ) • (v : E n) = (v0 : E n) + (v : E n) := by simp
    rw [e1, e2, radial_apply g _ hnz0, radial_apply g _ hsum] at key
    have s1 : (⟨normalize (v0 : E n), mem_sphere_zero_iff_norm.mpr (norm_normalize hnz0)⟩ :
        Sphere n) = v0 := Subtype.ext (normalize_eq_self_of_norm_eq_one hn01)
    rw [s1, hgv0, real_inner_self_eq_norm_sq, hv1] at key
    set u : Sphere n := ⟨normalize ((v0 : E n) + (v : E n)),
      mem_sphere_zero_iff_norm.mpr (norm_normalize hsum)⟩ with hu
    have hgu1 : ‖((g u : Sphere n) : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp (g u).2
    have hgu : g u = v := Subtype.ext (eq_of_inner_ge hgu1 hv1 (by simpa using key))
    have huv0 : u = v0 := g.injective (hgu.trans hgv0.symm)
    have hc : normalize ((v0 : E n) + (v : E n)) = (v0 : E n) := congrArg Subtype.val huv0
    -- v0 + v = c • v0 with c = ‖v0 + v‖ > 0
    set c := ‖(v0 : E n) + (v : E n)‖ with hcdef
    have hcpos : 0 < c := norm_pos_iff.mpr hsum
    have hsm : (v0 : E n) + (v : E n) = c • (v0 : E n) := by
      have := norm_smul_normalize ((v0 : E n) + (v : E n))
      rw [hc] at this; exact this.symm
    have hvv : (v : E n) = (c - 1) • (v0 : E n) := by
      rw [sub_smul, one_smul, ← hsm]; abel
    have hnorm : |c - 1| = 1 := by
      have := congrArg norm hvv
      rw [norm_smul, hn01, hv1, Real.norm_eq_abs, mul_one] at this
      exact this.symm
    have hc2 : c = 2 := by
      rcases abs_eq (zero_le_one) |>.mp hnorm with h | h
      · linarith
      · linarith
    have : (v : E n) = (v0 : E n) := by rw [hvv, hc2]; norm_num
    have hvv0 : v = v0 := Subtype.ext this
    rw [hvv0, hgv0, ← hvv0]

end OMA.P_mo_420697

open Metric NormedSpace Set in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  have hid := OMA.P_mo_420697.g_id g hg
  refine ⟨closedBall (0 : OMA.S_mo_420697.E n) 1, isCompact_closedBall _ _,
    convex_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos
  · intro v
    have hv1 : ‖(v : OMA.S_mo_420697.E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    refine ⟨(v : OMA.S_mo_420697.E n), ?_, ?_⟩
    · rw [frontier_closedBall _ one_ne_zero]
      ext p
      simp only [mem_inter_iff, mem_sphere_zero_iff_norm, OMA.S_mo_420697.positiveRay,
        mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hp, t, ht, rfl⟩
        rw [norm_smul, hv1, Real.norm_eq_abs, abs_of_pos ht, mul_one] at hp
        rw [hp, one_smul]
      · rintro rfl
        exact ⟨hv1, 1, one_pos, (one_smul _ _).symm⟩
    · rw [hid v]
      ext u
      simp only [mem_setOf_eq, mem_singleton_iff, mem_closedBall, dist_zero_right]
      have hu1 : ‖(u : OMA.S_mo_420697.E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      constructor
      · intro h
        have := h (u : OMA.S_mo_420697.E n) (le_of_eq hu1)
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu1] at this
        exact Subtype.ext (OMA.P_mo_420697.eq_of_inner_ge hu1 hv1 (by linarith))
      · rintro rfl z hz
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hv1]
        have := real_inner_le_norm (u : OMA.S_mo_420697.E n) z
        rw [hv1] at this
        nlinarith
