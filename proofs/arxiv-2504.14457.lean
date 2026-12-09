import OMAStatements.S_arxiv_2504_14457
import Mathlib

open MeasureTheory

namespace OMA.Aux250414457

lemma inner_right (e s t : ℝ) (he : -1 < e) :
    ∫ r in s..t, (r - s) ^ e = (t - s) ^ (e + 1) / (e + 1) := by
  have h : ∫ r in s..t, (r - s) ^ e = ∫ x in (s - s)..(t - s), x ^ e :=
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ e) s
  rw [h, sub_self, integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith : (0 : ℝ) < e + 1).ne', sub_zero]

lemma inner_left (e s : ℝ) (he : -1 < e) :
    ∫ r in (0 : ℝ)..s, (s - r) ^ e = s ^ (e + 1) / (e + 1) := by
  have h : ∫ r in (0 : ℝ)..s, (s - r) ^ e = ∫ x in (s - s)..(s - 0), x ^ e :=
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ e) s
  rw [h, sub_self, sub_zero, integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith : (0 : ℝ) < e + 1).ne', sub_zero]

lemma inner_abs (e s t : ℝ) (he : -1 < e) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => |s - r| ^ e) volume 0 t ∧
    ∫ r in (0 : ℝ)..t, |s - r| ^ e = s ^ (e + 1) / (e + 1) + (t - s) ^ (e + 1) / (e + 1) := by
  have i1 : IntervalIntegrable (fun r : ℝ => (s - r) ^ e) volume 0 s := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0) he).comp_sub_left s
    rw [sub_self, sub_zero] at h
    exact h
  have i2 : IntervalIntegrable (fun r : ℝ => (r - s) ^ e) volume s t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s) he).comp_sub_right s
    rw [zero_add, sub_add_cancel] at h
    exact h
  have j1 : IntervalIntegrable (fun r : ℝ => |s - r| ^ e) volume 0 s := by
    refine i1.congr_uIoo ?_
    intro r hr
    rw [Set.uIoo_of_le hs0] at hr
    show (s - r) ^ e = |s - r| ^ e
    rw [abs_of_nonneg (by linarith [hr.2])]
  have j2 : IntervalIntegrable (fun r : ℝ => |s - r| ^ e) volume s t := by
    refine i2.congr_uIoo ?_
    intro r hr
    rw [Set.uIoo_of_le hst] at hr
    show (r - s) ^ e = |s - r| ^ e
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
  refine ⟨j1.trans j2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  congr 1
  · rw [← inner_left e s he]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs0] at hr
    show |s - r| ^ e = (s - r) ^ e
    rw [abs_of_nonneg (by linarith [hr.2])]
  · rw [← inner_right e s t he]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hst] at hr
    show |s - r| ^ e = (r - s) ^ e
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]

lemma int_pow (H t : ℝ) (hH : 0 < H) :
    ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) = t ^ (2 * H) / (2 * H) := by
  rw [integral_rpow (Or.inl (by linarith))]
  have e1 : 2 * H - 1 + 1 = 2 * H := by ring
  rw [e1, Real.zero_rpow (by linarith : (0 : ℝ) < 2 * H).ne', sub_zero]

lemma int_pow' (H t : ℝ) (hH : 0 < H) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (2 * H - 1) = t ^ (2 * H) / (2 * H) := by
  have h : ∫ s in (0 : ℝ)..t, (t - s) ^ (2 * H - 1) = ∫ x in (t - t)..(t - 0), x ^ (2 * H - 1) :=
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (2 * H - 1)) t
  rw [h, sub_self, sub_zero, int_pow H t hH]

end OMA.Aux250414457

open OMA.Aux250414457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  constructor
  · intro H t hH0 hH1 ht
    exact int_pow H t hH0
  · intro H t hH hH1 ht
    have he : -1 < 2 * H - 2 := by linarith
    have e1 : 2 * H - 2 + 1 = 2 * H - 1 := by ring
    have hH0 : H ≠ 0 := (by linarith : (0 : ℝ) < H).ne'
    have h21 : 2 * H - 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 * H - 1).ne'
    have hC : 2 * (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2))
        = t ^ (2 * H) / (H * (2 * H - 1)) := by
      have hin : ∀ s : ℝ, ∫ r in s..t, (r - s) ^ (2 * H - 2)
          = (t - s) ^ (2 * H - 1) / (2 * H - 1) := by
        intro s
        rw [inner_right _ s t he, e1]
      simp only [hin]
      rw [intervalIntegral.integral_div, int_pow' H t (by linarith)]
      first | (field_simp; ring) | field_simp
    have hB : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2))
        = t ^ (2 * H) / (H * (2 * H - 1)) := by
      have hin : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2)
          = ∫ s in (0 : ℝ)..t,
            (s ^ (2 * H - 1) / (2 * H - 1) + (t - s) ^ (2 * H - 1) / (2 * H - 1)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        show ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2) = _
        rw [(inner_abs _ s t he hs.1 hs.2).2, e1]
      rw [hin, intervalIntegral.integral_add, intervalIntegral.integral_div,
        intervalIntegral.integral_div, int_pow H t (by linarith), int_pow' H t (by linarith)]
      · first | (field_simp; ring) | field_simp
      · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const _
      · have h := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0)
          (r := 2 * H - 1) (by linarith)).comp_sub_left t
        rw [sub_self, sub_zero] at h
        exact h.div_const _
    refine ⟨fun s hs => (inner_abs _ s t he hs.1 hs.2).1, ?_, hC⟩
    rw [hB, hC]
