import OMAStatements.S_mo_461904
import Mathlib

namespace OMA.Aux461904

noncomputable def pp (x : ℚ) : ℚ := max x 0
noncomputable def nn (x : ℚ) : ℚ := min x 0
noncomputable def rho (x : ℚ) : ℚ := x * (2 : ℚ) ^ padicValRat 3 x
noncomputable def mm (x y : ℚ) : ℚ := pp x * pp y + (nn x * rho (pp y) + rho (pp x) * nn y)

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma rho_zero : rho 0 = 0 := by simp [rho]

lemma rho_mul (x y : ℚ) : rho (x * y) = rho x * rho y := by
  by_cases hx : x = 0
  · simp [rho, hx]
  by_cases hy : y = 0
  · simp [rho, hy]
  unfold rho
  rw [padicValRat.mul hx hy, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

lemma rho_pos {x : ℚ} (hx : 0 < x) : 0 < rho x := mul_pos hx (zpow_pos (by norm_num) _)

lemma rho_one : rho 1 = 1 := by simp [rho]

lemma rho_nat (n : ℕ) : rho (n : ℚ) = (n : ℚ) * (2 : ℚ) ^ (padicValNat 3 n) := by
  unfold rho
  rw [padicValRat.of_nat, zpow_natCast]

lemma rho_two : rho 2 = 2 := by
  have h := rho_nat 2
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [h2] at h
  simpa using h

lemma rho_three : rho 3 = 6 := by
  have h := rho_nat 3
  have h2 : padicValNat 3 3 = 1 := padicValNat_self
  rw [h2] at h
  norm_num at h
  exact h

lemma pp_of_nonpos {x : ℚ} (h : x ≤ 0) : pp x = 0 := max_eq_right h
lemma nn_of_nonpos {x : ℚ} (h : x ≤ 0) : nn x = x := min_eq_left h
lemma pp_of_nonneg {x : ℚ} (h : 0 ≤ x) : pp x = x := max_eq_left h
lemma nn_of_nonneg {x : ℚ} (h : 0 ≤ x) : nn x = 0 := min_eq_right h
lemma pp_add_nn (x : ℚ) : pp x + nn x = x := by
  have := max_add_min x 0
  simpa [pp, nn] using this

lemma key (x y : ℚ) :
    pp (mm x y) = pp x * pp y ∧ nn (mm x y) = nn x * rho (pp y) + rho (pp x) * nn y := by
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
  · have h : mm x y = 0 := by
      simp [mm, pp_of_nonpos hx, pp_of_nonpos hy, rho_zero]
    rw [h, pp_of_nonpos hx, pp_of_nonpos hy, rho_zero, pp_of_nonpos le_rfl, nn_of_nonpos le_rfl]
    simp
  · have h : mm x y = x * rho y := by
      simp [mm, pp_of_nonpos hx, pp_of_nonneg hy.le, nn_of_nonneg hy.le, nn_of_nonpos hx, rho_zero]
    have h2 : x * rho y ≤ 0 := by
      have := mul_nonneg (neg_nonneg.mpr hx) (rho_pos hy).le
      linarith
    rw [h, pp_of_nonpos h2, nn_of_nonpos h2, pp_of_nonpos hx, pp_of_nonneg hy.le,
      nn_of_nonneg hy.le, nn_of_nonpos hx, rho_zero]
    simp
  · have h : mm x y = rho x * y := by
      simp [mm, pp_of_nonpos hy, pp_of_nonneg hx.le, nn_of_nonneg hx.le, nn_of_nonpos hy, rho_zero]
    have h2 : rho x * y ≤ 0 := by
      have := mul_nonneg (rho_pos hx).le (neg_nonneg.mpr hy)
      linarith
    rw [h, pp_of_nonpos h2, nn_of_nonpos h2, pp_of_nonpos hy, pp_of_nonneg hx.le,
      nn_of_nonneg hx.le, nn_of_nonpos hy, rho_zero]
    simp
  · have h : mm x y = x * y := by
      simp [mm, pp_of_nonneg hx.le, pp_of_nonneg hy.le, nn_of_nonneg hx.le, nn_of_nonneg hy.le]
    have h2 : 0 ≤ x * y := (mul_pos hx hy).le
    rw [h, pp_of_nonneg h2, nn_of_nonneg h2, pp_of_nonneg hx.le, pp_of_nonneg hy.le,
      nn_of_nonneg hx.le, nn_of_nonneg hy.le]
    simp

lemma mm_assoc (x y z : ℚ) : mm (mm x y) z = mm x (mm y z) := by
  have h1 := key x y
  have h2 := key y z
  show pp (mm x y) * pp z + (nn (mm x y) * rho (pp z) + rho (pp (mm x y)) * nn z) =
    pp x * pp (mm y z) + (nn x * rho (pp (mm y z)) + rho (pp x) * nn (mm y z))
  rw [h1.1, h1.2, h2.1, h2.2, rho_mul, rho_mul]
  ring

lemma mm_comm (x y : ℚ) : mm x y = mm y x := by
  unfold mm
  ring

lemma mm_pos_right (x : ℚ) {z : ℚ} (hz : 0 < z) : mm x z = pp x * z + nn x * rho z := by
  simp [mm, pp_of_nonneg hz.le, nn_of_nonneg hz.le]

lemma mm_lt {x y z : ℚ} (hxy : x < y) (hz : 0 < z) : mm x z < mm y z := by
  rw [mm_pos_right x hz, mm_pos_right y hz]
  have hr := rho_pos hz
  rcases le_or_gt y 0 with hy | hy
  · have hx : x ≤ 0 := hxy.le.trans hy
    rw [pp_of_nonpos hx, pp_of_nonpos hy, nn_of_nonpos hx, nn_of_nonpos hy]
    have := mul_lt_mul_of_pos_right hxy hr
    linarith
  · rcases le_or_gt x 0 with hx | hx
    · rw [pp_of_nonpos hx, pp_of_nonneg hy.le, nn_of_nonpos hx, nn_of_nonneg hy.le]
      have h1 := mul_nonneg (neg_nonneg.mpr hx) hr.le
      have h2 := mul_pos hy hz
      linarith
    · rw [pp_of_nonneg hx.le, pp_of_nonneg hy.le, nn_of_nonneg hx.le, nn_of_nonneg hy.le]
      have := mul_lt_mul_of_pos_right hxy hz
      linarith

end OMA.Aux461904

open OMA.Aux461904 in
theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  refine ⟨mm, ?_, mm_comm, mm_assoc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [mm_pos_right x one_pos, rho_one]
    have := pp_add_nn x
    linarith
  · intro a b
    refine ⟨a * b, ?_⟩
    have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    simp [mm, pp_of_nonneg ha, pp_of_nonneg hb, nn_of_nonneg ha, nn_of_nonneg hb]
  · intro x
    rw [mm_pos_right x two_pos, rho_two]
    have := pp_add_nn x
    linarith
  · intro x
    exact ⟨x / 2, by ring⟩
  · intro x y z hxy hz
    exact mm_lt hxy hz
  · intro x
    have hd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
    have hxd : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    rcases le_or_gt 0 x with hx | hx
    · have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
      obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hnum
      refine ⟨x.den, c, x.den_pos, Or.inl ?_⟩
      rw [mm_pos_right x hd, pp_of_nonneg hx, nn_of_nonneg hx, hxd, hc]
      simp
    · have hnum : x.num ≤ 0 := (Rat.num_neg.mpr hx).le
      obtain ⟨c, hc⟩ := Int.exists_eq_neg_ofNat hnum
      refine ⟨x.den, c * 2 ^ padicValNat 3 x.den, x.den_pos, Or.inr ?_⟩
      rw [mm_pos_right x hd, pp_of_nonpos hx.le, nn_of_nonpos hx.le, rho_nat]
      have h3 : x * ((x.den : ℚ) * (2 : ℚ) ^ padicValNat 3 x.den) =
          (x.num : ℚ) * (2 : ℚ) ^ padicValNat 3 x.den := by
        rw [← mul_assoc, hxd]
      rw [h3, hc]
      push_cast
      ring
  · refine ⟨-1, ?_⟩
    rw [mm_pos_right (-1) three_pos, rho_three, pp_of_nonpos (by norm_num), nn_of_nonpos (by norm_num)]
    norm_num
