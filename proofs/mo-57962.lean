import OMAStatements.S_mo_57962
import Mathlib

open OMA.S_mo_57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  set r : ℝ := Real.sqrt (b * c / (d * a))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  constructor
  · let u : ℝ := 1 / (2 * (1 + r))
    let v : ℝ := r / (2 * (1 + r))
    have hu_pos : 0 < u := by positivity
    have hv_pos : 0 < v := by positivity
    refine ⟨1, v * a / (u * c), u / a, v / b, by norm_num, by positivity, by positivity,
      by positivity, ?_⟩
    have huv : u + v = 1 / 2 := by
      dsimp only [u, v]
      have h1r : 1 + r ≠ 0 := by linarith
      field_simp [h1r]
    have h1 : 1 * (u / a) * a = u := by field_simp [ha.ne']
    have h2 : 1 * (v / b) * b = v := by field_simp [hb.ne']
    have h3 : (v * a / (u * c)) * (u / a) * c = v := by field_simp [ha.ne', hc.ne', hu_pos.ne']
    have h4 : (v * a / (u * c)) * (v / b) * d = u := by
      have hv_eq : v = r * u := by
        dsimp only [u, v]; ring
      rw [hv_eq]
      have hne : u ≠ 0 := hu_pos.ne'
      have : r * u * a / (u * c) * (r * u / b) * d = r ^ 2 * (d * a / (b * c)) * u := by
        field_simp [ha.ne', hb.ne', hc.ne', hd.ne', hne]
      rw [this, hr_sq]
      field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
    unfold OMA.S_mo_57962.Balanced
    rw [h1, h2, h3, h4]
    exact ⟨huv, by linarith, huv, by linarith⟩
  · intro l m α β hl hm hα hβ hbal
    rcases hbal with ⟨h1, h2, h3, h4⟩
    have hyz : l * β * b = m * α * c := by linarith
    have hxw : l * α * a = m * β * d := by linarith
    have hx_pos : 0 < l * α * a := by positivity
    have hy_pos : 0 < l * β * b := by positivity
    have hrat_sq : (l * β * b / (l * α * a)) ^ 2 = b * c / (d * a) := by
      have hprod : (l * β * b) ^ 2 = (l * β * b) * (m * α * c) := by rw [← hyz]; ring
      have hprod2 : (l * α * a) ^ 2 = (l * α * a) * (m * β * d) := by rw [← hxw]; ring
      rw [div_pow, hprod, hprod2]
      field_simp [ha.ne', hb.ne', hc.ne', hd.ne', hl.ne', hm.ne', hα.ne', hβ.ne']
    have hrat : l * β * b / (l * α * a) = r := by
      have hnonneg : 0 ≤ l * β * b / (l * α * a) := by positivity
      rw [← Real.sqrt_sq hnonneg, hrat_sq]
    have hy_eq : l * β * b = r * (l * α * a) := by
      rw [← hrat]
      field_simp [hx_pos.ne']
    have hx_eq : l * α * a = 1 / (2 * (1 + r)) := by
      have h1r : 1 + r ≠ 0 := by linarith
      rw [hy_eq] at h1
      have : (l * α * a) * (2 * (1 + r)) = 1 := by linarith
      exact (eq_div_iff (by positivity : (2 : ℝ) * (1 + r) ≠ 0)).mpr this
    exact ⟨hx_eq, hyz, hxw⟩
