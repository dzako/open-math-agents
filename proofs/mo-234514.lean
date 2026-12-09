import OMAStatements.S_mo_234514
import Mathlib

namespace OMA.P234514
open OMA.S_mo_234514

theorem coreA (xi xj xk yi yj yk ui uj uk a t : ℝ)
    (hD : ui*yj*yk + uj*yi*yk + uk*yi*yj = 0)
    (hc : a*ui*xj*xk + (1-a+a*xi)*(uj*xk + uk*xj) = 0)
    (ha0 : (1-t)*yi + t*(1-a+a*xi) = 0) :
    ui*yj*xj*yk*xk*((1-t)*yi + t*(1-a+a*xi)) + uj*yi*xi*yk*xk*((1-t)*yj + t*(a*xj))
      + uk*yi*xi*yj*xj*((1-t)*yk + t*(a*xk)) = 0 := by
  linear_combination (yj*yk*(ui*xj*xk + uj*xi*xk + uk*xi*xj)) * ha0 - (t*yj*yk*xi) * hc
    + (t*a*xi*xj*xk) * hD

theorem coreS (xi xj xk yi yj yk ui uj uk a l d e : ℝ)
    (hD : ui*yj*yk + uj*yi*yk + uk*yi*yj = 0)
    (hc : a*ui*xj*xk + (1-a+a*xi)*(uj*xk + uk*xj) = 0)
    (hpa : (1-a+a*xi) + l*(xi-1) = 0) (hda : yi + d*(xi-1) = 0) (hr : d*(1-a) = e*l)
    (hl : l ≠ 0) (hx : xi - 1 ≠ 0) :
    ui*yj*xj*yk*xk*(yi + e*(xi-1)) + uj*yi*xi*yk*xk*(yj + e*xj)
      + uk*yi*xi*yj*xj*(yk + e*xk) = 0 := by
  have hG : l*(xi-1)*(yi*(ui*xj*xk + uj*xi*xk + uk*xi*xj) - e*ui*xj*xk) = 0 := by
    linear_combination yi*(ui*xj*xk + uj*xi*xk + uk*xi*xj)*hpa + ui*xj*xk*(xi-1)*hr
      - (1-a)*ui*xj*xk*hda - yi*xi*hc
  have h2 : yi*(ui*xj*xk + uj*xi*xk + uk*xi*xj) - e*ui*xj*xk = 0 := by
    rcases mul_eq_zero.mp hG with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hl
      · exact absurd h hx
    · exact h
  linear_combination yj*yk*h2 + e*xi*xj*xk*hD

theorem hc_of (xi xj xk ui uj uk a : ℝ) (ha : a ≠ 0)
    (hA : ui*(a*xj)*(a*xk) + uj*(1-a+a*xi)*(a*xk) + uk*(1-a+a*xi)*(a*xj) = 0) :
    a*ui*xj*xk + (1-a+a*xi)*(uj*xk + uk*xj) = 0 := by
  have h : a * (a*ui*xj*xk + (1-a+a*xi)*(uj*xk + uk*xj)) = 0 := by linear_combination hA
  exact (mul_eq_zero.mp h).resolve_left ha

theorem f01 : ((0 : Fin 3) = 1) = False := eq_false (by decide)
theorem f02 : ((0 : Fin 3) = 2) = False := eq_false (by decide)
theorem f10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
theorem f12 : ((1 : Fin 3) = 2) = False := eq_false (by decide)
theorem f20 : ((2 : Fin 3) = 0) = False := eq_false (by decide)
theorem f21 : ((2 : Fin 3) = 1) = False := eq_false (by decide)

def linF (u v w : ℝ) (P D X : Point) : ℝ :=
  u*D 1*P 1*D 2*P 2*X 0 + v*D 0*P 0*D 2*P 2*X 1 + w*D 0*P 0*D 1*P 1*X 2

theorem side0 (P D : Point) (u v w : ℝ) (hD : quad 0 1 2 u v w D = 0)
    (W : SideConstruction P D 0) (hA : quad 0 1 2 u v w (second P 0 W.a) = 0) :
    linF u v w P D (sideIntersection D (second P 0 W.a) W.t) = 0 ∧ linF u v w P D W.shifted = 0 := by
  have hA' := hA
  have ha0 := W.a0
  have hpa := W.pa
  simp only [quad, second, vertex, sideIntersection, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false] at hD hA' ha0 hpa
  norm_num at hA' ha0 hpa
  have hD2 : u*D 1*D 2 + v*D 0*D 2 + w*D 0*D 1 = 0 := by linear_combination hD
  have hA2 : u*(W.a*P 1)*(W.a*P 2) + v*(1-W.a+W.a*P 0)*(W.a*P 2)
      + w*(1-W.a+W.a*P 0)*(W.a*P 1) = 0 := by linear_combination hA'
  have hc := hc_of (P 0) (P 1) (P 2) u v w W.a W.a_ne hA2
  have ha02 : (1-W.t)*D 0 + W.t*(1-W.a+W.a*P 0) = 0 := by linear_combination ha0
  have hpa2 : (1-W.a+W.a*P 0) + W.l*(P 0-1) = 0 := by linear_combination hpa
  constructor
  · have := coreA (P 0) (P 1) (P 2) (D 0) (D 1) (D 2) u v w W.a W.t hD2 hc ha02
    simp only [linF, sideIntersection, second, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this
  · have := coreS (P 0) (P 1) (P 2) (D 0) (D 1) (D 2) u v w W.a W.l W.d W.e hD2 hc
      hpa2 W.da W.ratio W.l_ne W.slope_ne
    simp only [linF, SideConstruction.shifted, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this

theorem side1 (P D : Point) (u v w : ℝ) (hD : quad 0 1 2 u v w D = 0)
    (W : SideConstruction P D 1) (hA : quad 0 1 2 u v w (second P 1 W.a) = 0) :
    linF u v w P D (sideIntersection D (second P 1 W.a) W.t) = 0 ∧ linF u v w P D W.shifted = 0 := by
  have hA' := hA
  have ha0 := W.a0
  have hpa := W.pa
  simp only [quad, second, vertex, sideIntersection, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false] at hD hA' ha0 hpa
  norm_num at hA' ha0 hpa
  have hD2 : v*D 0*D 2 + u*D 1*D 2 + w*D 1*D 0 = 0 := by linear_combination hD
  have hA2 : v*(W.a*P 0)*(W.a*P 2) + u*(1-W.a+W.a*P 1)*(W.a*P 2)
      + w*(1-W.a+W.a*P 1)*(W.a*P 0) = 0 := by linear_combination hA'
  have hc := hc_of (P 1) (P 0) (P 2) v u w W.a W.a_ne hA2
  have ha02 : (1-W.t)*D 1 + W.t*(1-W.a+W.a*P 1) = 0 := by linear_combination ha0
  have hpa2 : (1-W.a+W.a*P 1) + W.l*(P 1-1) = 0 := by linear_combination hpa
  constructor
  · have := coreA (P 1) (P 0) (P 2) (D 1) (D 0) (D 2) v u w W.a W.t hD2 hc ha02
    simp only [linF, sideIntersection, second, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this
  · have := coreS (P 1) (P 0) (P 2) (D 1) (D 0) (D 2) v u w W.a W.l W.d W.e hD2 hc
      hpa2 W.da W.ratio W.l_ne W.slope_ne
    simp only [linF, SideConstruction.shifted, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this

theorem side2 (P D : Point) (u v w : ℝ) (hD : quad 0 1 2 u v w D = 0)
    (W : SideConstruction P D 2) (hA : quad 0 1 2 u v w (second P 2 W.a) = 0) :
    linF u v w P D (sideIntersection D (second P 2 W.a) W.t) = 0 ∧ linF u v w P D W.shifted = 0 := by
  have hA' := hA
  have ha0 := W.a0
  have hpa := W.pa
  simp only [quad, second, vertex, sideIntersection, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false] at hD hA' ha0 hpa
  norm_num at hA' ha0 hpa
  have hD2 : w*D 0*D 1 + u*D 2*D 1 + v*D 2*D 0 = 0 := by linear_combination hD
  have hA2 : w*(W.a*P 0)*(W.a*P 1) + u*(1-W.a+W.a*P 2)*(W.a*P 1)
      + v*(1-W.a+W.a*P 2)*(W.a*P 0) = 0 := by linear_combination hA'
  have hc := hc_of (P 2) (P 0) (P 1) w u v W.a W.a_ne hA2
  have ha02 : (1-W.t)*D 2 + W.t*(1-W.a+W.a*P 2) = 0 := by linear_combination ha0
  have hpa2 : (1-W.a+W.a*P 2) + W.l*(P 2-1) = 0 := by linear_combination hpa
  constructor
  · have := coreA (P 2) (P 0) (P 1) (D 2) (D 0) (D 1) w u v W.a W.t hD2 hc ha02
    simp only [linF, sideIntersection, second, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this
  · have := coreS (P 2) (P 0) (P 1) (D 2) (D 0) (D 1) w u v W.a W.l W.d W.e hD2 hc
      hpa2 W.da W.ratio W.l_ne W.slope_ne
    simp only [linF, SideConstruction.shifted, vertex, Fin.isValue, f01, f02, f10, f12, f20, f21, if_true, if_false]
    norm_num
    linear_combination this

theorem linP (P D : Point) (u v w : ℝ) (hD : quad 0 1 2 u v w D = 0) : linF u v w P D P = 0 := by
  simp only [quad] at hD
  simp only [linF]
  linear_combination P 0 * P 1 * P 2 * hD

theorem D_ne (P D : Point) (i : Fin 3) (W : SideConstruction P D i) : D i ≠ 0 := by
  intro h
  have hd : W.d ≠ 0 := by
    intro hd; have := W.ray; rw [hd, zero_mul] at this; exact lt_irrefl _ this
  have := W.da
  rw [h, zero_add] at this
  rcases mul_eq_zero.mp this with h' | h'
  · exact hd h'
  · exact W.slope_ne h'

end OMA.P234514

open OMA.P234514 OMA.S_mo_234514 in
theorem OMA.solution : type_of% @OMA.S_mo_234514.main := by
  intro P D u v w hPs hDs hu hv hw hD W hA
  intro constructed M N hM hN
  have key : ∀ X, constructed X → linF u v w P D X = 0 := by
    intro X hX
    rcases hX with h | ⟨i, h | h⟩ <;> rw [h]
    · exact linP P D u v w hD
    · fin_cases i
      · exact (side0 P D u v w hD (W 0) (hA 0)).1
      · exact (side1 P D u v w hD (W 1) (hA 1)).1
      · exact (side2 P D u v w hD (W 2) (hA 2)).1
    · fin_cases i
      · exact (side0 P D u v w hD (W 0) (hA 0)).2
      · exact (side1 P D u v w hD (W 1) (hA 1)).2
      · exact (side2 P D u v w hD (W 2) (hA 2)).2
  have hLP := linP P D u v w hD
  have hLM := key M hM
  have hLN := key N hN
  simp only [linF] at hLP hLM hLN
  have hD0 := D_ne P D 0 (W 0)
  have hD1 := D_ne P D 1 (W 1)
  have hD2 := D_ne P D 2 (W 2)
  by_contra hdet
  have e0 : det 0 1 2 P M N * (u*D 1*P 1*D 2*P 2) = 0 := by
    simp only [det]
    linear_combination (M 1 * N 2 - M 2 * N 1) * hLP + (N 1 * P 2 - N 2 * P 1) * hLM
      + (P 1 * M 2 - P 2 * M 1) * hLN
  have e1 : det 0 1 2 P M N * (v*D 0*P 0*D 2*P 2) = 0 := by
    simp only [det]
    linear_combination (M 2 * N 0 - M 0 * N 2) * hLP + (N 2 * P 0 - N 0 * P 2) * hLM
      + (P 2 * M 0 - P 0 * M 2) * hLN
  have e2 : det 0 1 2 P M N * (w*D 0*P 0*D 1*P 1) = 0 := by
    simp only [det]
    linear_combination (M 0 * N 1 - M 1 * N 0) * hLP + (N 0 * P 1 - N 1 * P 0) * hLM
      + (P 0 * M 1 - P 1 * M 0) * hLN
  have f0 := (mul_eq_zero.mp e0).resolve_left hdet
  have f1 := (mul_eq_zero.mp e1).resolve_left hdet
  have f2 := (mul_eq_zero.mp e2).resolve_left hdet
  have g0 : P 1 * P 2 = 0 := by
    have : (u * D 1 * D 2) * (P 1 * P 2) = 0 := by linear_combination f0
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hu hD1) hD2)
  have g1 : P 0 * P 2 = 0 := by
    have : (v * D 0 * D 2) * (P 0 * P 2) = 0 := by linear_combination f1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hv hD0) hD2)
  have g2 : P 0 * P 1 = 0 := by
    have : (w * D 0 * D 1) * (P 0 * P 1) = 0 := by linear_combination f2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hw hD0) hD1)
  rcases mul_eq_zero.mp g0 with h1 | h2
  · rcases mul_eq_zero.mp g1 with h0 | h2
    · exact (W 2).slope_ne (by linarith)
    · exact (W 0).slope_ne (by linarith)
  · rcases mul_eq_zero.mp g2 with h0 | h1
    · exact (W 1).slope_ne (by linarith)
    · exact (W 0).slope_ne (by linarith)
