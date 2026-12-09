import OMAStatements.S_mo_412745
import Mathlib

namespace OMA.P412745

open OMA.S_mo_412745

noncomputable def U (r : ℝ) : ℝ := Real.sqrt 5 / (1 + r ^ 2)

noncomputable def G (r : ℝ) : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹

noncomputable def F (r : ℝ) : ℝ := -3 / (1 + r ^ 2) ^ 2

noncomputable def U1 (r : ℝ) : ℝ := -2 * Real.sqrt 5 * r / (1 + r ^ 2) ^ 2

noncomputable def U2 (r : ℝ) : ℝ :=
  -2 * Real.sqrt 5 / (1 + r ^ 2) ^ 2 + 8 * Real.sqrt 5 * r ^ 2 / (1 + r ^ 2) ^ 3

theorem s3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  rw [pow_succ, Real.sq_sqrt (by norm_num)]

theorem wpos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

theorem hw (r : ℝ) : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r :=
  ((hasDerivAt_pow 2 r).const_add 1).congr_deriv (by norm_num)

theorem hU1 (r : ℝ) : HasDerivAt U (U1 r) r := by
  have h := (hasDerivAt_const r (Real.sqrt 5)).div (hw r) (wpos r).ne'
  refine h.congr_deriv ?_
  have := wpos r
  unfold U1
  field_simp
  ring

theorem hU2 (r : ℝ) : HasDerivAt U1 (U2 r) r := by
  have h1 : HasDerivAt (fun r : ℝ => -2 * Real.sqrt 5 * r) (-2 * Real.sqrt 5) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * Real.sqrt 5)
  have h := h1.div ((hw r).pow 2) (pow_ne_zero 2 (wpos r).ne')
  refine h.congr_deriv ?_
  have := wpos r
  simp only [Pi.pow_apply]
  unfold U2
  field_simp
  ring

theorem hG1 (r : ℝ) : HasDerivAt G (-r * G r ^ 3) r := by
  have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (wpos r)
  have h := ((hw r).sqrt (wpos r).ne').inv hs.ne'
  refine h.congr_deriv ?_
  unfold G
  field_simp

theorem hG2 (r : ℝ) : HasDerivAt (fun r => -r * G r ^ 3) (-G r ^ 3 + 3 * r ^ 2 * G r ^ 5) r := by
  have h := (hasDerivAt_id r).neg.mul ((hG1 r).pow 3)
  refine h.congr_deriv ?_
  norm_num <;> ring

theorem dU : deriv U = U1 := funext fun r => (hU1 r).deriv

theorem ddU : deriv (deriv U) = U2 := by
  rw [dU]; exact funext fun r => (hU2 r).deriv

theorem dG : deriv G = fun r => -r * G r ^ 3 := funext fun r => (hG1 r).deriv

theorem ddG : deriv (deriv G) = fun r => -G r ^ 3 + 3 * r ^ 2 * G r ^ 5 := by
  rw [dG]; exact funext fun r => (hG2 r).deriv

theorem Gsq (r : ℝ) : G r ^ 2 * (1 + r ^ 2) = 1 := by
  unfold G
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem FG (r : ℝ) : F r = -3 * G r ^ 4 := by
  have : G r ^ 4 = (G r ^ 2) ^ 2 := by ring
  rw [this]
  unfold G F
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem radU : RadialSolution F U := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by positivity)
  · intro r; simp [U]
  · intro r; unfold U; positivity
  · intro r hr
    rw [ddU, dU]
    unfold U U1 U2 F
    rw [div_pow, s3]
    have := wpos r
    field_simp
    ring
  · rw [ddU]
    unfold U U2 F
    rw [div_pow, s3]
    norm_num
    ring

theorem radG : RadialSolution F G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by positivity)).inv
      (fun x => by positivity)
  · intro r; simp [G]
  · intro r; unfold G; positivity
  · intro r hr
    rw [ddG, dG, FG]
    have hy := Gsq r
    have e : 3 / r * (-r * G r ^ 3) = -3 * G r ^ 3 := by
      field_simp
    simp only
    rw [e]
    linear_combination (-3 * G r ^ 3) * hy
  · rw [ddG, FG]
    simp [G]
    norm_num

theorem solution_main :
    ∃ f u g : ℝ → ℝ,
      ContDiff ℝ 2 f ∧ Function.Even f ∧ RadialSolution f u ∧ RadialSolution f g ∧
        ¬ ∃ a b t : ℝ, ∀ r : ℝ, u r = a * g (b * r + t) := by
  refine ⟨F, U, G, ?_, ?_, radU, radG, ?_⟩
  · exact contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
      (fun x => by positivity)
  · intro r; simp [F]
  · rintro ⟨a, b, t, h⟩
    have key : ∀ r : ℝ, 5 * (1 + (b * r + t) ^ 2) = a ^ 2 * (1 + r ^ 2) ^ 2 := by
      intro r
      have h1 := congrArg (fun x => x ^ 2) (h r)
      have h2 := Gsq (b * r + t)
      have hw1 := wpos r
      have hw2 := wpos (b * r + t)
      unfold U at h1
      rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow] at h1
      have h3 : G (b * r + t) ^ 2 = 1 / (1 + (b * r + t) ^ 2) := by
        field_simp; linarith
      rw [h3] at h1
      field_simp at h1
      linarith
    have k0 := key 0
    have k1 := key 1
    have km1 := key (-1)
    have k2 := key 2
    have km2 := key (-2)
    nlinarith [sq_nonneg t, sq_nonneg b]

end OMA.P412745

theorem OMA.solution : type_of% @OMA.S_mo_412745.main := OMA.P412745.solution_main
