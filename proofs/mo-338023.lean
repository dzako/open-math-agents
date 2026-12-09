import OMAStatements.S_mo_338023
import Mathlib

namespace OMA.S_mo_338023

noncomputable def sig (a : Bool) : ℂ →L[ℝ] ℂ :=
  if a then (Complex.conjCLE : ℂ →L[ℝ] ℂ) else ContinuousLinearMap.id ℝ ℂ

noncomputable def mm (a b : Bool) (x y : ℂ) : ℂ := x + sig a y

noncomputable def ii (a : Bool) (x : ℂ) : ℂ := -(sig a x)

lemma sig_sig (a : Bool) (y : ℂ) : sig a (sig a y) = y := by
  cases a <;> simp [sig]

lemma sig_xor (a b : Bool) (z : ℂ) : sig (a ^^ b) z = sig a (sig b z) := by
  cases a <;> cases b <;> simp [sig]

lemma fd1 (a b : Bool) (x y : ℂ) : fderiv ℝ (mm a b x) y = sig a := by
  have : mm a b x = fun y => x + sig a y := rfl
  rw [this, fderiv_const_add]
  exact (sig a).fderiv

lemma fd2 (a b : Bool) (x y : ℂ) : fderiv ℝ (fun t => mm a b t y) x = ContinuousLinearMap.id ℝ ℂ := by
  have : (fun t => mm a b t y) = fun t => t + sig a y := rfl
  rw [this, fderiv_add_const, fderiv_id']

lemma field_eq (v : ℂ) : field mm v = fun _ => v := by
  funext x
  simp only [field, fd1, sig]
  simp

end OMA.S_mo_338023

open OMA.S_mo_338023 in
theorem OMA.solution : type_of% @OMA.S_mo_338023.main := by
  refine ⟨mm, ii, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    simp only [mm, map_add, sig_xor]
    ring
  · intro a x
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [mm, sig]
    · simp [mm]
    · simp [mm, ii]
    · simp [mm, ii, sig_sig]
  · intro a b
    exact contDiff_fst.add ((sig a).contDiff.comp contDiff_snd)
  · intro a
    exact (sig a).contDiff.neg
  · intro v w
    simp [bracket, field_eq, VectorField.lieBracket_eq]
  · rintro ⟨J, h1, h2, h3, h4⟩
    have e4' : J true 0 1 = Complex.I := by
      have := h4 false true 0 0 1
      rw [fd2] at this
      simp only [ContinuousLinearMap.id_apply] at this
      have hm : mm false true 0 0 = 0 := by simp [mm]
      rw [hm, Bool.false_xor, h1] at this
      simpa using this.symm
    have e3 := h3 true true 0 0 1
    rw [fd1] at e3
    have hm2 : mm true true 0 0 = 0 := by simp [mm]
    rw [hm2, e4', Bool.xor_self, h1] at e3
    simp [sig] at e3
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -e3
    simp at this
