import OMAStatements.S_mo_444617
import Mathlib

open Polynomial OMA.S_mo_444617

namespace T444617

lemma cf (n : ℕ) : ((X + X ^ 2 : ℂ[X])).coeff n = if n = 1 ∨ n = 2 then 1 else 0 := by
  simp only [coeff_add, coeff_X, coeff_X_pow]
  by_cases h1 : n = 1
  · subst h1; simp
  · by_cases h2 : n = 2
    · subst h2; simp
    · simp [h1, h2, Ne.symm h1]

lemma cc (n : ℕ) : (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n =
    if n = 1 ∨ n = 4 then 1 else if n = 2 ∨ n = 3 then 2 else 0 := by
  have : ((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2) =
      X + C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
    simp only [add_comp, X_comp, pow_comp]
    have h2 : (C (2:ℂ)) = (2 : ℂ[X]) := map_ofNat C 2
    rw [h2]; ring
  rw [this]
  simp only [coeff_add, coeff_X, coeff_C_mul, coeff_X_pow]
  by_cases h1 : n = 1
  · subst h1; simp
  by_cases h2 : n = 2
  · subst h2; simp
  by_cases h3 : n = 3
  · subst h3; simp
  by_cases h4 : n = 4
  · subst h4; simp
  simp [h1, h2, h3, h4, Ne.symm h1]

lemma hgt2 (w : ℂ → ℝ) (p : ℂ[X]) (x : ℝ) (n0 : ℕ) (h0 : p.coeff n0 ≠ 0)
    (hl : ∀ n, p.coeff n ≠ 0 → w (p.coeff n) + n * x ≤ w (p.coeff n0) + n0 * x) :
    Height w p x (w (p.coeff n0) + n0 * x) := by
  refine ⟨⟨n0, h0, rfl⟩, ?_⟩
  rintro a ⟨n, hn, rfl⟩
  exact hl n hn

end T444617

open T444617 in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  have c1 : (X + X ^ 2 : ℂ[X]).coeff 1 = 1 := by rw [cf]; simp
  have c2 : (X + X ^ 2 : ℂ[X]).coeff 2 = 1 := by rw [cf]; simp
  have d2 : (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff 2 = 2 := by rw [cc]; simp
  have bf : ∀ n, (X + X ^ 2 : ℂ[X]).coeff n ≠ 0 → n = 1 ∨ n = 2 := by
    intro n hn; rw [cf] at hn; by_contra h; exact hn (if_neg h)
  have bc : ∀ n, (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n ≠ 0 →
      (n = 1 ∨ n = 4) ∨ (n = 2 ∨ n = 3) := by
    intro n hn; rw [cc] at hn; by_contra h
    push Not at h
    rw [if_neg (by tauto), if_neg (by tauto)] at hn; exact hn rfl
  have vf : ∀ n, (X + X ^ 2 : ℂ[X]).coeff n ≠ 0 → (X + X ^ 2 : ℂ[X]).coeff n = 1 := by
    intro n hn; rw [cf] at hn ⊢; rw [if_pos (by by_contra h; exact hn (if_neg h))]
  have vc : ∀ n, (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n ≠ 0 →
      (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n = 1 ∨
      (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n = 2 := by
    intro n hn
    rcases bc n hn with h | h
    · left; rw [cc, if_pos h]
    · right; rw [cc, if_neg (by omega), if_pos h]
  refine ⟨X + X ^ 2, X + X ^ 2, by simp [cf], by simp [cf], ?_, ?_, ?_⟩
  · intro p hp n hn
    have : p = X + X ^ 2 := by simpa using hp
    subst this
    rw [vf n hn]; simp
  · refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · have := hgt2 Complex.re (X + X ^ 2) 0 1 (by rw [c1]; simp) (by
        intro n hn; rw [vf n hn, c1]; rcases bf n hn with rfl | rfl <;> simp)
      rw [c1] at this; simpa using this
    · have := hgt2 Complex.re (X + X ^ 2) 1 2 (by rw [c2]; simp) (by
        intro n hn; rw [vf n hn, c2]; rcases bf n hn with rfl | rfl <;> norm_num)
      rw [c2] at this; norm_num at this; exact this
    · have := hgt2 Complex.re (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)) 0 2 (by rw [d2]; simp) (by
        intro n hn; rw [d2]; rcases vc n hn with h | h <;> rw [h] <;> norm_num)
      rw [d2] at this; convert this using 1; norm_num
  · refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ?_⟩
    · have := hgt2 (fun c => Real.log ‖c‖) (X + X ^ 2) 0 1 (by rw [c1]; simp) (by
        intro n hn; rw [vf n hn, c1]; simp)
      rw [c1] at this; simpa using this
    · have := hgt2 (fun c => Real.log ‖c‖) (X + X ^ 2) 0 1 (by rw [c1]; simp) (by
        intro n hn; rw [vf n hn, c1]; simp)
      rw [c1] at this; simpa using this
    · have := hgt2 (fun c => Real.log ‖c‖) (((X + X ^ 2 : ℂ[X])).comp (X + X ^ 2)) 0 2
        (by rw [d2]; simp) (by
        intro n hn; rw [d2]; rcases vc n hn with h | h <;> rw [h]
        · simp; exact Real.log_nonneg (by norm_num)
        · simp)
      rw [d2] at this; convert this using 1; simp
    · have : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      exact this.ne
