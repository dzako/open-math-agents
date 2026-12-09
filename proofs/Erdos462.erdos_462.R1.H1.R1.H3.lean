import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1
import Mathlib

/-! Reflection of nontrivial zeros. For `re z < 1/2`, `z` is not `0` (since
`ζ 0 = -1/2`), not a negative odd integer (the functional equation at
`s = 2k + 2` shows `ζ (-(2k+1)) ≠ 0`), and not a trivial zero by hypothesis,
so the functional equation `ζ (1 - z) = … * ζ z` applies at `s = z`. -/

open Complex Real

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R1.H3 := by
  intro z hre htriv hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  refine ⟨fun h => hz0 (by linear_combination -h), ?_⟩
  by_cases hn : ∀ n : ℕ, z ≠ -n
  · have hz1 : z ≠ 1 := by
      rintro rfl
      norm_num at hre
    rw [riemannZeta_one_sub hn hz1, hz, mul_zero]
  · exfalso
    simp only [not_forall, not_not] at hn
    obtain ⟨n, rfl⟩ := hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · exact hz0 (by simp)
      · exact htriv k (by push_cast; ring)
    · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hsre : ((2 * k + 2 : ℕ) : ℂ).re = 2 * k + 2 := by simp
      have hsn : ∀ m : ℕ, ((2 * k + 2 : ℕ) : ℂ) ≠ -m := by
        intro m h
        have h' := congrArg Complex.re h
        rw [hsre] at h'
        simp at h'
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith
      have hs1 : ((2 * k + 2 : ℕ) : ℂ) ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        rw [hsre] at h'
        simp at h'
        linarith
      have hfe := riemannZeta_one_sub hsn hs1
      have h1s : 1 - ((2 * k + 2 : ℕ) : ℂ) = -((2 * k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [h1s, hz] at hfe
      have hcos : Complex.cos (↑π * ((2 * k + 2 : ℕ) : ℂ) / 2) ≠ 0 := by
        have e : ↑π * ((2 * k + 2 : ℕ) : ℂ) / 2 = ((((k + 1 : ℕ) : ℝ) * π : ℝ) : ℂ) := by
          push_cast; ring
        rw [e, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
        exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
      have hζ : riemannZeta ((2 * k + 2 : ℕ) : ℂ) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
      have hG : Complex.Gamma ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero hsn
      have h2pi : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hpow : (2 * (π : ℂ)) ^ (-((2 * k + 2 : ℕ) : ℂ)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => h2pi h.1
      refine (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hG) hcos) hζ)
        hfe.symm
