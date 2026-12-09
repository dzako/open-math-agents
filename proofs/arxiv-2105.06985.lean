import OMAStatements.S_arxiv_2105_06985
import Mathlib

namespace OMA.P_arxiv_2105_06985

open Set
open scoped NNReal

theorem gb_le (K δ T t : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (ht : 0 ≤ t) (htT : t ≤ T) :
    gronwallBound 0 K δ t ≤ δ * (T + 1) * Real.exp (K * T) := by
  have hE : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hK)
  have hE1 : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK ht)
  have hmain : δ * t * Real.exp (K * t) ≤ δ * (T + 1) * Real.exp (K * T) := by
    have h1 : δ * t ≤ δ * (T + 1) := by nlinarith
    calc δ * t * Real.exp (K * t) ≤ δ * (T + 1) * Real.exp (K * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ δ * (T + 1) * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_left hE (by nlinarith)
  rcases hK.eq_or_lt with h0 | hpos
  · subst h0
    rw [gronwallBound_K0]
    simp only [zero_add, zero_mul, Real.exp_zero, mul_one] at hmain ⊢
    simpa using hmain
  · rw [gronwallBound_of_K_ne_0 hpos.ne']
    simp only [zero_mul, zero_add]
    have hk : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by
      rw [← Real.exp_add]; simp
    have ha := Real.add_one_le_exp (-(K * t))
    have hkey : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
      nlinarith [Real.exp_pos (K * t)]
    have : δ / K * (Real.exp (K * t) - 1) ≤ δ * t * Real.exp (K * t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    linarith

theorem solution_main : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hL hδ hT hx0 hy0 hx hy
  set f : ℝ → ℝ := fun t => y t - x t with hf
  have hderiv : ∀ t ≥ 0, HasDerivWithinAt f
      (Real.sqrt (2 * r t (y t)) + δ - Real.sqrt (2 * r t (x t))) (Ici 0) t :=
    fun t ht => (hy t ht).sub (hx t ht)
  have hcont : ContinuousOn f (Icc 0 T) := by
    intro t ht
    exact ((hderiv t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hbound : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ gronwallBound 0 (L : ℝ) δ (t - 0) := by
    apply norm_le_gronwallBound_of_norm_deriv_right_le hcont
    · intro t ht
      exact (hderiv t ht.1).mono (Ici_subset_Ici.mpr ht.1)
    · simp [hf, hx0, hy0]
    · intro t ht
      have h := hL t ht.1 t ht.1 (y t) (x t)
      simp only [sub_self, abs_zero, zero_add] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have e : Real.sqrt (2 * r t (y t)) + δ - Real.sqrt (2 * r t (x t))
          = (Real.sqrt (2 * r t (y t)) - Real.sqrt (2 * r t (x t))) + δ := by ring
      rw [e]
      calc |(Real.sqrt (2 * r t (y t)) - Real.sqrt (2 * r t (x t))) + δ|
          ≤ |Real.sqrt (2 * r t (y t)) - Real.sqrt (2 * r t (x t))| + |δ| := abs_add_le _ _
        _ ≤ (L : ℝ) * |f t| + δ := by
          rw [abs_of_pos hδ]; simpa [hf] using add_le_add_right h δ
  apply csSup_le
  · exact ⟨_, 0, ⟨le_refl 0, hT.le⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := hbound t ht
    rw [sub_zero, Real.norm_eq_abs] at h1
    have h2 := gb_le (L : ℝ) δ T t L.2 hδ ht.1 ht.2
    simp only [hf] at h1
    show |x t - y t| ≤ _
    rw [abs_sub_comm]
    linarith

end OMA.P_arxiv_2105_06985

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main :=
  OMA.P_arxiv_2105_06985.solution_main
