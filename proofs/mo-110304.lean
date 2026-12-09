import OMAStatements.S_mo_110304
import Mathlib

open OMA.S_mo_110304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro hmain
  let L : ℝ := 1 / 2
  let θ : ℝ → ℝ := fun s => s + s ^ 2 / 2
  let T : ℝ → V := fun s => ![Real.cos (θ s), Real.sin (θ s), 0]
  let N : ℝ → V := fun s => ![-Real.sin (θ s), Real.cos (θ s), 0]
  let B : ℝ → V := fun _ => ![0, 0, 1]
  let κ : ℝ → ℝ := fun s => 1 + s
  let τ : ℝ → ℝ := fun _ => 0
  have hθ : ∀ s, HasDerivAt θ (κ s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
      have hp := (hasDerivAt_pow 2 s).div_const 2
      simpa using hp
    exact h1.add h2
  have hcos : ∀ s, HasDerivAt (fun t => Real.cos (θ t)) (κ s * -Real.sin (θ s)) s :=
    fun s => ((Real.hasDerivAt_cos (θ s)).comp s (hθ s)).congr_deriv (by ring)
  have hsin : ∀ s, HasDerivAt (fun t => Real.sin (θ t)) (κ s * Real.cos (θ s)) s :=
    fun s => ((Real.hasDerivAt_sin (θ s)).comp s (hθ s)).congr_deriv (by ring)
  have hL : 0 < L := by norm_num [L]
  have hF : Frenet L T N B κ τ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dot, Fin.sum_univ_three, T]
      linarith [Real.cos_sq_add_sin_sq (θ s)]
    · simp [dot, Fin.sum_univ_three, N]
      linarith [Real.sin_sq_add_cos_sq (θ s)]
    · simp [dot, Fin.sum_univ_three, T, N]
      ring
    · ext i
      fin_cases i
      · simp [cross, B, T, N]
      · simp [cross, B, T, N]
      · simp [cross, B, T, N]
        linarith [Real.cos_sq_add_sin_sq (θ s)]
    · intro i
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · exact hcos s
        · exact ((hsin s).neg).congr_deriv (by simp [T, B, τ])
        · simpa [B, τ] using hasDerivAt_const s (0 : ℝ)
      · refine ⟨?_, ?_, ?_⟩
        · exact hsin s
        · exact (hcos s).congr_deriv (by simp [T, B, τ])
        · simpa [B, τ] using hasDerivAt_const s (0 : ℝ)
      · refine ⟨?_, ?_, ?_⟩
        · simpa [T, N] using hasDerivAt_const s (0 : ℝ)
        · simpa [T, N, B, τ] using hasDerivAt_const s (0 : ℝ)
        · simpa [B, τ] using hasDerivAt_const s (1 : ℝ)
  have hκ : MonotoneOn κ (Set.Icc 0 L) := by
    intro x _ y _ hxy
    dsimp [κ]
    linarith
  have hτ : MonotoneOn τ (Set.Icc 0 L) := by
    intro x _ y _ _
    simp [τ]
  have hchord : chord L T ≠ 0 := by
    intro h0
    have h00 : chord L T 0 = 0 := congrFun h0 0
    have hpos : 0 < chord L T 0 := by
      dsimp [chord, T]
      apply intervalIntegral.integral_pos
      · exact hL
      · exact (Real.continuous_cos.comp (continuous_id.add ((continuous_pow 2).div_const 2))).continuousOn
      · intro s hs
        have hs0 : 0 ≤ s := hs.1.le
        have hsL : s ≤ 1 / 2 := hs.2
        have hθ_nonneg : 0 ≤ θ s := by
          dsimp [θ]
          positivity
        have hθ_lt : θ s < Real.pi / 2 := by
          have h1 : θ s ≤ 5 / 8 := by
            dsimp [θ]
            nlinarith
          linarith [Real.pi_gt_three]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
      · exact ⟨0, ⟨le_rfl, hL.le⟩, by simp [θ]⟩
    linarith
  have hres := hmain L T N B κ τ hL hF hκ hτ hchord
  have hB0 : dot (B 0) (chord L T) = 0 := by
    simp [dot, Fin.sum_univ_three, B, chord, T]
  have hBL : dot (B L) (chord L T) = 0 := by
    simp [dot, Fin.sum_univ_three, B, chord, T]
  have heq : |dot (B 0) (chord L T)| = |dot (B L) (chord L T)| := by
    rw [hB0]
  have hconst := hres.2 heq L ⟨hL.le, le_rfl⟩
  dsimp [κ, L] at hconst
  linarith
