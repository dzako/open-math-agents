import OMAStatements.S_mo_430311
import Mathlib

open OMA.S_mo_430311

theorem OMA.solution : type_of% @OMA.S_mo_430311.main := by
  refine ⟨?_, ?_⟩
  · intro f g hf hg K hK hKS h hc hd hnz ε hε T
    obtain ⟨T1, hT1⟩ := hg (ε / 2) (by linarith)
    obtain ⟨m, hm⟩ := (hK.image Complex.continuous_im).bddBelow
    obtain ⟨t, ht, hft⟩ := hf K hK hKS h hc hd hnz (ε / 2) (by linarith) (max T (T1 - m))
    refine ⟨t, le_trans (le_max_left _ _) ht, fun s hs => ?_⟩
    have hre : (s + t * Complex.I).re = s.re := by simp
    have him : (s + t * Complex.I).im = s.im + t := by simp
    have hms : m ≤ s.im := hm ⟨s, hs, rfl⟩
    have hgs : ‖g (s + t * Complex.I)‖ < ε / 2 := by
      apply hT1
      · rw [hre]; linarith [(hKS s hs).1]
      · rw [hre]; linarith [(hKS s hs).2]
      · rw [him]; linarith [le_max_right T (T1 - m)]
    have := hft s hs
    calc ‖(f + g) (s + t * Complex.I) - h s‖
        = ‖(f (s + t * Complex.I) - h s) + g (s + t * Complex.I)‖ := by
          congr 1; simp only [Pi.add_apply]; ring
      _ ≤ ‖f (s + t * Complex.I) - h s‖ + ‖g (s + t * Complex.I)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · intro ε hε
    refine ⟨max 2 (2 / ε), fun z _ _ hz => ?_⟩
    have hy2 : 2 ≤ z.im := le_trans (le_max_left _ _) hz
    have hyε : 2 / ε ≤ z.im := le_trans (le_max_right _ _) hz
    have hzn : z.im ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm z)
    have hlow : z.im ≤ ‖z ^ 2 + 1‖ := by
      have h1 : ‖z ^ 2‖ - ‖(1 : ℂ)‖ ≤ ‖z ^ 2 + 1‖ := by
        have := norm_sub_norm_le (z ^ 2 + 1) (1 : ℂ)
        have h2 : ‖z ^ 2‖ ≤ ‖z ^ 2 + 1‖ + ‖(1 : ℂ)‖ := by
          calc ‖z ^ 2‖ = ‖(z ^ 2 + 1) - 1‖ := by ring_nf
            _ ≤ ‖z ^ 2 + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        linarith
      rw [norm_pow, norm_one] at h1
      nlinarith
    have hpos : 0 < ‖z ^ 2 + 1‖ := by linarith
    rw [norm_div, norm_one]
    rw [div_lt_iff₀ hpos]
    have : 2 ≤ ε * z.im := by
      have := (div_le_iff₀ hε).mp hyε
      linarith
    nlinarith
