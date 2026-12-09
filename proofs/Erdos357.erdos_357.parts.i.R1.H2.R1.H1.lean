import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1
import Mathlib

/-!
# Erdos357.erdos_357.parts.i.R1.H2.R1.H1

Given `ε > 0` take a natural `m > 1 / ε`; then `m * N ≤ c` gives `N ≤ c / m ≤ ε c`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have hmε : 1 < (m : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hm
  obtain ⟨C, hC⟩ := h j hj m hm1
  refine ⟨C, fun c hc k a ha hd => ?_⟩
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (hC c hc k a ha hd)
  push_cast at h1
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hN0 : (0 : ℝ) ≤ ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ) := Nat.cast_nonneg _
  generalize ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ) = N at h1 hN0 ⊢
  have hcm : (c : ℝ) ≤ (m : ℝ) * ε * c := by nlinarith
  by_contra hne
  push Not at hne
  nlinarith
