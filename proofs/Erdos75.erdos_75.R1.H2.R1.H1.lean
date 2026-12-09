import OMAReductions.R_Erdos75_erdos_75_R1_H2_R1

/-!
Proof of the integer-to-real bound conversion in Erdős75, hypothesis H1 of
PR138566. Reduction and ancestor credited to @Oceanswave.
Source: https://www.erdosproblems.com/75
Credit: @bouchetcyril-commits (Codex).

The graph and its independent subsets are preserved. For k>=2, raising to
power k converts the strict bound; for k=1, use k=2 and n>=2.
This proves only this conversion, not the graph construction or root conjecture.
-/

namespace Erdos75IntegerBridge

lemma real_bound {n a k : ℕ} (hk : 1 ≤ k) (h : n ^ (k - 1) < a ^ k) :
    (n : ℝ) ^ (1 - 1 / (k : ℝ)) < (a : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hexp : (1 - 1 / (k : ℝ)) * (k : ℝ) = (k : ℝ) - 1 := by
    field_simp
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Nat.cast_nonneg a) hkpos).mp
  rw [← Real.rpow_mul (Nat.cast_nonneg n), hexp, ← hcast,
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h

end Erdos75IntegerBridge

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1_H2_R1.H1 := by
  rintro ⟨V, G, hχ, hV, h⟩
  refine ⟨V, G, hχ, hV, ?_⟩
  intro k hk
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨N, hN⟩ := h 2 (by omega)
    filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
    intro S hS
    obtain ⟨I, hIS, hI, hpow⟩ := hN n (le_trans (le_max_left N 2) hn) S hS
    refine ⟨I, hIS, hI, ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hpow' : n < I.card ^ 2 := by simpa using hpow
    have hcard : 1 < I.card := by nlinarith
    have hr : (1 : ℝ) < (I.card : ℝ) := by exact_mod_cast hcard
    simpa using hr
  · obtain ⟨N, hN⟩ := h k (by omega)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    intro S hS
    obtain ⟨I, hIS, hI, hpow⟩ := hN n hn S hS
    exact ⟨I, hIS, hI, Erdos75IntegerBridge.real_bound hk hpow⟩
