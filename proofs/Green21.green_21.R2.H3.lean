import OMAReductions.R_Green21_green_21_R2
import Mathlib

/-!
Compactness transfer. The space of colourings `ℕ → Fin K` is compact (Tychonoff), the set of
colourings with no monochromatic solution inside the window `[1, N]` is closed (each solution
condition only looks at finitely many coordinates), and these sets decrease in `N`. Their
intersection is therefore nonempty, and any colouring in it has no monochromatic solution at all.
-/

namespace G21W
open Green21

theorem compact_transfer (k K : ℕ) (a : Fin k → ℤ)
    (h : ∀ N : ℕ, ∃ col : ℕ → Fin K,
        ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
          (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0) :
    ∃ col : ℕ → Fin K, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := by
  let S : ℕ → Set (ℕ → Fin K) := fun N => {col | ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i, x i ≤ N) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}
  have hcl : ∀ N, IsClosed (S N) := by
    intro N
    have e : S N = ⋂ x : Fin k → ℕ, (fun col : ℕ → Fin K => fun i => col (x i)) ⁻¹'
        {v : Fin k → Fin K | (∀ i, 0 < x i) → (∀ i, x i ≤ N) → (∀ i j, v i = v j) →
          ∑ i, a i * x i ≠ 0} := by
      ext col
      simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun x =>
      (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply _)
  obtain ⟨col, hcol⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun N col hc x h1 h2 h3 => hc x h1 (fun i => Nat.le_succ_of_le (h2 i)) h3)
    (fun N => h N) (hcl 0).isCompact hcl
  refine ⟨col, fun x h1 h3 => ?_⟩
  have hc := Set.mem_iInter.mp hcol (∑ i, x i)
  exact hc x h1 (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (x j))
    (Finset.mem_univ i)) h3

end G21W

theorem OMA.solution : OMA.R_Green21_green_21_R2.H3 := by
  intro k K h a ha
  obtain ⟨col, hcol⟩ := G21W.compact_transfer k K a (h a ha)
  unfold Green21.minColours
  exact Nat.sInf_le ⟨col, hcol⟩
