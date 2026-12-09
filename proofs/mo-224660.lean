import OMAStatements.S_mo_224660
import Mathlib

open scoped Interval
open OMA.S_mo_224660

/-!
Variation of constants for `Y = X - N`, with `Y' = A Y + (A N + b)`.
Let `k s = G s (A s (N s) + b s)` (continuous, so `∫₀ᵗ k` has derivative `k t`).
* `⇒`: `Z t = G t (Y t) - ∫₀ᵗ k` has derivative `-G A Y + G (A X + b) - G (A N + b) = 0`.
  So `Z` is constant, equal to `Z 0 = v`, and applying `F t` (with `F t ∘ G t = id`) gives
  `Y t = F t (v + ∫₀ᵗ k)`.
* `⇐`: differentiate `F t (v + ∫₀ᵗ k)` by the product rule, getting
  `A (F c) + F (G (A N + b)) = A (X - N) + A N + b = A X + b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  set k : ℝ → V n := fun s => G s (A s (N s) + b s) with hk
  have hkc : Continuous k := hGc.clm_apply ((hA.clm_apply hN).add hb)
  have hint : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, k s) (k t) t :=
    fun t => (hkc.integral_hasStrictDerivAt 0 t).hasDerivAt
  constructor
  · rintro ⟨hX0, hY⟩
    let Z : ℝ → V n := fun t => G t (X t - N t) - ∫ s in (0:ℝ)..t, k s
    have hZ : ∀ t, HasDerivAt Z 0 t := by
      intro t
      have h1 := ((hG t).clm_apply (hY t)).sub (hint t)
      refine h1.congr_deriv ?_
      simp only [hk, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_add,
        map_sub]
      abel
    have hZc : ∀ t, Z t = Z 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hZ s).differentiableAt) (fun s => (hZ s).deriv) t 0
    have h0 : Z 0 = v := by simp [Z, hX0, hN0, hG0]
    intro t
    have ht := (hZc t).trans h0
    have hGY : G t (X t - N t) = v + ∫ s in (0:ℝ)..t, k s := by
      simp only [Z] at ht
      rw [← ht]; abel
    have h2 := hFG t (X t - N t)
    rw [hGY] at h2
    rw [h2]; abel
  · intro hX
    refine ⟨by rw [hX 0]; simp [hN0, hF0], fun t => ?_⟩
    have hfun : (fun s => X s - N s) = fun s => F s (v + ∫ u in (0:ℝ)..s, k u) := by
      funext s; rw [hX s]; abel
    rw [hfun]
    have h1 := (hF t).clm_apply ((hint t).const_add v)
    refine h1.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, hk]
    rw [hFG t, hX t, map_add (A t)]
    abel
