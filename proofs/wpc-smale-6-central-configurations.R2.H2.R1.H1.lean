import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `wpc-smale-6-central-configurations.R2.H2.R1.H1`

1. Maps `p` to the complex-affine gauge-fixed configuration `q u = (p u - p x) / (p y - p x)`,
   verifying injectivity, `q x = 0`, `q y = 1`, `‖q u - q v‖ = ‖p u - p v‖ / ‖p x - p y‖`, and
   `d x y = 1` to simplify the Albouy–Chenciner equations.
2. Rules out `r ≤ 0` via the midpoint `(l + r) / 2 < 0` and rules out `i = j` or `{i, j} = {x, y}`
   by choosing `t ∈ (l, r)` distinct from `0` or `1`.
-/

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2_H2_R1.H1 := by
  constructor
  · intro n m x y hxy p hp
    dsimp only
    intro hac
    let c : ℂ := p y - p x
    have hc : c ≠ 0 := sub_ne_zero.mpr (hp.ne hxy.symm)
    let q : Fin n → ℂ := fun u => (p u - p x) / c
    have hqinj : Function.Injective q := by
      intro u v huv
      have h1 : p u - p x = p v - p x := by
        have hmul := congrArg (· * c) huv
        dsimp only [q] at hmul
        rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at hmul
      exact hp (sub_left_inj.mp h1)
    have hqx : q x = 0 := by
      dsimp only [q]
      rw [sub_self, zero_div]
    have hqy : q y = 1 := by
      dsimp only [q]
      exact div_self hc
    have hqdist : ∀ u v : Fin n, ‖q u - q v‖ = ‖p u - p v‖ / ‖p x - p y‖ := by
      intro u v
      dsimp only [q, c]
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, norm_sub_rev (p y) (p x)]
    have hdxy : ‖p x - p y‖ / ‖p x - p y‖ = 1 :=
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hxy)))
    refine ⟨q, hqinj, hqx, hqy, hqdist, fun u v => ?_⟩
    have hV : ∀ a b : Fin n,
        (∑ k ∈ Finset.univ.erase a,
          m k / ‖q k - q a‖ ^ 3 * (‖q k - q b‖ ^ 2 - ‖q k - q a‖ ^ 2 - ‖q a - q b‖ ^ 2)) =
        (∑ k ∈ Finset.univ.erase a,
          m k / (‖p k - p a‖ / ‖p x - p y‖) ^ 3 *
            ((‖p k - p b‖ / ‖p x - p y‖) ^ 2 - (‖p k - p a‖ / ‖p x - p y‖) ^ 2 -
              (‖p a - p b‖ / ‖p x - p y‖) ^ 2)) := by
      intro a b
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hqdist k a, hqdist k b, hqdist a b]
    rw [hV u v, hV v u, hV x y, hV y x, hqdist u v]
    have hstep := hac u v
    rw [hdxy, one_pow] at hstep ⊢
    rwa [mul_one] at hstep
  · intro n x y i j l r hxy hlr hdeg
    have hex_ne : ∀ a : ℝ, ∃ t ∈ Set.Ioo l r, t ≠ a := by
      intro a
      let mid : ℝ := (l + r) / 2
      by_cases hm : mid = a
      · refine ⟨(l + mid) / 2, ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩, ?_⟩
        dsimp only [mid] at hm ⊢
        linarith
      · exact ⟨mid, ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩, hm⟩
    rcases hdeg with hr0 | rfl | ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
    · refine ⟨(l + r) / 2, ⟨by linarith, by linarith⟩, fun p _ h => ?_⟩
      have hnn : 0 ≤ ‖p i - p j‖ / ‖p x - p y‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
    · obtain ⟨t, ht, ht0⟩ := hex_ne 0
      refine ⟨t, ht, fun p _ h => ht0 ?_⟩
      simpa using h.symm
    · obtain ⟨t, ht, ht1⟩ := hex_ne 1
      refine ⟨t, ht, fun p hp h => ht1 ?_⟩
      rw [hix, hjy] at h
      have hne : ‖p x - p y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hxy))
      rw [div_self hne] at h
      exact h.symm
    · obtain ⟨t, ht, ht1⟩ := hex_ne 1
      refine ⟨t, ht, fun p hp h => ht1 ?_⟩
      rw [hiy, hjx] at h
      have hne : ‖p x - p y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hxy))
      rw [norm_sub_rev (p y) (p x), div_self hne] at h
      exact h.symm
