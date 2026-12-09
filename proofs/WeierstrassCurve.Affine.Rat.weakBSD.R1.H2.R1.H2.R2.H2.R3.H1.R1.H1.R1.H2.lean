import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H1.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (G : ℂ → ℂ) (r a : ℕ), AnalyticAt ℂ G 1 → meromorphicOrderAt G 1 = (a : WithTop ℤ) → (∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z) → r % 2 = a % 2 -- standard: modularity and nonzero Dirichlet series

/-- An analytic function with `G (2 - z) = (-1) ^ r * G z` near `1` vanishes at `1` to an
order of the same parity as `r`. -/
theorem OMA.parity_of_reflection (G : ℂ → ℂ) (r a : ℕ) (hG : AnalyticAt ℂ G 1)
    (ha : meromorphicOrderAt G 1 = (a : WithTop ℤ))
    (hfe : ∀ᶠ z in nhds (1 : ℂ), G (2 - z) = (-1 : ℂ) ^ r * G z) : r % 2 = a % 2 := by
  have ha' : meromorphicOrderAt G 1 = ((a : ℤ) : WithTop ℤ) := by rw [ha]; rfl
  obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff hG.meromorphicAt).1 ha'
  have htend : Filter.Tendsto (fun z : ℂ => 2 - z) (nhdsWithin 1 {1}ᶜ) (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Filter.Tendsto (fun z : ℂ => 2 - z) (nhds 1) (nhds (2 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      have h21 : (2 : ℂ) - 1 = 1 := by norm_num
      rw [h21] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall (fun z hz => ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h
      exact hz (by linear_combination -h)
  have hev2 := htend.eventually hev
  have hfe' := hfe.filter_mono (nhdsWithin_le_nhds (s := {1}ᶜ))
  have hmain : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ,
      (-1 : ℂ) ^ a * g (2 - z) = (-1 : ℂ) ^ r * g z := by
    filter_upwards [hev, hev2, hfe', self_mem_nhdsWithin] with z h1 h2 h3 hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
    rw [h1, h2] at h3
    simp only [zpow_natCast, smul_eq_mul] at h3
    have hneg : (2 - z - 1 : ℂ) = -1 * (z - 1) := by ring
    rw [hneg, mul_pow] at h3
    have hpow : (z - 1) ^ a ≠ 0 := pow_ne_zero _ hz1
    apply mul_left_cancel₀ hpow
    linear_combination h3
  have hl : Filter.Tendsto (fun z : ℂ => (-1 : ℂ) ^ a * g (2 - z)) (nhdsWithin 1 {1}ᶜ)
      (nhds ((-1 : ℂ) ^ a * g 1)) := by
    have h : Filter.Tendsto (fun z : ℂ => g (2 - z)) (nhdsWithin 1 {1}ᶜ) (nhds (g 1)) :=
      (hg.continuousAt.tendsto).comp (htend.mono_right nhdsWithin_le_nhds)
    exact h.const_mul _
  have hr : Filter.Tendsto (fun z : ℂ => (-1 : ℂ) ^ r * g z) (nhdsWithin 1 {1}ᶜ)
      (nhds ((-1 : ℂ) ^ r * g 1)) :=
    ((hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).const_mul _
  have heq := tendsto_nhds_unique_of_eventuallyEq hl hr hmain
  have hsign : (-1 : ℂ) ^ a = (-1 : ℂ) ^ r := mul_right_cancel₀ hg1 heq
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two r] at hsign
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one r with h1 | h1
  · omega
  · rw [h0, h1] at hsign; norm_num at hsign
  · rw [h0, h1] at hsign; norm_num at hsign
  · omega

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1.H2 :=
  fun G r a hG ha hfe => OMA.parity_of_reflection G r a hG ha hfe
