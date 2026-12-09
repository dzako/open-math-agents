import OMAStatements.S_arxiv_2208_14597

open Dynamics Set ExpGrowth Filter

lemma OMA.fixed_entropy_le {X : Type*} [UniformSpace X] (T : X → X) (F : Set X)
    (hF : TotallyBounded F) (hfix : ∀ x ∈ F, T x = x) : coverEntropy T F ≤ 0 := by
  refine iSup₂_le fun U hU => ?_
  obtain ⟨t, htF, htfin, hcov⟩ := hF.exists_subset hU
  have hmc : ∀ n, coverMincard T F U n ≤ (htfin.toFinset.card : ℕ∞) := by
    intro n
    apply IsDynCoverOf.coverMincard_le_card
    intro x hx
    have := hcov hx
    simp only [mem_iUnion, mem_setOf_eq] at this
    obtain ⟨y, hy, hxy⟩ := this
    refine ⟨y, by simpa using hy, ?_⟩
    show (x, y) ∈ dynEntourage T U n
    rw [mem_dynEntourage]
    intro k _
    rw [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (htF hy))]
    exact hxy
  unfold coverEntropyEntourage
  have h1 : expGrowthSup (fun n : ℕ => ((coverMincard T F U n : ℕ∞) : ENNReal))
      ≤ expGrowthSup (fun _ : ℕ => (1 : ENNReal)) := by
    apply expGrowthSup_le_of_eventually_le (b := (htfin.toFinset.card : ENNReal))
      (ENNReal.natCast_ne_top _)
    refine Eventually.of_forall fun n => ?_
    simp only [mul_one]
    exact_mod_cast ENat.toENNReal_mono (hmc n)
  rwa [expGrowthSup_const one_ne_zero ENNReal.one_ne_top] at h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hK hne hfix hKm
  rw [coverEntropy_restrict]
  unfold OMA.S_arxiv_2208_14597.compactSubsetEntropy
  apply le_antisymm
  · exact le_iSup (fun L : {K : Set X // IsCompact K} => coverEntropy T L.1) ⟨K, hK⟩
  · refine iSup_le fun ⟨L, hL⟩ => ?_
    have h0 : coverEntropy T (L \ K) ≤ coverEntropy T K :=
      (OMA.fixed_entropy_le T _ (hL.totallyBounded.subset diff_subset)
        (fun x hx => hfix x hx.2)).trans (coverEntropy_nonneg T hne)
    calc coverEntropy T L ≤ coverEntropy T (K ∪ (L \ K)) :=
          coverEntropy_monotone T (by intro x hx; by_cases h : x ∈ K <;> simp [h, hx])
      _ = coverEntropy T K := by rw [coverEntropy_union, max_eq_left h0]
