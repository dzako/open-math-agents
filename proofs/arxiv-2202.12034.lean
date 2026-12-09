import OMAStatements.S_arxiv_2202_12034

open OMA.S_arxiv_2202_12034

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _hA x Δ
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    refine ⟨{y ∈ Δ | ∀ c ∈ Δ, dotProduct y x ≤ dotProduct c x}, ?_, ?_, ?_⟩
    · intro _hne
      let l : Point n →L[ℝ] ℝ :=
        -(∑ i : Fin n, (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      refine ⟨l, ?_⟩
      ext y
      simp only [Set.mem_setOf_eq, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, neg_le_neg_iff, l]
      have hl : ∀ z : Point n, (∑ i : Fin n, x i * z i) = dotProduct z x := by
        intro z
        simp [dotProduct, mul_comm]
      simp_rw [hl]
    · rw [Set.not_subsingleton_iff]
      refine ⟨a, ⟨ha, fun c hc => (hmin c hc).1⟩, b, ⟨hb, fun c hc => (hmin c hc).2⟩, hab⟩
    · intro y hy c hc
      exact hy.2 c hc
  · rintro ⟨F, hexp, hnsub, hcone⟩
    rw [Set.not_subsingleton_iff] at hnsub
    rcases hnsub with ⟨a, haF, b, hbF, hab⟩
    refine ⟨a, hexp.subset haF, b, hexp.subset hbF, hab, fun c hc => ⟨?_, ?_⟩⟩
    · exact hcone a haF c hc
    · exact hcone b hbF c hc
