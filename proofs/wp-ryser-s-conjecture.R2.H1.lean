import OMAReductions.R_wp_ryser_s_conjecture_R2

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 := by
  intro r hr V _ _ part H hcard hH
  have hex : ∀ e ∈ H, ∃ v, v ∈ e := fun e he =>
    ⟨_, ((hH e he ⟨0, by omega⟩).exists.choose_spec).1⟩
  refine ⟨H.attach.image (fun e => (hex e.1 e.2).choose), fun e he =>
    ⟨(hex e he).choose, Finset.mem_inter.mpr ⟨(hex e he).choose_spec,
      Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩⟩⟩, ?_⟩
  rcases H.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    subst h0; simp
  · refine ⟨{e0}, Finset.singleton_subset_iff.mpr he0, ?_, ?_⟩
    · intro e he f hf hef
      rw [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef
    · rw [Finset.card_singleton, mul_one]
      exact Finset.card_image_le.trans ((Finset.card_attach).le.trans hcard)
