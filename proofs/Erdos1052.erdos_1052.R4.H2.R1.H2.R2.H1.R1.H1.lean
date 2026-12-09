import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R4.H2.R1.H2.R2.H1.R1.H1: choose one preimage in S for each point of
-- f(S) (Mathlib's `Finset.exists_subset_injOn_image_eq_of_surjOn`), giving R with f injective on
-- R and |R| = |f(S)|. On R the relation x — f x has degree at most two (f is injective there
-- and has no fixed points), so a greedy choice, taking v and discarding f v and the preimage of
-- v, keeps at least one point in three: a set T with T ∩ f(T) = ∅ and |R| ≤ 3|T|.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H1

/-- Greedy independent set in the degree-two graph `x — f x` on a set where `f` is injective
and fixed-point free: pick `v`, discard `f v` and the preimage of `v`, recurse. -/
theorem greedy (f : ℕ → ℕ) : ∀ (n : ℕ) (R : Finset ℕ), R.card = n → (∀ q ∈ R, f q ≠ q) →
    Set.InjOn f (R : Set ℕ) → ∃ T ⊆ R, Disjoint T (T.image f) ∧ R.card ≤ 3 * T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRn hfix hinj
  rcases R.eq_empty_or_nonempty with hR | ⟨v, hv⟩
  · exact ⟨∅, by simp, by simp, by simp [hR]⟩
  classical
  set R' := R.filter (fun x => x ≠ v ∧ x ≠ f v ∧ f x ≠ v) with hR'
  have hR'R : R' ⊆ R := Finset.filter_subset _ _
  have hvR' : v ∉ R' := by simp [hR']
  have hlt : R'.card < R.card := Finset.card_lt_card
    (Finset.ssubset_iff_of_subset hR'R |>.2 ⟨v, hv, hvR'⟩)
  have hcard : R.card ≤ R'.card + 3 := by
    rw [← Finset.card_filter_add_card_filter_not (s := R)
      (fun x => x ≠ v ∧ x ≠ f v ∧ f x ≠ v)]
    have hsub : R.filter (fun x => ¬ (x ≠ v ∧ x ≠ f v ∧ f x ≠ v)) ⊆
        {v, f v} ∪ R.filter (fun x => f x = v) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      by_cases h1 : x = v
      · exact Or.inl (Or.inl h1)
      by_cases h2 : x = f v
      · exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx.1, by by_contra h3; exact hx.2 ⟨h1, h2, h3⟩⟩
    have hone : (R.filter (fun x => f x = v)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
    have h2 : ({v, f v} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hg : (R.filter (fun x => x ≠ v ∧ x ≠ f v ∧ f x ≠ v)).card = R'.card := rfl
    omega
  obtain ⟨T', hT'R', hdisj, hT'card⟩ := ih R'.card (by omega) R' rfl
    (fun q hq => hfix q (hR'R hq)) (hinj.mono (by exact_mod_cast hR'R))
  have hvT' : v ∉ T' := fun h => hvR' (hT'R' h)
  refine ⟨insert v T', Finset.insert_subset hv (hT'R'.trans hR'R), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hai
    rw [Finset.mem_image] at hai
    obtain ⟨x, hx, hxa⟩ := hai
    rw [Finset.mem_insert] at ha hx
    rcases ha with rfl | ha
    · rcases hx with rfl | hx
      · exact hfix x hv hxa
      · have := hT'R' hx
        rw [hR', Finset.mem_filter] at this
        exact this.2.2.2 hxa
    · rcases hx with rfl | hx
      · have := hT'R' ha
        rw [hR', Finset.mem_filter] at this
        exact this.2.2.1 hxa.symm
      · exact Finset.disjoint_left.1 hdisj ha (Finset.mem_image.2 ⟨x, hx, hxa⟩)
  · rw [Finset.card_insert_of_notMem hvT']
    omega

theorem main_step : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, f q ≠ q) →
    ∃ T ⊆ S, Set.InjOn f (T : Set ℕ) ∧ Disjoint T (T.image f) ∧
      (S.image f).card ≤ 3 * T.card := by
  intro S f hfix
  classical
  obtain ⟨R, hRS, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f)
    (S : Set ℕ) (S.image f) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, hx, rfl⟩)
  have hRS' : R ⊆ S := by exact_mod_cast hRS
  obtain ⟨T, hTR, hdisj, hcard⟩ := greedy f R.card R rfl (fun q hq => hfix q (hRS' hq)) hinj
  refine ⟨T, hTR.trans hRS', hinj.mono (by exact_mod_cast hTR), hdisj, ?_⟩
  rw [← himg, Finset.card_image_of_injOn hinj]
  exact hcard

end OMA.P_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1.H1 :=
  OMA.P_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H1.main_step
