import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1
-- Credit: @Oceanswave

/-!
Cauchy-Schwarz collision bound: partitioning `T'` into fibers of `f : α → β` gives
`∑ b ∈ T'.image f, c b = T'.card` and
`∑ b ∈ T'.image f, c b ^ 2 = (T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card`.
Applying `sq_sum_le_card_mul_sum_sq` in `ℕ` and casting to `ℝ` yields the result.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T' f
  let c : β → ℕ := fun b => (T'.filter (fun a => f a = b)).card
  have hsum : ∑ b ∈ T'.image f, c b = T'.card :=
    (Finset.card_eq_sum_card_image f T').symm
  let P := (T' ×ˢ T').filter (fun p => f p.1 = f p.2)
  have hsq_eq : ∑ b ∈ T'.image f, c b ^ 2 = P.card := by
    have hfib : ∀ b ∈ T'.image f, c b ^ 2 = (P.filter (fun p => f p.1 = b)).card := by
      intro b _
      dsimp only [c]
      rw [sq, ← Finset.card_product]
      congr 1
      ext p
      simp only [P, Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp1, hf1⟩, ⟨hp2, hf2⟩⟩
        exact ⟨⟨⟨hp1, hp2⟩, hf1.trans hf2.symm⟩, hf1⟩
      · rintro ⟨⟨⟨hp1, hp2⟩, hfeq⟩, hf1⟩
        exact ⟨⟨hp1, hf1⟩, ⟨hp2, hfeq.symm.trans hf1⟩⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, p.1, h.1.1, rfl⟩
  have hsplit : P.card = (T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card := by
    have hadd : (P.filter (fun p => p.1 ≠ p.2)).card +
        (P.filter (fun p => ¬ p.1 ≠ p.2)).card = P.card :=
      Finset.card_filter_add_card_filter_not (fun p : α × α => p.1 ≠ p.2)
    have hoff : P.filter (fun p => p.1 ≠ p.2) = T'.offDiag.filter (fun p => f p.1 = f p.2) := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hp1, hp2⟩, hfeq⟩, hne⟩
        exact ⟨⟨hp1, hp2, hne⟩, hfeq⟩
      · rintro ⟨⟨hp1, hp2, hne⟩, hfeq⟩
        exact ⟨⟨⟨hp1, hp2⟩, hfeq⟩, hne⟩
    have hdiag : P.filter (fun p => ¬ p.1 ≠ p.2) = T'.image (fun a => (a, a)) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, not_ne_iff]
      constructor
      · rintro ⟨⟨⟨hx, _⟩, _⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨a, ha, hpair⟩
        cases hpair
        exact ⟨⟨⟨ha, ha⟩, rfl⟩, rfl⟩
    have hdiag_card : (T'.image (fun a => (a, a))).card = T'.card :=
      Finset.card_image_of_injective T' (fun _ _ h => (Prod.mk.inj h).1)
    rw [← hadd, hoff, hdiag, hdiag_card]
  have hcs_nat : T'.card ^ 2 ≤
      (T'.image f).card * ((T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card) := by
    rw [← hsplit, ← hsq_eq, ← hsum]
    exact sq_sum_le_card_mul_sum_sq
  have hcs_real : ((T'.card ^ 2 : ℕ) : ℝ) ≤
      (((T'.image f).card *
        ((T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcs_nat
  push_cast at hcs_real
  exact hcs_real
