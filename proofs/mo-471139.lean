import OMAStatements.S_mo_471139

open OMA.S_mo_471139

private lemma countExcedance_three_le_one : countExcedance 3 ≤ 1 := by
  dsimp only [countExcedance]
  have hsz : Nat.size 3 + 1 = 3 := by decide
  rw [hsz]
  have htarget : ((Finset.Ico 1 3).filter fun i => (3 : ℕ).testBit (i - 1)).image (fun i => 3 - i) =
      ({1, 2} : Finset ℕ) := by decide
  rw [htarget]
  refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ => ?_
  have hspec : ∀ σ : Equiv.Perm (Fin 3),
      (Finset.univ.filter fun z : Fin 3 => z < σ z).image (fun z => z.val + 1) = ({1, 2} : Finset ℕ) →
      σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by
    intro σ hσ
    have h1 : (1 : ℕ) ∈ (Finset.univ.filter fun z : Fin 3 => z < σ z).image (fun z => z.val + 1) := by
      rw [hσ]; simp
    have h2 : (2 : ℕ) ∈ (Finset.univ.filter fun z : Fin 3 => z < σ z).image (fun z => z.val + 1) := by
      rw [hσ]; simp
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨z₁, hz₁, hz₁eq⟩
    rcases h2 with ⟨z₂, hz₂, hz₂eq⟩
    rw [Finset.mem_filter] at hz₁ hz₂
    have hz₁0 : z₁ = 0 := by
      fin_cases z₁ <;> simp at hz₁eq ⊢
    have hz₂1 : z₂ = 1 := by
      fin_cases z₂ <;> simp at hz₂eq ⊢
    subst hz₁0 hz₂1
    have h0lt : (0 : Fin 3) < σ 0 := hz₁.2
    have h1lt : (1 : Fin 3) < σ 1 := hz₂.2
    have hs1 : σ 1 = 2 := by omega
    have hs0 : σ 0 = 1 := by
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      omega
    have hs2 : σ 2 = 0 := by
      have hne0 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      have hne1 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
      omega
    exact ⟨hs0, hs1, hs2⟩
  rw [Finset.mem_filter] at h₁ h₂
  have p₁ := hspec σ₁ h₁.2
  have p₂ := hspec σ₂ h₂.2
  ext x
  fin_cases x
  · exact congrArg Fin.val (p₁.1.trans p₂.1.symm)
  · exact congrArg Fin.val (p₁.2.1.trans p₂.2.1.symm)
  · exact congrArg Fin.val (p₁.2.2.trans p₂.2.2.symm)

private lemma countExcedance_two_pos : 0 < countExcedance 2 := by
  dsimp only [countExcedance]
  have hsz : Nat.size 2 + 1 = 3 := by decide
  rw [hsz]
  have htarget : ((Finset.Ico 1 3).filter fun i => (2 : ℕ).testBit (i - 1)).image (fun i => 3 - i) =
      ({1} : Finset ℕ) := by decide
  rw [htarget, Finset.card_pos]
  refine ⟨Equiv.swap (0 : Fin 3) 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    fin_cases z
    · simp
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
  · rintro rfl
    refine ⟨0, ?_, rfl⟩
    decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro hmain
  have h := hmain 0 1 1 1 0 (by decide) (by decide)
  have hw1 : weight 1 1 1 = 0 := by simp [weight]
  have hw2 : weight 2 0 0 = 1 := by simp [weight]
  have hw3 : weight 1 1 0 = 1 := by simp [weight]
  have hb0 : block 0 0 0 = 0 := by decide
  have hb1 : block 1 0 0 = 1 := by decide
  have hb2 : block 1 1 0 = 2 := by decide
  simp only [shifted, proposal, rowSum, coefficient, hb0, hb1, hb2,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [Nat.sub_self, Nat.sub_zero, Nat.sub_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, Nat.cast_zero, zero_add, sub_zero, pow_one, pow_zero, mul_one, one_mul,
    div_one, Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right,
    Int.cast_zero, Int.cast_one, hw1, hw2, hw3] at h
  norm_num at h
  rw [hw2] at h
  norm_num at h
  have h3 : (countExcedance 3 : ℚ) ≤ 1 := by exact_mod_cast countExcedance_three_le_one
  have h2 : (1 : ℚ) ≤ countExcedance 2 := by exact_mod_cast countExcedance_two_pos
  have h1 : (0 : ℚ) ≤ countExcedance 1 := Nat.cast_nonneg _
  linarith
