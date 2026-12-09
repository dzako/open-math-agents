import OMAStatements.S_arxiv_2611_19371

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean:0 (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma mem_rothe {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n} :
    toLex (i, j) ∈ OMA.S_arxiv_2611_19371.rothe w ↔ j < w i ∧ i < w.symm j := by
  simp [OMA.S_arxiv_2611_19371.rothe]

lemma mem_inversions {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n} :
    toLex (i, j) ∈ OMA.S_arxiv_2611_19371.inversions w ↔ i < j ∧ w j < w i := by
  simp [OMA.S_arxiv_2611_19371.inversions]

lemma lex_le {n : ℕ} {a b c d : Fin n} :
    toLex (a, b) ≤ toLex (c, d) ↔ a < c ∨ a = c ∧ b ≤ d :=
  Prod.Lex.toLex_le_toLex

lemma rothe_of_inversion {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hw : w j < w i) : toLex (i, w j) ∈ OMA.S_arxiv_2611_19371.rothe w := by
  rw [mem_rothe]
  exact ⟨hw, by rw [Equiv.symm_apply_apply]; exact hij⟩

lemma inversion_of_rothe {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hj : j < w i) (hi : i < w.symm j) : toLex (i, w.symm j) ∈ OMA.S_arxiv_2611_19371.inversions w := by
  rw [mem_inversions]
  exact ⟨hi, by rw [Equiv.apply_symm_apply]; exact hj⟩

lemma mono_above {n : ℕ} {w : Equiv.Perm (Fin n)} {q : Fin n}
    (h : ∀ i j : Fin n, q < i → i < j → ¬ w j < w i) :
    ∀ j₁ j₂ : Fin n, q < j₁ → j₁ < j₂ → w j₁ < w j₂ := by
  intro j₁ j₂ hq h12
  rcases lt_trichotomy (w j₁) (w j₂) with hlt | heq | hgt
  · exact hlt
  · exact absurd (w.injective heq) (ne_of_lt h12)
  · exact absurd hgt (h j₁ j₂ hq h12)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨hmem, hub⟩
    rw [mem_rothe] at hmem
    obtain ⟨hpwq, hqwp⟩ := hmem
    have hmemI : toLex (q, w.symm p) ∈ OMA.S_arxiv_2611_19371.inversions w :=
      inversion_of_rothe hpwq hqwp
    have hmax : ∀ i j : Fin n, i < j → w j < w i → i ≤ q := by
      intro i j hij hw
      have hle := hub (rothe_of_inversion hij hw)
      rw [lex_le] at hle
      rcases hle with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have hno : ∀ i j : Fin n, q < i → i < j → ¬ w j < w i := by
      intro i j hqi hij hw
      exact (not_le_of_gt hqi) (hmax i j hij hw)
    have hmono := mono_above hno
    refine ⟨hmemI, ?_⟩
    intro y hy
    obtain ⟨i, j, rfl, hij, hw⟩ : ∃ i j, y = toLex (i, j) ∧ i < j ∧ w j < w i := by
      refine ⟨(ofLex y).1, (ofLex y).2, ?_, hy.1, hy.2⟩
      simp
    rw [lex_le]
    rcases lt_or_eq_of_le (hmax i j hij hw) with hiq | hiq
    · exact Or.inl hiq
    · right
      refine ⟨hiq, ?_⟩
      have hle := hub (rothe_of_inversion hij hw)
      rw [lex_le] at hle
      have hwp : w j ≤ p := by
        rcases hle with h | ⟨h, h2⟩
        · exact absurd (hiq ▸ h) (lt_irrefl q)
        · exact h2
      by_contra hcon
      rw [not_le] at hcon
      have hlt := hmono (w.symm p) j hqwp hcon
      rw [Equiv.apply_symm_apply] at hlt
      exact (not_lt_of_ge hwp) hlt
  · rintro ⟨hmem, hub⟩
    rw [mem_inversions] at hmem
    obtain ⟨hqj, hpwq⟩ := hmem
    rw [Equiv.apply_symm_apply] at hpwq
    have hmemR : toLex (q, p) ∈ OMA.S_arxiv_2611_19371.rothe w := by
      rw [mem_rothe]
      exact ⟨hpwq, hqj⟩
    have hmax : ∀ i j : Fin n, j < w i → i < w.symm j → i ≤ q := by
      intro i j hj hi
      have hle := hub (inversion_of_rothe hj hi)
      rw [lex_le] at hle
      rcases hle with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have hno : ∀ i j : Fin n, q < i → i < j → ¬ w j < w i := by
      intro i j hqi hij hw
      exact (not_le_of_gt hqi)
        (hmax i (w j) hw (by rw [Equiv.symm_apply_apply]; exact hij))
    have hmono := mono_above hno
    refine ⟨hmemR, ?_⟩
    intro y hy
    obtain ⟨i, j, rfl, hj, hi⟩ : ∃ i j, y = toLex (i, j) ∧ j < w i ∧ i < w.symm j := by
      refine ⟨(ofLex y).1, (ofLex y).2, ?_, hy.1, hy.2⟩
      simp
    rw [lex_le]
    rcases lt_or_eq_of_le (hmax i j hj hi) with hiq | hiq
    · exact Or.inl hiq
    · right
      refine ⟨hiq, ?_⟩
      have hle := hub (inversion_of_rothe hj hi)
      rw [lex_le] at hle
      have hwp : w.symm j ≤ w.symm p := by
        rcases hle with h | ⟨h, h2⟩
        · exact absurd (hiq ▸ h) (lt_irrefl q)
        · exact h2
      by_contra hcon
      rw [not_le] at hcon
      rcases lt_trichotomy (w.symm j) (w.symm p) with hlt | heq | hgt
      · have h2 := hmono (w.symm j) (w.symm p) (hiq ▸ hi) hlt
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
        exact (not_lt_of_ge (le_of_lt hcon)) h2
      · have hjeq : j = p := by
          rw [← Equiv.apply_symm_apply w j, heq, Equiv.apply_symm_apply]
        exact (lt_irrefl p) (hjeq ▸ hcon)
      · exact (not_le_of_gt hgt) hwp

