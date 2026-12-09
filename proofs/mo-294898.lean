import OMAStatements.S_mo_294898

open Configuration

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  have hpts : Fintype.card P = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 :=
    ProjectivePlane.card_points P L
  have hlines : Fintype.card L = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 :=
    ProjectivePlane.card_lines P L
  have horder : 1 < ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  have hline_card : ∀ l : L, Fintype.card { p : P // p ∈ l } = ProjectivePlane.order P L + 1 := by
    intro l
    rw [← Nat.card_eq_fintype_card]
    exact ProjectivePlane.pointCount_eq P l
  have hnorm : ∀ l : L, ∑ p : P, OMA.S_mo_294898.vec P L l p ^ 2 = 1 := by
    intro l
    have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
    simp only [OMA.S_mo_294898.vec]
    have hsq : ∀ p : P, (if p ∈ l then 1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) else 0) ^ 2 =
        if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
      intro p
      split_ifs
      · rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hsq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
      rw [← Fintype.card_subtype]
      exact hline_card l
    rw [hc, Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel hpos.ne'
  have hdot : ∀ l l' : L, l ≠ l' →
      ∑ p : P, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p =
        1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    intro l l' hne
    have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
    obtain ⟨p0, hp0, huniq⟩ := HasPoints.existsUnique_point P L l l' hne
    rw [Finset.sum_eq_single p0]
    · simp only [OMA.S_mo_294898.vec, if_pos hp0.1, if_pos hp0.2]
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hpos.le]
    · intro p _ hpne
      simp only [OMA.S_mo_294898.vec]
      split_ifs with h1 h2
      · exfalso
        exact hpne (huniq p ⟨h1, h2⟩)
      · simp
      · simp
      · simp
    · simp
  have hinj : Function.Injective (OMA.S_mo_294898.vec P L) := by
    intro l l' h
    by_contra hne
    have h1 := hnorm l
    have h2 := hdot l l' hne
    rw [← h] at h2
    simp_rw [← sq] at h2
    rw [h1] at h2
    have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
    rw [eq_div_iff hpos.ne'] at h2
    have hlt : (1 : ℝ) < ProjectivePlane.order P L := by exact_mod_cast horder
    linarith
  exact ⟨hpts, hlines, hinj, hnorm, hdot⟩
