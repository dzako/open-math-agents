import OMAStatements.S_mo_275077

open Polynomial

namespace Mo275077Disproof

private lemma complex_factor_list (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree) :
    ∃ l : List (Polynomial ℂ), l.length = p.natDegree ∧
      (∀ q ∈ l, q.natDegree = 1) ∧ l.prod = p := by
  generalize hd : p.natDegree = d at hp ⊢
  induction d generalizing p with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨[p], rfl, fun q hq => by simp only [List.mem_singleton] at hq; rw [hq, hd], by simp⟩
    | succ m =>
      have hdeg : p.degree ≠ 0 := by
        intro h0
        have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      have hdvd : (Polynomial.X - Polynomial.C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
      rcases hdvd with ⟨q, hq⟩
      have hp0 : p ≠ 0 := by
        intro h0; subst h0; simp at hd
      have hq0 : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq; exact hp0 hq
      have hlin_deg : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C r
      have hq_deg : q.natDegree = m + 1 := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0
        rw [← hq, hlin_deg, hd] at hmul
        omega
      obtain ⟨l, hlen, hl_deg, hl_prod⟩ := ih q hq_deg (by omega)
      refine ⟨(Polynomial.X - Polynomial.C r) :: l, by simp [hlen], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hlin_deg
        · exact hl_deg u hu'
      · rw [List.prod_cons, hl_prod, ← hq]

private lemma isAlgClosedRing_complex : OMA.S_mo_275077.IsAlgClosedRing ℂ := by
  intro p hp
  obtain ⟨l, _, hl_deg, hl_prod⟩ := complex_factor_list p hp
  exact ⟨l, hl_deg, hl_prod⟩

private noncomputable def pairPoly (p₁ p₂ : Polynomial ℂ) : Polynomial (ℂ × ℂ) :=
  ∑ n ∈ Finset.range (max p₁.natDegree p₂.natDegree + 1),
    Polynomial.monomial n (p₁.coeff n, p₂.coeff n)

private lemma pairPoly_coeff (p₁ p₂ : Polynomial ℂ) (n : ℕ) :
    (pairPoly p₁ p₂).coeff n = (p₁.coeff n, p₂.coeff n) := by
  unfold pairPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · have hgt : max p₁.natDegree p₂.natDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn; omega
    have h1 : p₁.natDegree < n := lt_of_le_of_lt (le_max_left _ _) hgt
    have h2 : p₂.natDegree < n := lt_of_le_of_lt (le_max_right _ _) hgt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    rfl

private lemma pairPoly_mul (a₁ a₂ b₁ b₂ : Polynomial ℂ) :
    pairPoly a₁ a₂ * pairPoly b₁ b₂ = pairPoly (a₁ * b₁) (a₂ * b₂) := by
  apply Polynomial.ext
  intro n
  rw [pairPoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
  simp only [pairPoly_coeff, Prod.mk_mul_mk]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

private lemma pairPoly_one : pairPoly 1 1 = 1 := by
  apply Polynomial.ext
  intro n
  simp only [pairPoly_coeff, Polynomial.coeff_one]
  split_ifs <;> rfl

private lemma pairPoly_natDegree (p₁ p₂ : Polynomial ℂ) :
    (pairPoly p₁ p₂).natDegree = max p₁.natDegree p₂.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [pairPoly_coeff]
    have h1 : p₁.natDegree < n := lt_of_le_of_lt (le_max_left _ _) hn
    have h2 : p₂.natDegree < n := lt_of_le_of_lt (le_max_right _ _) hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    rfl
  · refine max_le ?_ ?_
    · by_cases h1 : p₁ = 0
      · simp [h1]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [pairPoly_coeff]
        intro h0
        exact Polynomial.leadingCoeff_ne_zero.mpr h1 (congrArg Prod.fst h0)
    · by_cases h2 : p₂ = 0
      · simp [h2]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [pairPoly_coeff]
        intro h0
        exact Polynomial.leadingCoeff_ne_zero.mpr h2 (congrArg Prod.snd h0)

private lemma pad_factors (p : Polynomial ℂ) (d : ℕ) (hd : 1 ≤ d) (hpd : p.natDegree ≤ d) :
    ∃ l : List (Polynomial ℂ), l.length = d ∧ (∀ q ∈ l, q.natDegree ≤ 1) ∧ l.prod = p := by
  by_cases hp : 1 ≤ p.natDegree
  · obtain ⟨l, hlen, hl_deg, hl_prod⟩ := complex_factor_list p hp
    refine ⟨l ++ List.replicate (d - p.natDegree) (1 : Polynomial ℂ), ?_, ?_, ?_⟩
    · simp [hlen, hpd]
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact le_of_eq (hl_deg q h1)
      · rw [List.eq_of_mem_replicate h2]; simp
    · rw [List.prod_append, hl_prod, List.prod_replicate, one_pow, mul_one]
  · have hdeg0 : p.natDegree = 0 := by omega
    refine ⟨p :: List.replicate (d - 1) (1 : Polynomial ℂ), ?_, ?_, ?_⟩
    · simp; omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | h2
      · omega
      · rw [List.eq_of_mem_replicate h2]; simp
    · rw [List.prod_cons, List.prod_replicate, one_pow, mul_one]

private lemma isAlgClosedRing_complex_prod : OMA.S_mo_275077.IsAlgClosedRing (ℂ × ℂ) := by
  intro p hp
  let p₁ : Polynomial ℂ := p.map (RingHom.fst ℂ ℂ)
  let p₂ : Polynomial ℂ := p.map (RingHom.snd ℂ ℂ)
  have hp_eq : p = pairPoly p₁ p₂ := by
    apply Polynomial.ext
    intro n
    rw [pairPoly_coeff, Polynomial.coeff_map, Polynomial.coeff_map]
    rfl
  have hdeg : p.natDegree = max p₁.natDegree p₂.natDegree := by
    rw [hp_eq, pairPoly_natDegree]
  have hzip : ∀ (l₁ l₂ : List (Polynomial ℂ)), l₁.length = l₂.length →
      (List.zipWith pairPoly l₁ l₂).prod = pairPoly l₁.prod l₂.prod := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl
      cases l₂ with
      | nil => exact pairPoly_one.symm
      | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro l₂ hl
      cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        simp only [List.zipWith_cons_cons, List.prod_cons]
        rw [ih l₂ (by simpa using hl), pairPoly_mul]
  rcases le_total p₂.natDegree p₁.natDegree with hle | hle
  · have hd1 : 1 ≤ p₁.natDegree := by rw [max_eq_left hle] at hdeg; omega
    obtain ⟨l₁, hlen₁, hdeg₁, hprod₁⟩ := complex_factor_list p₁ hd1
    obtain ⟨l₂, hlen₂, hdeg₂, hprod₂⟩ := pad_factors p₂ p₁.natDegree hd1 hle
    refine ⟨List.zipWith pairPoly l₁ l₂, ?_, ?_⟩
    · intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith, pairPoly_natDegree]
      have h1 : (l₁[i]'(by simp only [List.length_zipWith] at hi; omega)).natDegree = 1 :=
        hdeg₁ _ (List.getElem_mem _)
      have h2 : (l₂[i]'(by simp only [List.length_zipWith] at hi; omega)).natDegree ≤ 1 :=
        hdeg₂ _ (List.getElem_mem _)
      omega
    · rw [hzip l₁ l₂ (hlen₁.trans hlen₂.symm), hprod₁, hprod₂, ← hp_eq]
  · have hd2 : 1 ≤ p₂.natDegree := by rw [max_eq_right hle] at hdeg; omega
    obtain ⟨l₂, hlen₂, hdeg₂, hprod₂⟩ := complex_factor_list p₂ hd2
    obtain ⟨l₁, hlen₁, hdeg₁, hprod₁⟩ := pad_factors p₁ p₂.natDegree hd2 hle
    refine ⟨List.zipWith pairPoly l₁ l₂, ?_, ?_⟩
    · intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith, pairPoly_natDegree]
      have h1 : (l₁[i]'(by simp only [List.length_zipWith] at hi; omega)).natDegree ≤ 1 :=
        hdeg₁ _ (List.getElem_mem _)
      have h2 : (l₂[i]'(by simp only [List.length_zipWith] at hi; omega)).natDegree = 1 :=
        hdeg₂ _ (List.getElem_mem _)
      omega
    · rw [hzip l₁ l₂ (hlen₁.trans hlen₂.symm), hprod₁, hprod₂, ← hp_eq]

private lemma rightEval_id (p : Polynomial ℂ) (α : ℂ) :
    OMA.S_mo_275077.rightEval (RingHom.id ℂ) p α = p.eval α := by
  unfold OMA.S_mo_275077.rightEval
  rw [Polynomial.eval_eq_sum]
  rfl

private lemma rightEval_diag (p : Polynomial ℂ) (a b : ℂ) :
    OMA.S_mo_275077.rightEval (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)) p (a, b) =
      (p.eval a, p.eval b) := by
  unfold OMA.S_mo_275077.rightEval
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

end Mo275077Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro hmain
  have huniq := (hmain (K := ℂ)).2
  have hcl1 : OMA.S_mo_275077.IsRightAlgClosure (RingHom.id ℂ) := by
    refine ⟨inferInstance, Mo275077Disproof.isAlgClosedRing_complex, fun α => ?_⟩
    refine ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, ?_⟩
    rw [Mo275077Disproof.rightEval_id]
    simp
  have hcl2 : OMA.S_mo_275077.IsRightAlgClosure (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)) := by
    refine ⟨inferInstance, Mo275077Disproof.isAlgClosedRing_complex_prod, fun ⟨a, b⟩ => ?_⟩
    refine ⟨(Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b),
      mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b), ?_⟩
    rw [Mo275077Disproof.rightEval_diag]
    simp
  obtain ⟨e, _⟩ := huniq ℂ (ℂ × ℂ) (RingHom.id ℂ) (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ))
    hcl1 hcl2
  have hmul : e.symm ((1 : ℂ), (0 : ℂ)) * e.symm ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [← map_mul]
    have h0 : ((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ)) = (0 : ℂ × ℂ) := by ext <;> simp
    rw [h0, map_zero]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have h := congrArg e h1
    rw [e.apply_symm_apply, map_zero] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · have h := congrArg e h2
    rw [e.apply_symm_apply, map_zero] at h
    exact one_ne_zero (congrArg Prod.snd h)
