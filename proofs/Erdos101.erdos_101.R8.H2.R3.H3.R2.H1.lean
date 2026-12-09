import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R2

/-!
# Proof of Erdos101.erdos_101.R8.H2.R3.H3.R2.H1

Random 4-coloring averaging over `c : {p // p ∈ P} → Fin 4`: each 4-point fiber
is rainbow with probability `24 / 256 = 3 / 32`, so some 4-partition `(P0, P1, P2, P3)`
of `P` preserves at least `(3 / 32) * U.card` rainbow fibers.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 := by
  intro P U hU4
  let Col := {p // p ∈ P} → Fin 4
  let part (c : Col) (i : Fin 4) : Finset ℝ² :=
    P.filter (fun p => ∃ h : p ∈ P, c ⟨p, h⟩ = i)
  let good (c : Col) (u : ℝ²) : Prop :=
    ∀ i : Fin 4, ((part c i).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 1
  -- For each u ∈ U, exactly 24 * 4^(P.card - 4) colorings make u good.
  have hcount_u : ∀ u ∈ U, 24 * 4 ^ (P.card - 4) ≤ (Finset.univ.filter (fun c : Col => good c u)).card := by
    intro u hu
    let Fu : Finset ℝ² := P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)
    have hFu_card : Fu.card = 4 := hU4 u hu
    have hFu_sub : Fu ⊆ P := Finset.filter_subset _ P
    -- Obtain the 4 distinct elements of Fu.
    obtain ⟨p0, hp0, hcard3⟩ : ∃ p0 ∈ Fu, (Fu.erase p0).card = 3 := by
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < Fu.card)
      exact ⟨p0, hp0, by rw [Finset.card_erase_of_mem hp0, hFu_card]⟩
    obtain ⟨p1, p2, p3, h12, h13, h23, herase⟩ := Finset.card_eq_three.mp hcard3
    have hp1_er : p1 ∈ Fu.erase p0 := by rw [herase]; simp
    have hp2_er : p2 ∈ Fu.erase p0 := by rw [herase]; simp
    have hp3_er : p3 ∈ Fu.erase p0 := by rw [herase]; simp
    have h01 : p0 ≠ p1 := (Finset.mem_erase.mp hp1_er).1.symm
    have h02 : p0 ≠ p2 := (Finset.mem_erase.mp hp2_er).1.symm
    have h03 : p0 ≠ p3 := (Finset.mem_erase.mp hp3_er).1.symm
    have hp1 : p1 ∈ Fu := (Finset.mem_erase.mp hp1_er).2
    have hp2 : p2 ∈ Fu := (Finset.mem_erase.mp hp2_er).2
    have hp3 : p3 ∈ Fu := (Finset.mem_erase.mp hp3_er).2
    have hFu_eq : Fu = {p0, p1, p2, p3} := by
      rw [← Finset.insert_erase hp0, herase]
    -- Map (σ : Equiv.Perm (Fin 4), rest : {p // p ∈ P \ Fu} → Fin 4) injectively into good colorings.
    let emb : Equiv.Perm (Fin 4) × ({p // p ∈ P \ Fu} → Fin 4) → Col := fun ⟨σ, rest⟩ x =>
      if h0 : x.1 = p0 then σ 0
      else if h1 : x.1 = p1 then σ 1
      else if h2 : x.1 = p2 then σ 2
      else if h3 : x.1 = p3 then σ 3
      else rest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        rw [hFu_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0, h1, h2, h3⟩⟩⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨σ1, r1⟩ ⟨σ2, r2⟩ hEq
      have hσ : σ1 = σ2 := by
        apply Equiv.ext
        intro i
        fin_cases i
        · have := congrFun hEq ⟨p0, hFu_sub hp0⟩; simpa [emb] using this
        · have := congrFun hEq ⟨p1, hFu_sub hp1⟩; simpa [emb, h01.symm] using this
        · have := congrFun hEq ⟨p2, hFu_sub hp2⟩; simpa [emb, h02.symm, h12.symm] using this
        · have := congrFun hEq ⟨p3, hFu_sub hp3⟩; simpa [emb, h03.symm, h13.symm, h23.symm] using this
      have hr : r1 = r2 := by
        funext x
        have hxP : x.1 ∈ P := (Finset.mem_sdiff.mp x.2).1
        have hxNot : x.1 ∉ ({p0, p1, p2, p3} : Finset ℝ²) := hFu_eq ▸ (Finset.mem_sdiff.mp x.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxNot
        have := congrFun hEq ⟨x.1, hxP⟩
        simpa [emb, hxNot.1, hxNot.2.1, hxNot.2.2.1, hxNot.2.2.2] using this
      exact Prod.ext hσ hr
    have hemb_good : ∀ z : Equiv.Perm (Fin 4) × ({p // p ∈ P \ Fu} → Fin 4), good (emb z) u := by
      rintro ⟨σ, rest⟩ i
      have hfilt : (part (emb (σ, rest)) i).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) =
          Fu.filter (fun p => ∃ h : p ∈ P, emb (σ, rest) ⟨p, h⟩ = i) := by
        ext p; simp only [part, Fu, Finset.mem_filter]; tauto
      rw [hfilt]
      let p_hit : ℝ² := match σ.symm i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3
      have hsingle : Fu.filter (fun p => ∃ h : p ∈ P, emb (σ, rest) ⟨p, h⟩ = i) = {p_hit} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpFu, hpP, hcol⟩
          rw [hFu_eq] at hpFu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpFu
          rcases hpFu with rfl | rfl | rfl | rfl
          · have : σ 0 = i := by simpa [emb] using hcol
            have hsym : σ.symm i = 0 := by rw [← this, Equiv.symm_apply_apply]
            simp [p_hit, hsym]
          · have : σ 1 = i := by simpa [emb, h01.symm] using hcol
            have hsym : σ.symm i = 1 := by rw [← this, Equiv.symm_apply_apply]
            simp [p_hit, hsym]
          · have : σ 2 = i := by simpa [emb, h02.symm, h12.symm] using hcol
            have hsym : σ.symm i = 2 := by rw [← this, Equiv.symm_apply_apply]
            simp [p_hit, hsym]
          · have : σ 3 = i := by simpa [emb, h03.symm, h13.symm, h23.symm] using hcol
            have hsym : σ.symm i = 3 := by rw [← this, Equiv.symm_apply_apply]
            simp [p_hit, hsym]
        · rintro rfl
          dsimp only [p_hit]
          generalize h : σ.symm i = j
          have hi : σ j = i := by rw [← h, Equiv.apply_symm_apply]
          fin_cases j
          · exact ⟨hp0, hFu_sub hp0, by simpa [emb] using hi⟩
          · exact ⟨hp1, hFu_sub hp1, by simpa [emb, h01.symm] using hi⟩
          · exact ⟨hp2, hFu_sub hp2, by simpa [emb, h02.symm, h12.symm] using hi⟩
          · exact ⟨hp3, hFu_sub hp3, by simpa [emb, h03.symm, h13.symm, h23.symm] using hi⟩
      rw [hsingle, Finset.card_singleton]
    have hcard_dom : Fintype.card (Equiv.Perm (Fin 4) × ({p // p ∈ P \ Fu} → Fin 4)) =
        24 * 4 ^ (P.card - 4) := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hFu_sub, hFu_card]
      rfl
    rw [← hcard_dom, ← Finset.card_univ]
    have hsub : (Finset.univ : Finset (Equiv.Perm (Fin 4) × ({p // p ∈ P \ Fu} → Fin 4))).image emb ⊆
        Finset.univ.filter (fun c : Col => good c u) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨z, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_good z⟩
    rw [← Finset.card_image_of_injective _ hemb_inj]
    exact Finset.card_le_card hsub
  -- Double count over c : Col and u ∈ U.
  have hdouble : ∑ c : Col, (U.filter (fun u => good c u)).card =
      ∑ u ∈ U, (Finset.univ.filter (fun c : Col => good c u)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  by_cases hU0 : U.card = 0
  · refine ⟨∅, ∅, ∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      by simp [hU0], fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hP4 : 4 ≤ P.card := by
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
    have hle := Finset.card_filter_le P (fun p => p 0 * u0 0 + p 1 * u0 1 = 1)
    rw [hU4 u0 hu0] at hle
    exact hle
  have hsum_ge : U.card * (24 * 4 ^ (P.card - 4)) ≤ ∑ c : Col, (U.filter (fun u => good c u)).card := by
    rw [hdouble]
    calc U.card * (24 * 4 ^ (P.card - 4)) = ∑ _u ∈ U, (24 * 4 ^ (P.card - 4)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, (Finset.univ.filter (fun c : Col => good c u)).card :=
          Finset.sum_le_sum hcount_u
  have hCol_card : (Finset.univ : Finset Col).card = 4 ^ P.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hex_c : ∃ c : Col, (3 : ℝ) / 32 * (U.card : ℝ) ≤ ((U.filter (fun u => good c u)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    have hstrict : ∑ c : Col, ((U.filter (fun u => good c u)).card : ℝ) <
        ∑ _c : Col, ((3 : ℝ) / 32 * (U.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
    rw [Finset.sum_const, hCol_card, nsmul_eq_mul] at hstrict
    have hsumR : (U.card : ℝ) * (24 * (4 : ℝ) ^ (P.card - 4)) ≤
        ∑ c : Col, ((U.filter (fun u => good c u)).card : ℝ) := by
      have hR := Nat.cast_le (α := ℝ).mpr hsum_ge
      push_cast at hR
      exact hR
    have hpow : (4 : ℝ) ^ P.card = 256 * (4 : ℝ) ^ (P.card - 4) := by
      have hadd : P.card = (P.card - 4) + 4 := by omega
      conv_lhs => rw [hadd, pow_add]
      norm_num
      ring
    have heq : (4 : ℝ) ^ P.card * ((3 : ℝ) / 32 * (U.card : ℝ)) =
        (U.card : ℝ) * (24 * (4 : ℝ) ^ (P.card - 4)) := by
      rw [hpow]; ring
    push_cast at hstrict
    linarith
  obtain ⟨c, hc⟩ := hex_c
  have hdisj_part : ∀ i j : Fin 4, i ≠ j → Disjoint (part c i) (part c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases (Finset.mem_filter.mp hpi).2 with ⟨h1, hc1⟩
    rcases (Finset.mem_filter.mp hpj).2 with ⟨h2, hc2⟩
    exact hij (hc1.symm.trans hc2)
  refine ⟨part c 0, part c 1, part c 2, part c 3, U.filter (fun u => good c u),
    Finset.filter_subset _ P, Finset.filter_subset _ P, Finset.filter_subset _ P,
    Finset.filter_subset _ P, Finset.filter_subset _ U,
    hdisj_part 0 1 (by decide), hdisj_part 0 2 (by decide), hdisj_part 0 3 (by decide),
    hdisj_part 1 2 (by decide), hdisj_part 1 3 (by decide), hdisj_part 2 3 (by decide),
    hc, ?_⟩
  intro u hu
  have hgu := (Finset.mem_filter.mp hu).2
  exact ⟨hgu 0, hgu 1, hgu 2, hgu 3⟩
