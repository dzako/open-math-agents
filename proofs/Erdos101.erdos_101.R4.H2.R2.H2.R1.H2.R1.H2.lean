import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1.H2 := by
  intro S h5 P hP_irr hP_deg A hA
  set Z : Finset ℝ² := S.filter (fun p => eval (fun i => p i) P = 0)
  have hlin : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ p : ℝ², eval (fun i => p i) P = a * p 0 + b * p 1 + c := by
    let a : ℝ := coeff (Finsupp.single 0 1) P
    let b : ℝ := coeff (Finsupp.single 1 1) P
    let c : ℝ := coeff 0 P
    have heval : ∀ p : ℝ², eval (fun i => p i) P = a * p 0 + b * p 1 + c := by
      intro p
      rw [eval_eq']
      have hsub : P.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
        intro d hd
        have hsum : d.sum (fun _ k => k) ≤ 1 := le_trans (le_totalDegree hd) hP_deg
        have htot : d 0 + d 1 ≤ 1 := by
          have : d.sum (fun _ k => k) = d 0 + d 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : d 0 = 0
        · by_cases h1 : d 1 = 0
          · left; ext i; match i with | 0 => exact h0 | 1 => exact h1
          · right; right; ext i
            match i with
            | 0 => simp [h0]
            | 1 => simp; omega
        · right; left; ext i
          match i with
          | 0 => simp; omega
          | 1 => simp; omega
      rw [Finset.sum_subset hsub (fun d _ hd => by
        rw [notMem_support_iff.mp hd, zero_mul])]
      have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      have hne12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      simp only [Fin.prod_univ_two, Finsupp.zero_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, pow_one, mul_one, one_mul, a, b, c]
      ring
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      have hP_const : P = C c := by
        apply MvPolynomial.ext
        intro d
        by_cases hd : d ∈ P.support
        · have hsum : d.sum (fun _ k => k) ≤ 1 := le_trans (le_totalDegree hd) hP_deg
          have htot : d 0 + d 1 ≤ 1 := by
            have : d.sum (fun _ k => k) = d 0 + d 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
            omega
          by_cases h0 : d 0 = 0
          · by_cases h1 : d 1 = 0
            · have hd0 : d = 0 := by ext i; match i with | 0 => exact h0 | 1 => exact h1
              subst hd0; simp [c]
            · have hd1 : d = Finsupp.single 1 1 := by
                ext i; match i with | 0 => simp [h0] | 1 => simp; omega
              subst hd1
              have : coeff (Finsupp.single 1 1) P = 0 := hboth.2
              exact absurd this (mem_support_iff.mp hd)
          · have hd0 : d = Finsupp.single 0 1 := by
              ext i; match i with | 0 => simp; omega | 1 => simp; omega
            subst hd0
            have : coeff (Finsupp.single 0 1) P = 0 := hboth.1
            exact absurd this (mem_support_iff.mp hd)
        · rw [notMem_support_iff.mp hd]
          by_cases hd0 : d = 0
          · subst hd0; simp [c, notMem_support_iff.mp hd]
          · simp [coeff_C, Ne.symm hd0]
      rw [hP_const] at hP_irr
      by_cases hc : c = 0
      · rw [hc] at hP_irr; simp at hP_irr
      · exact hP_irr.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map C)
    exact ⟨a, b, c, hab, heval⟩
  obtain ⟨a, b, c, hab, heval⟩ := hlin
  have hZ_col : Collinear ℝ (Z : Set ℝ²) := by
    by_cases hZ_empty : Z.card ≤ 1
    · rcases Z.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
      · rw [h, Finset.coe_empty]; exact collinear_empty ℝ ℝ²
      · exact (collinear_singleton ℝ p₀).subset (fun x hx =>
          Set.mem_singleton_iff.mpr (Finset.card_le_one.mp hZ_empty x (Finset.mem_coe.mp hx) p₀ hp₀))
    · have h1lt : 1 < Z.card := by omega
      obtain ⟨p₀, hp₀, p₁, hp₁, hne⟩ := Finset.one_lt_card.mp h1lt
      rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp₀)]
      refine ⟨p₁ -ᵥ p₀, fun q hq => ?_⟩
      have hq' : q ∈ Z := Finset.mem_coe.mp hq
      have hp0_eq : a * p₀ 0 + b * p₀ 1 + c = 0 := by
        rw [← heval p₀]; exact (Finset.mem_filter.mp hp₀).2
      have hp1_eq : a * p₁ 0 + b * p₁ 1 + c = 0 := by
        rw [← heval p₁]; exact (Finset.mem_filter.mp hp₁).2
      have hq_eq : a * q 0 + b * q 1 + c = 0 := by
        rw [← heval q]; exact (Finset.mem_filter.mp hq').2
      have hdet : (p₁ 0 - p₀ 0) * (q 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (q 0 - p₀ 0) = 0 := by
        rcases hab with ha | hb
        · apply mul_left_cancel₀ ha; linear_combination (q 1 - p₀ 1) * (hp1_eq - hp0_eq) - (p₁ 1 - p₀ 1) * (hq_eq - hp0_eq)
        · apply mul_left_cancel₀ hb; linear_combination (p₁ 0 - p₀ 0) * (hq_eq - hp0_eq) - (q 0 - p₀ 0) * (hp1_eq - hp0_eq)
      have hdiff_ne : p₁ 0 - p₀ 0 ≠ 0 ∨ p₁ 1 - p₀ 1 ≠ 0 := by
        by_contra hboth; push_neg at hboth
        apply hne; ext i; match i with | 0 => linarith [hboth.1] | 1 => linarith [hboth.2]
      rcases hdiff_ne with h0 | h1
      · refine ⟨(q 0 - p₀ 0) / (p₁ 0 - p₀ 0), ?_⟩
        ext i; match i with
        | 0 => simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [h0]; ring
        | 1 => simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [h0]; nlinarith [hdet]
      · refine ⟨(q 1 - p₀ 1) / (p₁ 1 - p₀ 1), ?_⟩
        ext i; match i with
        | 0 => simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [h1]; nlinarith [hdet]
        | 1 => simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [h1]; ring
  have hZ_le4 : Z.card ≤ 4 := by
    by_contra hgt
    push_neg at hgt
    obtain ⟨T, hTZ, hT5⟩ := Finset.exists_subset_card_eq (show 5 ≤ Z.card by omega)
    exact h5 (T : Set ℝ²) (Finset.coe_subset.mpr (hTZ.trans (Finset.filter_subset _ _)))
      (Finset.finite_toSet T) (by rw [Set.ncard_coe_finset]; exact hT5)
      (hZ_col.subset (Finset.coe_subset.mpr hTZ))
  have hA_sub : A ⊆ (Z ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨p, hpS, q, hqS, _, hpP, rfl⟩ := hA L hL
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpP⟩, hqS⟩, rfl⟩
  calc A.card ≤ ((Z ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_le_card hA_sub
    _ ≤ (Z ×ˢ S).card := Finset.card_image_le
    _ = Z.card * S.card := Finset.card_product _ _
    _ ≤ 4 * S.card := Nat.mul_le_mul_right _ hZ_le4
