import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2.H1 := by
  intro n hcard2
  set S : Finset ℕ := n.primeFactors.erase 2
  set A : Finset ℕ := S.filter (fun p => n.factorization p = 1)
  set B : Finset ℕ := S.filter (fun p => n.factorization p ≠ 1)
  have hA_eq : A = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p; simp only [A, S, Finset.mem_filter, Finset.mem_erase]; tauto
  have hAcard : A.card = 2 := hA_eq.symm ▸ hcard2
  have hS_odd_prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hmem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hP : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hp3 : 3 ≤ p := by have := hP.two_le; omega
    have hfac : 1 ≤ n.factorization p := by
      have h0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
    exact ⟨hP, hne2, hp3, hfac⟩
  have hden_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ n.factorization p :=
    Finset.prod_pos fun p hp => by
      have := (hS_odd_prime p hp).1.pos
      positivity
  have hsplit : S = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact (Finset.mem_filter.mp hpB).2 (Finset.mem_filter.mp hpA).2
  let g : ℕ → ℝ := fun p => (1 + 1 / (p : ℝ)) / (1 + 1 / (p : ℝ) ^ 2)
  have hratio_le : (∏ p ∈ S, (1 + (p : ℝ) ^ n.factorization p)) / (∏ p ∈ S, (p : ℝ) ^ n.factorization p) ≤
      (∏ p ∈ A, g p) * (∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)) := by
    rw [← Finset.prod_div_distrib, hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hpA => ?_
      have hpS : p ∈ S := (Finset.mem_filter.mp hpA).1
      have hf1 : n.factorization p = 1 := (Finset.mem_filter.mp hpA).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_odd_prime p hpS).1.pos
      rw [hf1, pow_one]
      dsimp only [g]
      have h1 : (1 + (p : ℝ)) / (p : ℝ) = 1 + 1 / (p : ℝ) := by field_simp [hp_pos.ne']; ring
      rw [h1, div_mul_cancel₀ _ (by positivity)]
    · refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hpB => ?_
      have hpS : p ∈ S := (Finset.mem_filter.mp hpB).1
      have hfne : n.factorization p ≠ 1 := (Finset.mem_filter.mp hpB).2
      have hf1 : 1 ≤ n.factorization p := (hS_odd_prime p hpS).2.2.2
      have hf2 : 2 ≤ n.factorization p := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_odd_prime p hpS).1.pos
      have hpe_ge : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.pow_le_pow_right (hS_odd_prime p hpS).1.pos hf2
      have h1 : (1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p =
          1 + 1 / (p : ℝ) ^ n.factorization p := by field_simp [hp_pos.ne']; ring
      rw [h1]
      have hinv : 1 / (p : ℝ) ^ n.factorization p ≤ 1 / (p : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hpe_ge
      linarith
  have hA_bound : ∏ p ∈ A, g p ≤ 18 / 13 := by
    obtain ⟨p₁, p₂, hne, hAeq⟩ := Finset.card_eq_two.mp hAcard
    have hg3 : ∀ p : ℕ, 3 ≤ p → g p ≤ 6 / 5 := by
      intro p hp
      dsimp only [g]
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 + 1 / (p : ℝ)) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 + (p : ℝ) := by field_simp [hp_pos.ne']
      have h2 : (1 + 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 + 1 := by field_simp [hp_pos.ne']
      have hmul : (1 + 1 / (p : ℝ)) * (p : ℝ) ^ 2 ≤ (6 / 5) * ((1 + 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2) := by
        rw [h1, h2]; nlinarith
      nlinarith [sq_pos_of_pos hp_pos]
    have hg5 : ∀ p : ℕ, 5 ≤ p → g p ≤ 15 / 13 := by
      intro p hp
      dsimp only [g]
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 + 1 / (p : ℝ)) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 + (p : ℝ) := by field_simp [hp_pos.ne']
      have h2 : (1 + 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 + 1 := by field_simp [hp_pos.ne']
      have hmul : (1 + 1 / (p : ℝ)) * (p : ℝ) ^ 2 ≤ (15 / 13) * ((1 + 1 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2) := by
        rw [h1, h2]; nlinarith
      nlinarith [sq_pos_of_pos hp_pos]
    have hp1S : p₁ ∈ S := (Finset.mem_filter.mp (hAeq.symm ▸ Finset.mem_insert_self p₁ {p₂})).1
    have hp2S : p₂ ∈ S := (Finset.mem_filter.mp (hAeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))).1
    have hp1_3 : 3 ≤ p₁ := (hS_odd_prime p₁ hp1S).2.2.1
    have hp2_3 : 3 ≤ p₂ := (hS_odd_prime p₂ hp2S).2.2.1
    have hp1_odd : p₁ % 2 = 1 := Nat.odd_iff.mp ((hS_odd_prime p₁ hp1S).1.odd_of_ne_two (hS_odd_prime p₁ hp1S).2.1)
    have hp2_odd : p₂ % 2 = 1 := Nat.odd_iff.mp ((hS_odd_prime p₂ hp2S).1.odd_of_ne_two (hS_odd_prime p₂ hp2S).2.1)
    rw [hAeq, Finset.prod_pair hne]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp2_5 : 5 ≤ p₂ := by omega
      have h1 := hg3 p₁ hp1_3
      have h2 := hg5 p₂ hp2_5
      have hnn : 0 ≤ g p₂ := by dsimp only [g]; positivity
      nlinarith
    · have hp1_5 : 5 ≤ p₁ := by omega
      have h1 := hg5 p₁ hp1_5
      have h2 := hg3 p₂ hp2_3
      have hnn : 0 ≤ g p₂ := by dsimp only [g]; positivity
      nlinarith
  have hS_bound : ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2) ≤ (52 / 45) * (12 / 11) := by
    set S_small := S.filter (· < 7)
    set S_big := S.filter (fun p => ¬ p < 7)
    have hSsplit : S = S_small ∪ S_big := by
      ext p; simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]; tauto
    have hSdisj : Disjoint S_small S_big := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hSsplit, Finset.prod_union hSdisj]
    have hsmall : ∏ p ∈ S_small, (1 + 1 / (p : ℝ) ^ 2) ≤ 52 / 45 := by
      have hsub : S_small ⊆ ({3, 5} : Finset ℕ) := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hlt := (Finset.mem_filter.mp hp).2
        have h3 := (hS_odd_prime p hpS).2.2.1
        have hodd := Nat.odd_iff.mp ((hS_odd_prime p hpS).1.odd_of_ne_two (hS_odd_prime p hpS).2.1)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hle_35 : ∏ p ∈ S_small, (1 + 1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ ({3, 5} : Finset ℕ), (1 + 1 / (p : ℝ) ^ 2) := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ p ∈ ({3, 5} : Finset ℕ) \ S_small, (1 + 1 / (p : ℝ) ^ 2) :=
          Finset.one_le_prod fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
        have hnn : 0 ≤ ∏ p ∈ S_small, (1 + 1 / (p : ℝ) ^ 2) :=
          Finset.prod_nonneg fun _ _ => by positivity
        nlinarith
      calc ∏ p ∈ S_small, (1 + 1 / (p : ℝ) ^ 2)
          ≤ ∏ p ∈ ({3, 5} : Finset ℕ), (1 + 1 / (p : ℝ) ^ 2) := hle_35
        _ = 52 / 45 := by rw [Finset.prod_pair (by decide)]; push_cast; norm_num
    have hbig : ∏ p ∈ S_big, (1 + 1 / (p : ℝ) ^ 2) ≤ 12 / 11 := by
      have hexp1 : ∏ p ∈ S_big, (1 + 1 / (p : ℝ) ^ 2) ≤ Real.exp (∑ p ∈ S_big, 1 / (p : ℝ) ^ 2) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp (1 / (p : ℝ) ^ 2)]
      set M : ℕ := S_big.sup (fun p => p / 2) + 1
      have hsum_le : ∑ p ∈ S_big, 1 / (p : ℝ) ^ 2 ≤ 1 / 12 := by
        have hinj : Set.InjOn (fun p : ℕ => p / 2) (S_big : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := Nat.odd_iff.mp ((hS_odd_prime p₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).1.odd_of_ne_two
            (hS_odd_prime p₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).2.1)
          have h2 := Nat.odd_iff.mp ((hS_odd_prime p₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).1.odd_of_ne_two
            (hS_odd_prime p₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).2.1)
          dsimp only at heq; omega
        set K : Finset ℕ := S_big.image (fun p : ℕ => p / 2)
        have hstep1 : ∑ p ∈ S_big, 1 / (p : ℝ) ^ 2 ≤
            ∑ k ∈ K, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          have himg_eq : ∑ k ∈ K, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
              ∑ p ∈ S_big, (1 / 4 : ℝ) * (1 / ((p / 2 : ℕ) : ℝ) - 1 / (((p / 2 : ℕ) : ℝ) + 1)) :=
            Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)
          rw [himg_eq]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS := (Finset.mem_filter.mp hp).1
          have hge7 : 7 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
          have hodd := Nat.odd_iff.mp ((hS_odd_prime p hpS).1.odd_of_ne_two (hS_odd_prime p hpS).2.1)
          have hp_eq : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
            have : p = 2 * (p / 2) + 1 := by omega
            exact_mod_cast this
          have hkpos : (0 : ℝ) < ((p / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p / 2 by omega)
          rw [hp_eq]
          have hdiff : (1 / 4 : ℝ) * (1 / ((p / 2 : ℕ) : ℝ) - 1 / (((p / 2 : ℕ) : ℝ) + 1)) =
              1 / (4 * ((p / 2 : ℕ) : ℝ) * (((p / 2 : ℕ) : ℝ) + 1)) := by
            field_simp [hkpos.ne', (show ((p / 2 : ℕ) : ℝ) + 1 ≠ 0 by positivity)]
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have himg_sub : K ⊆ Finset.Ico (3 : ℕ) (max M 3) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          have hge7 : 7 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
          have hleM : p / 2 < M := by
            have := Finset.le_sup (f := fun x => x / 2) hp
            omega
          exact Finset.mem_Ico.mpr ⟨by omega, lt_of_lt_of_le hleM (le_max_left _ _)⟩
        have htele : ∑ k ∈ Finset.Ico (3 : ℕ) (max M 3), (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤ 1 / 12 := by
          rw [← Finset.mul_sum]
          have hsum_t : ∀ N : ℕ, 3 ≤ N →
              ∑ k ∈ Finset.Ico (3 : ℕ) N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / 3 - 1 / (N : ℝ) := by
            intro N hN
            induction N with
            | zero => omega
            | succ N ih =>
              by_cases h3 : N = 2
              · subst h3; simp
              · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
                push_cast; ring
          rw [hsum_t (max M 3) (le_max_right _ _)]
          have : (0 : ℝ) ≤ 1 / ((max M 3 : ℕ) : ℝ) := by positivity
          linarith
        have hstep2 : ∑ k ∈ K, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
            ∑ k ∈ Finset.Ico (3 : ℕ) (max M 3), (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k hk _ => ?_
          have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hkpos (by linarith)
          linarith
        exact le_trans (le_trans hstep1 hstep2) htele
      have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
        have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
        rw [Real.exp_neg] at h1
        have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 11 / 12) h1
        rw [one_div, inv_inv] at h2
        linarith
      exact le_trans hexp1 (le_trans (Real.exp_le_exp.mpr hsum_le) hexp12)
    exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
  have hfinal : (∏ p ∈ S, (1 + (p : ℝ) ^ n.factorization p)) / (∏ p ∈ S, (p : ℝ) ^ n.factorization p) ≤ 15 / 8 := by
    have hprod_le : (∏ p ∈ A, g p) * (∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)) ≤ (18 / 13) * ((52 / 45) * (12 / 11)) :=
      mul_le_mul hA_bound hS_bound (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
    linarith
  have hmul : 8 * (∏ p ∈ S, (1 + (p : ℝ) ^ n.factorization p)) ≤ 15 * (∏ p ∈ S, (p : ℝ) ^ n.factorization p) := by
    have := (div_le_iff₀ hden_pos).mp hfinal
    linarith
  exact_mod_cast hmul
