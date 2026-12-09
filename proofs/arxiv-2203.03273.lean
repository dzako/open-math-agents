import OMAStatements.S_arxiv_2203_03273

open OMA.S_arxiv_2203_03273

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  refine ⟨?_, ?_, ?_⟩
  · by_contra hboth
    push_neg at hboth
    have ha : ∃ a : G, a ∉ Subgroup.closure (E G X) := by
      by_contra hall
      push_neg at hall
      exact hboth.1 (eq_top_iff.mpr fun x _ => hall x)
    have hb : ∃ b : G, b ∉ Subgroup.closure (F G X) := by
      by_contra hall
      push_neg at hall
      exact hboth.2 (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have hEF : ∀ g : G, g ∈ E G X ∨ g ∈ F G X := fun g => by
      by_cases h : ∃ x : X, g • x = x
      · exact Or.inr h
      · push_neg at h; exact Or.inl h
    have haF : a ∈ Subgroup.closure (F G X) := by
      rcases hEF a with hE | hF
      · exact absurd (Subgroup.subset_closure hE) ha
      · exact Subgroup.subset_closure hF
    have hbE : b ∈ Subgroup.closure (E G X) := by
      rcases hEF b with hE | hF
      · exact Subgroup.subset_closure hE
      · exact absurd (Subgroup.subset_closure hF) hb
    rcases hEF (a * b) with hE | hF
    · have habE : a * b ∈ Subgroup.closure (E G X) := Subgroup.subset_closure hE
      have haE : a ∈ Subgroup.closure (E G X) := by
        simpa [mul_inv_cancel_right] using (Subgroup.closure (E G X)).mul_mem habE
          ((Subgroup.closure (E G X)).inv_mem hbE)
      exact ha haE
    · have habF : a * b ∈ Subgroup.closure (F G X) := Subgroup.subset_closure hF
      have hbF : b ∈ Subgroup.closure (F G X) := by
        simpa [inv_mul_cancel_left] using (Subgroup.closure (F G X)).mul_mem
          ((Subgroup.closure (F G X)).inv_mem haF) habF
      exact hb hbF
  · intro g x ⟨f, hf, hgx⟩
    have hfg_fix : f⁻¹ * g ∈ F G X := by
      refine ⟨x, ?_⟩
      rw [mul_smul, hgx, inv_smul_smul]
    have hfg_cl : f⁻¹ * g ∈ Subgroup.closure (F G X) := Subgroup.subset_closure hfg_fix
    simpa [mul_inv_cancel_left] using (Subgroup.closure (F G X)).mul_mem hf hfg_cl
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      let S : Subgroup G := Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)}
      have hgen : ∀ n : ℕ, ∀ g : G, g ∈ F G X → orderOf g = n → g ∈ S := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro g hg hord
          have hn_pos : 0 < n := hord ▸ orderOf_pos g
          by_cases hn1 : n = 1
          · have hg1 : g = 1 := orderOf_eq_one_iff.mp (hord.trans hn1)
            rw [hg1]; exact S.one_mem
          · by_cases hpp : IsPrimePow n
            · exact Subgroup.subset_closure ⟨hg, hord.symm ▸ hpp⟩
            · let p : ℕ := n.minFac
              have hp : Nat.Prime p := Nat.minFac_prime hn1
              have hp_dvd : p ∣ n := Nat.minFac_dvd n
              haveI : Fact (Nat.Prime p) := ⟨hp⟩
              let k : ℕ := padicValNat p n
              have hk_pos : 0 < k := by
                have h1 : p ^ 1 ∣ n := by simpa using hp_dvd
                have hle := (padicValNat_dvd_iff_le hn_pos.ne').mp h1
                exact lt_of_lt_of_le Nat.zero_lt_one hle
              let a : ℕ := p ^ k
              have ha_dvd : a ∣ n := pow_padicValNat_dvd
              obtain ⟨b, hab_eq⟩ : ∃ b, a * b = n := ha_dvd.imp fun b hb => hb.symm
              have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt hk_pos.ne'
              have hb_ne1 : b ≠ 1 := by
                intro hb1
                apply hpp
                rw [← hab_eq, hb1, mul_one]
                exact hp.isPrimePow.pow hk_pos.ne'
              have hb_pos : 0 < b := by
                rcases Nat.eq_zero_or_pos b with rfl | hpos
                · rw [mul_zero] at hab_eq; omega
                · exact hpos
              have hb_gt1 : 1 < b := by omega
              have ha_lt : a < n := by nlinarith
              have hb_lt : b < n := by nlinarith
              have hcop : Nat.Coprime a b := by
                have hp_ndvd_b : ¬ p ∣ b := by
                  intro hpb
                  have hpa1 : p ^ (k + 1) ∣ n := by
                    rw [← hab_eq, pow_succ]
                    exact Nat.mul_dvd_mul_left a hpb
                  have hle := padicValNat_dvd_iff_le hn_pos.ne' |>.mp hpa1
                  omega
                exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_b).pow_left k
              have hpow_F : ∀ m : ℕ, g ^ m ∈ F G X := by
                intro m
                rcases hg with ⟨x, hx⟩
                refine ⟨x, ?_⟩
                clear ih hord
                induction m with
                | zero => simp
                | succ m ihm => rw [pow_succ', mul_smul, ihm, hx]
              have hord_a_le : orderOf (g ^ a) ≤ b := by
                have h1 : (g ^ a) ^ b = 1 := by
                  rw [← pow_mul, hab_eq, ← hord, pow_orderOf_eq_one]
                exact Nat.le_of_dvd hb_pos (orderOf_dvd_of_pow_eq_one h1)
              have hord_b_le : orderOf (g ^ b) ≤ a := by
                have h1 : (g ^ b) ^ a = 1 := by
                  rw [← pow_mul, mul_comm b a, hab_eq, ← hord, pow_orderOf_eq_one]
                exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
              have hga_mem : g ^ a ∈ S :=
                ih (orderOf (g ^ a)) (lt_of_le_of_lt hord_a_le hb_lt) (g ^ a) (hpow_F a) rfl
              have hgb_mem : g ^ b ∈ S :=
                ih (orderOf (g ^ b)) (lt_of_le_of_lt hord_b_le ha_lt) (g ^ b) (hpow_F b) rfl
              have hbez : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
                Nat.gcd_eq_gcd_ab a b
              rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
              have hg_decomp : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
                rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add,
                  ← hbez, zpow_one]
              rw [hg_decomp]
              exact S.mul_mem (S.zpow_mem hga_mem _) (S.zpow_mem hgb_mem _)
      intro g hg
      exact hgen (orderOf g) g hg rfl
    · exact Subgroup.closure_mono (fun _ h => h.1)
