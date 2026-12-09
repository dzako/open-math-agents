import OMAReductions.R_Schanuel_schanuel_conjecture_R1

open IntermediateField

theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R1.H1 := by
  intro h n z hli
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := fun i => hli.ne_zero i
  have hz_inj : Function.Injective z := hli.injective
  have hnorm_pos : ∀ i : Fin n, 0 < ‖z i‖ := fun i => norm_pos_iff.mpr (hz_ne i)
  have hdiff_pos : ∀ i j : Fin n, i ≠ j → 0 < ‖z i - z j‖ := fun i j hij =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => hij (hz_inj heq)))
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧
      (∀ i : Fin n, 1 ≤ (m : ℝ) * ‖z i‖) ∧
      (∀ i j : Fin n, i ≠ j → 1 ≤ (m : ℝ) * ‖z i - z j‖) := by
    let S1 : Finset ℝ := Finset.univ.image (fun i : Fin n => (‖z i‖)⁻¹)
    let S2 : Finset ℝ := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).image
      (fun p => (‖z p.1 - z p.2‖)⁻¹)
    let M : ℝ := (S1 ∪ S2).sup' (by
      refine Finset.Nonempty.mono Finset.subset_union_left ?_
      exact (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩).image _) id
    obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      exact_mod_cast this.le
    refine ⟨m, hm1, ?_, ?_⟩
    · intro i
      have hiM : (‖z i‖)⁻¹ ≤ M := Finset.le_sup' id (Finset.mem_union_left S2 (Finset.mem_image_of_mem (fun k : Fin n => (‖z k‖)⁻¹) (Finset.mem_univ i)))
      have hi_lt : (‖z i‖)⁻¹ ≤ (m : ℝ) := le_trans hiM (le_trans (le_max_left _ _) hm.le)
      have hpos := hnorm_pos i
      calc (1 : ℝ) = (‖z i‖)⁻¹ * ‖z i‖ := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ (m : ℝ) * ‖z i‖ := mul_le_mul_of_nonneg_right hi_lt hpos.le
    · intro i j hij
      have hijM : (‖z i - z j‖)⁻¹ ≤ M := Finset.le_sup' id
        (Finset.mem_union_right S1 (Finset.mem_image_of_mem (fun p : Fin n × Fin n => (‖z p.1 - z p.2‖)⁻¹) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)))
      have hij_lt : (‖z i - z j‖)⁻¹ ≤ (m : ℝ) := le_trans hijM (le_trans (le_max_left _ _) hm.le)
      have hpos := hdiff_pos i j hij
      calc (1 : ℝ) = (‖z i - z j‖)⁻¹ * ‖z i - z j‖ := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ (m : ℝ) * ‖z i - z j‖ := mul_le_mul_of_nonneg_right hij_lt hpos.le
  obtain ⟨m, hm1, hm_norm, hm_diff⟩ := hex_m
  let w : Fin n → ℂ := fun i => (m : ℂ) * z i
  have hm_ne_q : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hw_li : LinearIndependent ℚ w := by
    have hsmul : w = fun i => (Units.mk0 (m : ℚ) hm_ne_q) • z i := by
      ext i
      simp [w, Algebra.smul_def]
    rw [hsmul]
    exact hli.units_smul (fun _ => Units.mk0 (m : ℚ) hm_ne_q)
  have hw_norm : ∀ i : Fin n, 1 ≤ ‖w i‖ := by
    intro i
    simpa [w, norm_mul] using hm_norm i
  have hw_diff : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖ := by
    intro i j hij
    have heq : w i - w j = (m : ℂ) * (z i - z j) := by simp [w, mul_sub]
    rw [heq, norm_mul, Complex.norm_natCast]
    exact hm_diff i j hij
  obtain ⟨t, ht_mem, ht_indep⟩ := h n w hn1 hw_li hw_norm hw_diff
  set L : IntermediateField ℚ ℂ := adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
  have hsub : adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) ≤ L := by
    rw [adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hzi : z i ∈ L := subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
      have hwi : w i = algebraMap ℚ ℂ (m : ℚ) * z i := by simp [w]
      rw [hwi]
      exact L.mul_mem (L.algebraMap_mem (m : ℚ)) hzi
    · have hezi : Complex.exp (z i) ∈ L := subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
      have hewi : (Complex.exp ∘ w) i = (Complex.exp (z i)) ^ m := by
        simp only [Function.comp_apply, w, Complex.exp_nat_mul]
      rw [hewi]
      exact pow_mem hezi m
  let tL : Fin n → L := fun i => ⟨t i, hsub (ht_mem i)⟩
  have htL_indep : AlgebraicIndependent ℚ tL := by
    have hcomp : (L.val ∘ tL) = t := rfl
    rw [← hcomp] at ht_indep
    exact AlgebraicIndependent.of_comp L.val ht_indep
  calc (n : Cardinal) = Cardinal.mk (Fin n) := by simp
    _ ≤ Algebra.trdeg ℚ L := AlgebraicIndependent.cardinalMk_le_trdeg htL_indep
