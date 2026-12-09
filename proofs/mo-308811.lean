import OMAStatements.S_mo_308811
import Mathlib

open OMA.S_mo_308811 MeasureTheory Set

private def goodSet : Finset (ZMod 20) := {8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 0, 1}

private def blockN (ω : ZMod 20) : ℕ :=
  if ω ∈ ({17, 18, 19, 0, 1} : Finset (ZMod 20)) then 1
  else if ω ∈ ({14, 15, 16} : Finset (ZMod 20)) then 2
  else 3

private lemma goodSet_card : goodSet.card = 13 := by decide

private lemma blockN_pos (ω : ZMod 20) : 1 ≤ blockN ω := by
  unfold blockN; split_ifs <;> omega

private lemma goodSet_count :
    ∀ ω ∈ goodSet,
      2 ^ blockN ω ≤
        2 * ((Finset.Ico (2 ^ blockN ω) (2 * 2 ^ blockN ω)).filter
          (fun i : ℕ => (ω + (i : ZMod 20)).val < 4)).card := by
  decide

private lemma shift_iter (i : ℕ) (ω : ZMod 20) :
    (fun x : ZMod 20 => x + 1)^[i] ω = ω + (i : ZMod 20) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_assoc]

private lemma mem_supp_of_val_lt_4 (ω : ZMod 20) (h : ω.val < 4) :
    ω ∈ ({0, 1, 2, 3} : Finset (ZMod 20)) := by
  revert ω h
  decide

private lemma not_MET (e : ℕ) : ¬ MET e := by
  intro hMET
  let _m : MeasurableSpace (ZMod 20) := ⊤
  have _hd : DiscreteMeasurableSpace (ZMod 20) := ⟨fun _ => trivial⟩
  let μ : Measure (ZMod 20) := (20 : ENNReal)⁻¹ • Measure.count
  have hμ_apply : ∀ s : Finset (ZMod 20), μ (s : Set (ZMod 20)) = (s.card : ENNReal) / 20 := by
    intro s
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset,
      div_eq_mul_inv, mul_comm]
  have _hp : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have := hμ_apply Finset.univ
    rw [Finset.coe_univ, Finset.card_univ, ZMod.card] at this
    rw [this]
    simpa using ENNReal.div_self (a := (20 : ENNReal)) (by norm_num) (by norm_num)
  let T : ZMod 20 → ZMod 20 := fun x => x + 1
  have hT_meas : Measurable T := measurable_of_finite T
  have hT_mp : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩
    ext s _
    rw [Measure.map_apply hT_meas (MeasurableSet.of_discrete)]
    let sF : Finset (ZMod 20) := s.toFinite.toFinset
    have hs : s = (sF : Set (ZMod 20)) := by simp [sF]
    have hpre : T ⁻¹' s = ((sF.image (fun x => x - 1)) : Set (ZMod 20)) := by
      ext x
      simp only [mem_preimage, Finset.coe_image, mem_image, T]
      constructor
      · intro hx
        exact ⟨x + 1, (Set.Finite.mem_toFinset _).mpr hx, by ring⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ s := (Set.Finite.mem_toFinset _).mp hy
        simpa using hy'
    rw [hpre, hμ_apply, Finset.card_image_of_injective _ (fun a b h => by linear_combination h)]
    calc (sF.card : ENNReal) / 20 = μ (sF : Set (ZMod 20)) := (hμ_apply sF).symm
      _ = μ s := by rw [← hs]
  let f : ZMod 20 → ℝ := fun x => if x.val < 4 then 1 else 0
  have hf_int : Integrable f μ := Integrable.of_finite
  have hineq := hMET (ZMod 20) μ T hT_mp 1 le_rfl f hf_int (49 / 100) (by norm_num)
  have hgood_sub : (goodSet : Set (ZMod 20)) ⊆
      {ω | ENNReal.ofReal (49 / 100) < maxFun e 1 T f ω} := by
    intro ω hω
    have hω' : ω ∈ goodSet := hω
    set n := blockN ω
    have hn : 1 ≤ n := blockN_pos ω
    have hcnt := goodSet_count ω hω'
    have hsum_ge :
        (((Finset.Ico (2 ^ n) (2 * 2 ^ n)).filter (fun i : ℕ => (ω + (i : ZMod 20)).val < 4)).card : ℝ) ≤
        ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f (T^[i] ω) := by
      have h1 : (((Finset.Ico (2 ^ n) (2 * 2 ^ n)).filter
            (fun i : ℕ => (ω + (i : ZMod 20)).val < 4)).card : ℝ) =
          ∑ i ∈ Finset.Ico (2 ^ n) (2 * 2 ^ n), f (T^[i] ω) := by
        simp_rw [T, shift_iter, f]
        rw [Finset.sum_boole]
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i _ _
        dsimp only [f]
        split_ifs <;> norm_num
    have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f (T^[i] ω) :=
      Finset.sum_nonneg fun i _ => by dsimp only [f]; split_ifs <;> norm_num
    have havg : (49 / 100 : ℝ) <
        |∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f (T^[i] ω)| / (2 ^ n : ℝ) := by
      rw [abs_of_nonneg hnonneg]
      have hcnt_r : (2 ^ n : ℝ) ≤
          2 * (((Finset.Ico (2 ^ n) (2 * 2 ^ n)).filter
            (fun i : ℕ => (ω + (i : ZMod 20)).val < 4)).card : ℝ) := by
        exact_mod_cast hcnt
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      rw [lt_div_iff₀ hpos]
      linarith
    have hle_sup : ENNReal.ofReal
        (|∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f (T^[i] ω)| / (2 ^ n : ℝ)) ≤
        maxFun e 1 T f ω := by
      unfold maxFun
      exact le_iSup_of_le n (le_iSup_of_le hn le_rfl)
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr havg) hle_sup
  have hlhs : (13 : ENNReal) / 20 ≤ μ {ω | ENNReal.ofReal (49 / 100) < maxFun e 1 T f ω} := by
    calc (13 : ENNReal) / 20 = ((goodSet.card : ENNReal) / 20) := by rw [goodSet_card]; norm_num
      _ = μ (goodSet : Set (ZMod 20)) := (hμ_apply goodSet).symm
      _ ≤ μ {ω | ENNReal.ofReal (49 / 100) < maxFun e 1 T f ω} := measure_mono hgood_sub
  have hrhs : ∫⁻ u in Ioi (1 : ℝ), μ {ω | (49 / 100 : ℝ) * u / 2 < |f ω|} ≤
      (4 : ENNReal) / 20 * ENNReal.ofReal (151 / 49) := by
    let supp : Finset (ZMod 20) := {0, 1, 2, 3}
    have hsupp_card : supp.card = 4 := by decide
    have hpt : ∀ u ∈ Ioi (1 : ℝ),
        μ {ω | (49 / 100 : ℝ) * u / 2 < |f ω|} ≤
          (Ioo (1 : ℝ) (200 / 49)).indicator (fun _ => (4 : ENNReal) / 20) u := by
      intro u hu
      by_cases hlt : u < 200 / 49
      · have hmem : u ∈ Ioo (1 : ℝ) (200 / 49) := ⟨hu, hlt⟩
        rw [Set.indicator_of_mem hmem]
        have hsub : {ω : ZMod 20 | (49 / 100 : ℝ) * u / 2 < |f ω|} ⊆ (supp : Set (ZMod 20)) := by
          intro ω hω
          simp only [mem_ofPred_eq] at hω
          have hval : ω.val < 4 := by
            by_contra hge
            have : f ω = 0 := if_neg hge
            rw [this, abs_zero] at hω
            have hu1 : (1 : ℝ) < u := hu
            linarith
          exact mem_supp_of_val_lt_4 ω hval
        calc μ {ω | (49 / 100 : ℝ) * u / 2 < |f ω|}
            ≤ μ (supp : Set (ZMod 20)) := measure_mono hsub
          _ = (4 : ENNReal) / 20 := by rw [hμ_apply supp, hsupp_card]; norm_num
      · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
        have hempty : {ω : ZMod 20 | (49 / 100 : ℝ) * u / 2 < |f ω|} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          have hfle : |f ω| ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
          have hge : 200 / 49 ≤ u := le_of_not_gt hlt
          linarith
        rw [hempty, measure_empty]
    calc ∫⁻ u in Ioi (1 : ℝ), μ {ω | (49 / 100 : ℝ) * u / 2 < |f ω|}
        ≤ ∫⁻ u in Ioi (1 : ℝ),
            (Ioo (1 : ℝ) (200 / 49)).indicator (fun _ => (4 : ENNReal) / 20) u :=
          setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt)
      _ ≤ ∫⁻ u, (Ioo (1 : ℝ) (200 / 49)).indicator (fun _ => (4 : ENNReal) / 20) u :=
          setLIntegral_le_lintegral _ _
      _ = (4 : ENNReal) / 20 * volume (Ioo (1 : ℝ) (200 / 49)) := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      _ = (4 : ENNReal) / 20 * ENNReal.ofReal (151 / 49) := by
          rw [Real.volume_Ioo]
          congr 2
          norm_num
  have hcomb : (13 : ENNReal) / 20 ≤ (4 : ENNReal) / 20 * ENNReal.ofReal (151 / 49) :=
    le_trans hlhs (le_trans hineq hrhs)
  have hreal : (13 / 20 : ℝ) ≤ (4 / 20 : ℝ) * (151 / 49 : ℝ) := by
    have h1 : ENNReal.ofReal (13 / 20 : ℝ) = (13 : ENNReal) / 20 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h2 : ENNReal.ofReal ((4 / 20 : ℝ) * (151 / 49 : ℝ)) =
        (4 : ENNReal) / 20 * ENNReal.ofReal (151 / 49) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [← h1, ← h2] at hcomb
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcomb
  norm_num at hreal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h1 | h0)
  · exact not_MET 1 h1
  · exact not_MET 0 h0
