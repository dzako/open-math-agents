import OMAStatements.S_mo_447606

namespace OMA.S_mo_447606.Proof

open MeasureTheory Set Filter Topology
open scoped ENNReal

private structure DiscreteReal where
  val : ℝ

private instance : TopologicalSpace DiscreteReal := ⊥

private instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

private instance : MeasurableSpace DiscreteReal := ⊤

private instance : DiscreteMeasurableSpace DiscreteReal := ⟨fun _ => trivial⟩

private instance : BorelSpace DiscreteReal where
  measurable_eq := by
    apply le_antisymm
    · intro s _
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
    · exact MeasurableSpace.generateFrom_le fun s _ => trivial

private instance : BorelSpace (DiscreteReal × ℝ) where
  measurable_eq := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [← measurable_iff_comap_le]
        have hcont : Continuous (Prod.fst : DiscreteReal × ℝ → DiscreteReal) := continuous_fst
        have hmeas : @Measurable (DiscreteReal × ℝ) DiscreteReal (borel (DiscreteReal × ℝ))
            (borel DiscreteReal) Prod.fst := hcont.borel_measurable
        rw [BorelSpace.measurable_eq (α := DiscreteReal)]
        exact hmeas
      · rw [← measurable_iff_comap_le]
        have hcont : Continuous (Prod.snd : DiscreteReal × ℝ → ℝ) := continuous_snd
        have hmeas : @Measurable (DiscreteReal × ℝ) ℝ (borel (DiscreteReal × ℝ))
            (borel ℝ) Prod.snd := hcont.borel_measurable
        simpa [BorelSpace.measurable_eq] using hmeas
    · refine MeasurableSpace.generateFrom_le fun U hU => ?_
      let B : Set (Set ℝ) := TopologicalSpace.countableBasis ℝ
      have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis ℝ
      have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
        TopologicalSpace.isBasis_countableBasis ℝ
      have hU_eq : U = ⋃ b ∈ B, {x : DiscreteReal | b ⊆ Prod.mk x ⁻¹' U} ×ˢ b := by
        ext ⟨x, y⟩
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
        constructor
        · intro hxy
          have hslice_open : IsOpen (Prod.mk x ⁻¹' U) :=
            hU.preimage (continuous_const.prodMk continuous_id)
          obtain ⟨b, hbB, hyb, hbsub⟩ := hB_basis.isOpen_iff.mp hslice_open y hxy
          exact ⟨b, hbB, hbsub, hyb⟩
        · rintro ⟨b, _, hbsub, hyb⟩
          exact hbsub hyb
      rw [hU_eq]
      refine MeasurableSet.biUnion hB_cnt fun b hb => ?_
      have hb_open : IsOpen b := hB_basis.isOpen hb
      exact MeasurableSet.prod trivial hb_open.measurableSet

private lemma count_regular : (Measure.count : Measure DiscreteReal).Regular := by
  refine
    { lt_top_of_isCompact := fun K hK => by
        have hfin : K.Finite := hK.finite_of_discrete
        rw [Measure.count_apply_finite K hfin]
        exact ENNReal.natCast_lt_top _
      outerRegular := fun A _ r hr => by
        exact ⟨A, subset_rfl, isOpen_discrete A, hr⟩
      innerRegular := fun U _ r hr => by
        by_cases hfin : U.Finite
        · exact ⟨U, subset_rfl, hfin.isCompact, hr⟩
        · have hinf : U.Infinite := hfin
          have htop : Measure.count U = ⊤ := Measure.count_apply_infinite hinf
          obtain ⟨n, hn⟩ : ∃ n : ℕ, r < (n : ℝ≥0∞) := by
            rcases lt_top_iff_ne_top.mp (htop ▸ hr) with hne
            obtain ⟨n, hn⟩ := exists_nat_gt (max r.toReal 0)
            refine ⟨n, ?_⟩
            rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right _ _) hn)).mpr
              (lt_of_le_of_lt (le_max_left _ _) hn)
          obtain ⟨F, hFU, hFcard⟩ := hinf.exists_subset_card_eq n
          refine ⟨(F : Set DiscreteReal), hFU, F.finite_toSet.isCompact, ?_⟩
          rw [Measure.count_apply_finset, hFcard]
          exact hn }

private def diag : Set (DiscreteReal × ℝ) := {p | p.1.val = p.2}

private lemma measurableSet_diag : MeasurableSet diag := by
  have hclosed : IsClosed diag :=
    isClosed_eq (continuous_of_discreteTopology.comp continuous_fst) continuous_snd
  exact hclosed.measurableSet

private lemma prod_diag_eq_zero :
    ((Measure.count : Measure DiscreteReal).prod (volume : Measure ℝ)) diag = 0 := by
  rw [Measure.prod_apply measurableSet_diag]
  have hslice : ∀ x : DiscreteReal, (volume : Measure ℝ) (Prod.mk x ⁻¹' diag) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' diag = {x.val} := by
      ext y
      simp [diag, eq_comm]
    rw [hset]
    exact Real.volume_singleton
  simp_rw [hslice]
  simp

private lemma one_le_prod_open_superset {U : Set (DiscreteReal × ℝ)}
    (hU : IsOpen U) (hsub : diag ⊆ U) :
    1 ≤ ((Measure.count : Measure DiscreteReal).prod (volume : Measure ℝ)) U := by
  rw [Measure.prod_apply hU.measurableSet, lintegral_count]
  have hpos : ∀ x : DiscreteReal, 0 < (volume : Measure ℝ) (Prod.mk x ⁻¹' U) := by
    intro x
    have hopen : IsOpen (Prod.mk x ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
    have hmem : x.val ∈ Prod.mk x ⁻¹' U := hsub (by simp [diag])
    exact hopen.measure_pos volume ⟨x.val, hmem⟩
  let S : ℕ → Set ℝ := fun n =>
    {r : ℝ | (1 : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) ≤ (volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U)}
  have hcover : (⋃ n : ℕ, S n) = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    have h := hpos ⟨r⟩
    by_cases htop : (volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U) = ⊤
    · exact ⟨0, by rw [htop]; exact le_top⟩
    · have hreal_pos : 0 < ((volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U)).toReal :=
        ENNReal.toReal_pos h.ne' htop
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U)).toReal)
      refine ⟨n, ?_⟩
      have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U)).toReal := by
        have hlt : 1 / ((volume : Measure ℝ) (Prod.mk ⟨r⟩ ⁻¹' U)).toReal < (n + 1 : ℕ) := by
          push_cast; linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
        have h2 := (div_lt_iff₀ hreal_pos).mp hlt
        linarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_toReal htop, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast] at h2
      exact h2
  have hex_inf : ∃ n : ℕ, (S n).Infinite := by
    by_contra h
    push Not at h
    have hcnt : (⋃ n : ℕ, S n).Countable := Set.countable_iUnion fun n => (h n).countable
    rw [hcover, Set.countable_univ_iff] at hcnt
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hcnt
  obtain ⟨n, hSn_inf⟩ := hex_inf
  obtain ⟨F, hFsub, hFcard⟩ := hSn_inf.exists_subset_card_eq (n + 1)
  let F' : Finset DiscreteReal := F.map ⟨DiscreteReal.mk, fun _ _ hab => DiscreteReal.mk.inj hab⟩
  have hF'_card : F'.card = n + 1 := by
    rw [Finset.card_map, hFcard]
  have hle_tsum : ∑ x ∈ F', (volume : Measure ℝ) (Prod.mk x ⁻¹' U) ≤
      ∑' x : DiscreteReal, (volume : Measure ℝ) (Prod.mk x ⁻¹' U) :=
    ENNReal.sum_le_tsum F'
  have hsum_ge : (1 : ℝ≥0∞) ≤ ∑ x ∈ F', (volume : Measure ℝ) (Prod.mk x ⁻¹' U) := by
    have h1 : ∑ _x ∈ F', ((1 : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) ≤
        ∑ x ∈ F', (volume : Measure ℝ) (Prod.mk x ⁻¹' U) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rcases Finset.mem_map.mp hx with ⟨r, hrF, rfl⟩
      exact hFsub hrF
    rw [Finset.sum_const, hF'_card, nsmul_eq_mul] at h1
    have hmul : ((n + 1 : ℕ) : ℝ≥0∞) * (1 / ((n + 1 : ℕ) : ℝ≥0∞)) = 1 := by
      rw [mul_one_div, ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)]
    rwa [hmul] at h1
  exact hsum_ge.trans hle_tsum

end OMA.S_mo_447606.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro hmain
  have houter := hmain OMA.S_mo_447606.Proof.DiscreteReal ℝ
    (MeasureTheory.Measure.count) (MeasureTheory.volume)
    OMA.S_mo_447606.Proof.count_regular inferInstance
  have hzero := OMA.S_mo_447606.Proof.prod_diag_eq_zero
  obtain ⟨U, hsub, hUopen, hUlt⟩ := houter.outerRegular
    OMA.S_mo_447606.Proof.measurableSet_diag (1 : ENNReal) (by rw [hzero]; exact zero_lt_one)
  have hge := OMA.S_mo_447606.Proof.one_le_prod_open_superset hUopen hsub
  exact not_lt_of_ge hge hUlt
