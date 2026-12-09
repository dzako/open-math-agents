import OMAStatements.S_mo_102080

/-!
# Haar averaging makes a compact group action on a convex body isometric (proof of OMA.S_mo_102080.main)
-/

namespace OMA.Proof_mo_102080

open MeasureTheory Filter
open scoped Topology ENNReal

private lemma stronglyMeasurable_of_continuous_compact
    {G H : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] {f : G → H} (hf : Continuous f) :
    StronglyMeasurable f := by
  classical
  by_cases hG : Nonempty G
  · have hstep : ∀ n : ℕ, ∃ s : G → H, StronglyMeasurable s ∧ ∀ x : G, ‖s x - f x‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      let r : ℝ := 1 / ((n : ℝ) + 1)
      have hr : 0 < r := by positivity
      have hcov : (Set.univ : Set G) ⊆ ⋃ x : G, f ⁻¹' Metric.ball (f x) r := by
        intro x _
        exact Set.mem_iUnion.2 ⟨x, by simp [hr]⟩
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : G => f ⁻¹' Metric.ball (f x) r)
        (fun x => (Metric.isOpen_ball).preimage hf) hcov
      let pts : Fin t.card → G := fun i => (t.equivFin.symm i).1
      have hpts_cov : ∀ y : G, ∃ i : Fin t.card, f y ∈ Metric.ball (f (pts i)) r := by
        intro y
        have hy := ht (Set.mem_univ y)
        simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop] at hy
        obtain ⟨x, hx_mem, hy_ball⟩ := hy
        refine ⟨t.equivFin ⟨x, hx_mem⟩, ?_⟩
        simpa [pts] using hy_ball
      let sets : Fin t.card → Set G := fun i => f ⁻¹' Metric.ball (f (pts i)) r
      have hsets_meas : ∀ i, MeasurableSet (sets i) := fun i =>
        ((Metric.isOpen_ball).preimage hf).measurableSet
      let idx : G → Fin t.card := fun y =>
        Finset.min' (Finset.univ.filter fun i => y ∈ sets i) (by
          obtain ⟨i, hi⟩ := hpts_cov y
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
      have hidx_mem : ∀ y, y ∈ sets (idx y) := fun y =>
        (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun i => y ∈ sets i) _)).2
      have hidx_meas : ∀ i : Fin t.card, MeasurableSet {y : G | idx y = i} := by
        intro i
        have heq : {y : G | idx y = i} =
            sets i ∩ ⋂ j : Fin t.card, if j < i then (sets j)ᶜ else Set.univ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          constructor
          · intro hy
            refine ⟨hy ▸ hidx_mem y, fun j => ?_⟩
            split_ifs with hji
            · intro hj
              have hle := Finset.min'_le (Finset.univ.filter fun k => y ∈ sets k) j
                (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
              change idx y ≤ j at hle
              rw [hy] at hle
              exact (not_le_of_gt hji) hle
            · trivial
          · rintro ⟨hi, hj⟩
            apply le_antisymm
            · exact Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
            · by_contra hlt
              rw [not_le] at hlt
              have hhj := hj (idx y)
              simp only [hlt, ↓reduceIte] at hhj
              exact hhj (hidx_mem y)
        rw [heq]
        refine (hsets_meas i).inter (MeasurableSet.iInter fun j => ?_)
        split_ifs
        · exact (hsets_meas j).compl
        · exact MeasurableSet.univ
      let s : G → H := ∑ i : Fin t.card, Set.indicator {z : G | idx z = i} (fun _ => f (pts i))
      refine ⟨s, ?_, ?_⟩
      · exact Finset.stronglyMeasurable_sum Finset.univ fun i _ =>
          stronglyMeasurable_const.indicator (hidx_meas i)
      · intro y
        have hval : s y = f (pts (idx y)) := by
          dsimp [s]
          rw [Finset.sum_apply, Finset.sum_eq_single (idx y)]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · intro h
            exact (h (Finset.mem_univ _)).elim
        rw [hval]
        have hy_ball : f y ∈ Metric.ball (f (pts (idx y))) r := hidx_mem y
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball
        exact hy_ball.le
    choose s hs_sm hs_bound using hstep
    refine stronglyMeasurable_of_tendsto atTop hs_sm (tendsto_pi_nhds.2 fun x => ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hs_bound n x) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hf0 : f = fun _ => 0 := funext fun x => (hG ⟨x⟩).elim
    rw [hf0]
    exact stronglyMeasurable_const

lemma main_proof : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB_conv hB_comp _ _ hAff
  let μ : Measure G := Measure.haar
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hB_comp.isBounded.subset_closedBall (0 : H)
  have hB_bound : ∀ b : B, ‖(b : H)‖ ≤ M := by
    intro b
    have hb := hM b.2
    simpa [Metric.mem_closedBall, dist_zero_right] using hb
  let Φ : B → G → H := fun x h => ((h⁻¹ • x : B) : H)
  have hΦ_cont : ∀ x : B, Continuous (Φ x) := fun x =>
    continuous_subtype_val.comp (continuous_inv.smul continuous_const)
  have hΦ_memLp : ∀ x : B, MemLp (Φ x) 2 μ := by
    intro x
    refine MemLp.of_bound (stronglyMeasurable_of_continuous_compact (hΦ_cont x)).aestronglyMeasurable M ?_
    exact Eventually.of_forall fun h => hB_bound _
  let e : B → Lp H 2 μ := fun x => (hΦ_memLp x).toLp (Φ x)
  have he_cont : Continuous e := by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hG : Nonempty G
    · let M_vol : ℝ := (μ Set.univ).toReal + 1
      have hM_vol_pos : 0 < M_vol := by positivity
      let η : ℝ := ε / (2 * Real.sqrt M_vol)
      have hη_pos : 0 < η := by positivity
      have h_cover : ∀ h : G, ∃ (U : Set G) (δh : ℝ),
          IsOpen U ∧ h ∈ U ∧ 0 < δh ∧
            ∀ k ∈ U, ∀ y : B, dist y x < δh → ‖Φ y k - Φ x k‖ ≤ η := by
        intro h
        have hcont_act : Continuous (fun p : G × B => ((p.1⁻¹ • p.2 : B) : H)) :=
          continuous_subtype_val.comp (continuous_fst.inv.smul continuous_snd)
        have hmem : (fun p : G × B => ((p.1⁻¹ • p.2 : B) : H)) ⁻¹'
            Metric.ball (Φ x h) (η / 2) ∈ 𝓝 (h, x) :=
          hcont_act.continuousAt (Metric.ball_mem_nhds _ (by positivity))
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
        obtain ⟨U0, hU0, V0, hV0, hUV⟩ := hmem
        obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.1 hU0
        obtain ⟨δh, hδh_pos, hδh_sub⟩ := Metric.mem_nhds_iff.1 hV0
        refine ⟨U, δh, hU_open, hU_mem, hδh_pos, fun k hk y hy => ?_⟩
        have d1 : dist (Φ y k) (Φ x h) < η / 2 := hUV (Set.mk_mem_prod (hU_sub hk) (hδh_sub hy))
        have d2 : dist (Φ x k) (Φ x h) < η / 2 :=
          hUV (Set.mk_mem_prod (hU_sub hk) (hδh_sub (by simpa using hδh_pos)))
        rw [← dist_eq_norm]
        exact (dist_triangle_right (Φ y k) (Φ x k) (Φ x h)).trans_lt (by linarith) |>.le
      choose U δh hU_open hU_mem hδh_pos hU_bound using h_cover
      have hcov : (Set.univ : Set G) ⊆ ⋃ h : G, U h := fun h _ => Set.mem_iUnion.2 ⟨h, hU_mem h⟩
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
      have ht_ne : t.Nonempty := by
        obtain ⟨h0⟩ := hG
        have := ht (Set.mem_univ h0)
        simp only [Set.mem_iUnion, exists_prop] at this
        obtain ⟨h, hh, _⟩ := this
        exact ⟨h, hh⟩
      let δ : ℝ := t.inf' ht_ne δh
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).2 fun h _ => hδh_pos h
      refine ⟨δ, hδ_pos, fun y hy => ?_⟩
      have hpt : ∀ k : G, ‖(Φ y - Φ x) k‖ ≤ η := by
        intro k
        have hk := ht (Set.mem_univ k)
        simp only [Set.mem_iUnion, exists_prop] at hk
        obtain ⟨h, hh, hkU⟩ := hk
        have hyd : dist y x < δh h := lt_of_lt_of_le hy (Finset.inf'_le δh hh)
        exact hU_bound h k hkU y hyd
      have hsub_eq : e y - e x = ((hΦ_memLp y).sub (hΦ_memLp x)).toLp (Φ y - Φ x) := by
        rw [MemLp.toLp_sub]
      rw [dist_eq_norm, hsub_eq, Lp.norm_toLp]
      have hlint : ∫⁻ k : G, ‖(Φ y - Φ x) k‖ₑ ^ (2 : ℝ) ∂μ ≤
          (ENNReal.ofReal η) ^ (2 : ℝ) * μ Set.univ := by
        calc
          ∫⁻ k : G, ‖(Φ y - Φ x) k‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∫⁻ _ : G, (ENNReal.ofReal η) ^ (2 : ℝ) ∂μ := by
              refine lintegral_mono fun k => ?_
              refine ENNReal.rpow_le_rpow ?_ (by norm_num)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hpt k)
          _ = (ENNReal.ofReal η) ^ (2 : ℝ) * μ Set.univ := by
              rw [lintegral_const]
      have heLp : eLpNorm (Φ y - Φ x) 2 μ ≤
          ENNReal.ofReal η * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [hp2]
        calc
          (∫⁻ k : G, ‖(Φ y - Φ x) k‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
            ≤ ((ENNReal.ofReal η) ^ (2 : ℝ) * μ Set.univ) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow hlint (by norm_num)
          _ = ((ENNReal.ofReal η) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ)) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
          _ = ENNReal.ofReal η * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
              rw [← ENNReal.rpow_mul]
              norm_num
      have htop : ENNReal.ofReal η * (μ Set.univ) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
      have htoReal : (eLpNorm (Φ y - Φ x) 2 μ).toReal ≤ η * ((μ Set.univ).toReal) ^ (1 / (2 : ℝ)) := by
        have hle := ENNReal.toReal_mono htop heLp
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_pos.le, ← ENNReal.toReal_rpow] at hle
      have hsqrt : ((μ Set.univ).toReal) ^ (1 / (2 : ℝ)) < Real.sqrt M_vol := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg (by linarith [show (μ Set.univ).toReal < M_vol by linarith])
      calc
        (eLpNorm (Φ y - Φ x) 2 μ).toReal ≤ η * ((μ Set.univ).toReal) ^ (1 / (2 : ℝ)) := htoReal
        _ ≤ η * Real.sqrt M_vol := mul_le_mul_of_nonneg_left hsqrt.le hη_pos.le
        _ = ε / 2 := by
          dsimp [η]
          have hs : Real.sqrt M_vol ≠ 0 := (Real.sqrt_pos.2 hM_vol_pos).ne'
          field_simp [hs]
        _ < ε := half_lt_self hε
    · rw [not_nonempty_iff] at hG
      refine ⟨1, one_pos, fun y _ => ?_⟩
      have heq : e y = e x := Lp.ext (Eventually.of_forall fun k => (hG.false k).elim)
      simpa [heq]
  have he_inj : Function.Injective e := by
    intro x y hxy
    have hae : Φ x =ᵐ[μ] Φ y :=
      (hΦ_memLp x).coeFn_toLp.symm.trans ((Lp.ext_iff.1 hxy).trans (hΦ_memLp y).coeFn_toLp)
    have hopen : IsOpen {h : G | Φ x h ≠ Φ y h} :=
      isOpen_compl_iff.2 (isClosed_eq (hΦ_cont x) (hΦ_cont y))
    have hnull : μ {h : G | Φ x h ≠ Φ y h} = 0 := ae_iff.1 hae
    have hempty : {h : G | Φ x h ≠ Φ y h} = ∅ := by
      by_contra hne
      have hne' : {h : G | Φ x h ≠ Φ y h}.Nonempty := Set.nonempty_iff_ne_empty.2 hne
      exact (hopen.measure_pos μ hne').ne' hnull
    have h1 : Φ x 1 = Φ y 1 := by
      by_contra hne
      have : (1 : G) ∈ {h : G | Φ x h ≠ Φ y h} := hne
      rw [hempty] at this
      exact this
    apply Subtype.ext
    simpa [Φ] using h1
  have he_aff : ∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) → e z = a • e x + b • e y := by
    intro x y z a b ha hb hab hz
    apply Lp.ext
    filter_upwards [(hΦ_memLp z).coeFn_toLp, (hΦ_memLp x).coeFn_toLp,
      (hΦ_memLp y).coeFn_toLp, Lp.coeFn_add (a • e x) (b • e y),
      Lp.coeFn_smul a (e x), Lp.coeFn_smul b (e y)] with h hLz hLx hLy hadd hsmx hsmy
    rw [hadd, Pi.add_apply, hsmx, hsmy, Pi.smul_apply, Pi.smul_apply, hLx, hLy, hLz]
    exact hAff h⁻¹ x y z a b ha hb hab hz
  have he_iso : ∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y) := by
    intro g x y
    have hmp : MeasurePreserving (fun h : G => g⁻¹ * h) μ μ :=
      measurePreserving_mul_left μ g⁻¹
    have hsub1 : e (g • x) - e (g • y) = ((hΦ_memLp (g • x)).sub (hΦ_memLp (g • y))).toLp
        (Φ (g • x) - Φ (g • y)) := by rw [MemLp.toLp_sub]
    have hsub2 : e x - e y = ((hΦ_memLp x).sub (hΦ_memLp y)).toLp (Φ x - Φ y) := by
      rw [MemLp.toLp_sub]
    have hcomp : Φ (g • x) - Φ (g • y) = (Φ x - Φ y) ∘ (fun h : G => g⁻¹ * h) := by
      ext h
      simp only [Pi.sub_apply, Function.comp_apply, Φ]
      have hact : ∀ z : B, h⁻¹ • (g • z) = (g⁻¹ * h)⁻¹ • z := fun z => by
        rw [mul_inv_rev, inv_inv, mul_smul]
      rw [hact x, hact y]
    rw [dist_eq_norm, dist_eq_norm, hsub1, hsub2, Lp.norm_toLp, Lp.norm_toLp, hcomp]
    congr 1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    congr 1
    have hf_meas : Measurable (fun z : G => ‖(Φ x - Φ y) z‖ₑ ^ (2 : ℝ≥0∞).toReal) :=
      ((continuous_enorm.comp ((hΦ_cont x).sub (hΦ_cont y))).measurable).pow_const _
    exact hmp.lintegral_comp hf_meas
  exact ⟨e, he_cont, he_inj, he_aff, he_iso⟩

end OMA.Proof_mo_102080

theorem OMA.solution : type_of% @OMA.S_mo_102080.main :=
  OMA.Proof_mo_102080.main_proof
