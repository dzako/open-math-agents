import OMAStatements.S_mo_453478
import Mathlib

namespace OMA.P_mo_453478

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_453478
open scoped BigOperators ENNReal NNReal

private lemma weight_le_two {n : ℕ} (S T : Cut n) (e : Edge n) :
    weight S T e ≤ 2 := by
  unfold weight
  split_ifs <;> omega

private lemma card_edge_pos (n : ℕ) : 0 < Fintype.card (Edge n) := by
  have : Nonempty (Edge n) := ⟨⟨(0, 0), le_refl 0⟩⟩
  exact Fintype.card_pos

private lemma card_edge_le (n : ℕ) : Fintype.card (Edge n) ≤ (n + 1) ^ 2 := by
  have h := Fintype.card_le_of_injective (Subtype.val : Edge n → Fin (n + 1) × Fin (n + 1))
    Subtype.val_injective
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using h

private lemma tail_bound_single {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Edge n → Ω → ℝ} {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun X μ) (hMeas : ∀ e, Measurable (X e))
    (hIcc : ∀ e, ∀ᵐ ω ∂μ, X e ω ∈ Set.Icc (0 : ℝ) 1)
    (hInt : ∀ e, ∫ ω, X e ω ∂μ = m)
    (S T : Cut n) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |centeredCut X m S T ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2)) := by
  set Y : Edge n → Ω → ℝ := fun e ω => (weight S T e : ℝ) * (X e ω - m)
  have hY_indep : iIndepFun Y μ :=
    hInd.comp (fun e x => (weight S T e : ℝ) * (x - m)) (fun e => by fun_prop)
  have hY_subG : ∀ e : Edge n, HasSubgaussianMGF (Y e) (4 : ℝ≥0) μ := by
    intro e
    have hYm : AEMeasurable (Y e) μ := by
      have : Measurable (Y e) := by
        unfold Y
        exact measurable_const.mul ((hMeas e).sub measurable_const)
      exact this.aemeasurable
    have hYicc : ∀ᵐ ω ∂μ, Y e ω ∈ Set.Icc (-2 : ℝ) 2 := by
      filter_upwards [hIcc e] with ω ⟨h0, h1⟩
      have hw0 : (0 : ℝ) ≤ (weight S T e : ℝ) := Nat.cast_nonneg _
      have hw2 : (weight S T e : ℝ) ≤ 2 := by exact_mod_cast weight_le_two S T e
      have hsub1 : -1 ≤ X e ω - m := by linarith [hm.1, hm.2]
      have hsub2 : X e ω - m ≤ 1 := by linarith [hm.1, hm.2]
      constructor <;> dsimp [Y] <;> nlinarith
    have hYint : ∫ ω, Y e ω ∂μ = 0 := by
      have hXint : Integrable (X e) μ :=
        Integrable.of_bound (hMeas e).aestronglyMeasurable 1 (by
          filter_upwards [hIcc e] with ω ⟨h0, h1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact h1)
      dsimp [Y]
      rw [integral_const_mul, integral_sub hXint (integrable_const m), hInt e,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hYm hYicc hYint
    have hc4 : (‖(2 : ℝ) - (-2 : ℝ)‖₊ / 2) ^ 2 = (4 : ℝ≥0) := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat]
      norm_num
    rwa [hc4] at hsg
  have hsum_subG : HasSubgaussianMGF (centeredCut X m S T)
      (∑ _e : Edge n, (4 : ℝ≥0)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.univ) (fun e _ => hY_subG e)
  set t : ℝ := ε * ((n : ℝ) + 1) ^ 2
  have ht_nonneg : 0 ≤ t := by positivity
  have hpos_tail := hsum_subG.measure_ge_le ht_nonneg
  have hneg_tail := hsum_subG.neg.measure_ge_le ht_nonneg
  have hexp_le : Real.exp (-t ^ 2 / (2 * ((∑ _e : Edge n, (4 : ℝ≥0) : ℝ≥0) : ℝ))) ≤
      Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hcard_pos : (0 : ℝ) < (Fintype.card (Edge n) : ℝ) := by
      exact_mod_cast card_edge_pos n
    have hcard_le : (Fintype.card (Edge n) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      exact_mod_cast card_edge_le n
    have hsum_val : ((∑ _e : Edge n, (4 : ℝ≥0) : ℝ≥0) : ℝ) = 4 * (Fintype.card (Edge n) : ℝ) := by
      simp [mul_comm]
    rw [hsum_val]
    have hden_pos : 0 < 2 * (4 * (Fintype.card (Edge n) : ℝ)) := by positivity
    rw [div_le_iff₀ hden_pos]
    dsimp [t]
    have h1 : 0 ≤ ε ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcard_le h1]
  have hsub : {ω | t ≤ |centeredCut X m S T ω|} ⊆
      {ω | t ≤ centeredCut X m S T ω} ∪ {ω | t ≤ (-centeredCut X m S T) ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hreal : μ.real {ω | t ≤ |centeredCut X m S T ω|} ≤
      2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2) := by
    calc μ.real {ω | t ≤ |centeredCut X m S T ω|}
        ≤ μ.real ({ω | t ≤ centeredCut X m S T ω} ∪ {ω | t ≤ (-centeredCut X m S T) ω}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | t ≤ centeredCut X m S T ω} +
          μ.real {ω | t ≤ (-centeredCut X m S T) ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-t ^ 2 / (2 * ((∑ _e : Edge n, (4 : ℝ≥0) : ℝ≥0) : ℝ))) +
          Real.exp (-t ^ 2 / (2 * ((∑ _e : Edge n, (4 : ℝ≥0) : ℝ≥0) : ℝ))) :=
          add_le_add hpos_tail hneg_tail
      _ ≤ Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2) +
          Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2) :=
          add_le_add hexp_le hexp_le
      _ = 2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2) := by ring
  rw [MeasureTheory.measureReal_def] at hreal
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr hreal

private lemma summable_union_bound {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => (4 : ℝ) ^ (n + 1) * (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2))) := by
  set c : ℝ := ε ^ 2 / 8
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 8 / c)
  have hcomp : Summable (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
    simpa [pow_succ] using (h1.mul_right (1 / 2 : ℝ)).mul_left (2 : ℝ)
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))
    hcomp ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : 0 ≤ (4 : ℝ) ^ (n + 1) * (2 * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hge : Real.log 8 ≤ c * ((n : ℝ) + 1) := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : Real.log 8 / c < (n : ℝ) + 1 := by linarith
    have h3 := (div_lt_iff₀ hc).mp h2
    linarith
  have hexp : Real.exp (-c * ((n : ℝ) + 1) ^ 2) ≤ (1 / 8 : ℝ) ^ (n + 1) := by
    have hpow : (1 / 8 : ℝ) ^ (n + 1) = Real.exp (-Real.log 8 * ((n : ℝ) + 1)) := by
      have h8 : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div]
      rw [h8, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    nlinarith
  calc (4 : ℝ) ^ (n + 1) * (2 * Real.exp (-c * ((n : ℝ) + 1) ^ 2))
      ≤ (4 : ℝ) ^ (n + 1) * (2 * (1 / 8 : ℝ) ^ (n + 1)) := by gcongr
    _ = 2 * ((4 : ℝ) * (1 / 8 : ℝ)) ^ (n + 1) := by rw [mul_pow]; ring
    _ = 2 * (1 / 2 : ℝ) ^ (n + 1) := by norm_num

end OMA.P_mo_453478

theorem OMA.solution : type_of% @OMA.S_mo_453478.main := by
  intro Ω _ μ _ X m hm hInd hMeas hIcc hInt
  have hrat : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ S T : OMA.S_mo_453478.Cut n,
        |OMA.S_mo_453478.centeredCut (X n) m S T ω| <
          (1 / ((k : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set Bad : ℕ → Set Ω := fun n =>
      ⋃ p : OMA.S_mo_453478.Cut n × OMA.S_mo_453478.Cut n,
        {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |OMA.S_mo_453478.centeredCut (X n) m p.1 p.2 ω|}
    have hBad_le : ∀ n : ℕ, μ (Bad n) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2))) := by
      intro n
      have hcard_cut : Fintype.card (OMA.S_mo_453478.Cut n × OMA.S_mo_453478.Cut n) = 4 ^ (n + 1) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← mul_pow]
        norm_num
      calc μ (Bad n)
          ≤ ∑ p : OMA.S_mo_453478.Cut n × OMA.S_mo_453478.Cut n,
              μ {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |OMA.S_mo_453478.centeredCut (X n) m p.1 p.2 ω|} :=
            MeasureTheory.measure_iUnion_fintype_le μ _
        _ ≤ ∑ _p : OMA.S_mo_453478.Cut n × OMA.S_mo_453478.Cut n,
              ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum fun p _ =>
              OMA.P_mo_453478.tail_bound_single hm (hInd n) (hMeas n) (hIcc n) (hInt n) p.1 p.2 hε
        _ = (4 ^ (n + 1) : ℕ) * ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_cut, nsmul_eq_mul]
        _ = ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast
            rfl
    have htsum_ne : ∑' n : ℕ, μ (Bad n) ≠ ⊤ := by
      have hle : ∑' n : ℕ, μ (Bad n) ≤
          ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2))) :=
        ENNReal.tsum_le_tsum hBad_le
      have hfin : ∑' n : ℕ, ENNReal.ofReal
          ((4 : ℝ) ^ (n + 1) * (2 * Real.exp (-(ε ^ 2 / 8) * ((n : ℝ) + 1) ^ 2))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (OMA.P_mo_453478.summable_union_bound hε)]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top hfin.ne hle
    have hbc := MeasureTheory.ae_eventually_notMem htsum_ne
    filter_upwards [hbc] with ω hω
    filter_upwards [hω] with n hn S T
    have hnot : ¬ (ε * ((n : ℝ) + 1) ^ 2 ≤ |OMA.S_mo_453478.centeredCut (X n) m S T ω|) := by
      intro hle
      exact hn (Set.mem_iUnion.mpr ⟨(S, T), hle⟩)
    exact lt_of_not_ge hnot
  filter_upwards [MeasureTheory.ae_all_iff.mpr hrat] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn S T
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  calc |OMA.S_mo_453478.centeredCut (X n) m S T ω|
      < (1 / ((k : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 := hn S T
    _ < ε * ((n : ℝ) + 1) ^ 2 := mul_lt_mul_of_pos_right hk hpos
