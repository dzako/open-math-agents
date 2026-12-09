import OMAStatements.S_mo_492357
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.P492357

noncomputable def P : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure P := by unfold P; infer_instance

noncomputable def μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => P)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def g (b : Bool) : ℝ := if b then 1 else 0

noncomputable def F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ i ∈ Set.Iic n, MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance
  mono' := fun i j hij => biSup_mono (fun k hk => le_trans hk hij)
  le' := fun n => iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

noncomputable def X (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ i ∈ Finset.range n, g (ω (i + 1))

theorem meas_coord (k : ℕ) (b : Bool) : μ {ω | ω k = b} = 2⁻¹ := by
  have h1 : {ω : ℕ → Bool | ω k = b} = (fun ω : ℕ → Bool => ω k) ⁻¹' {b} := rfl
  rw [h1, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b)]
  unfold μ
  rw [Measure.infinitePi_map_eval]
  unfold P
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

theorem measReal_coord (k : ℕ) (b : Bool) : μ.real {ω | ω k = b} = 1 / 2 := by
  rw [measureReal_def, meas_coord]; simp

theorem g_meas : Measurable g := measurable_of_finite g

theorem Y_meas (k : ℕ) : Measurable (fun ω : ℕ → Bool => g (ω k)) :=
  g_meas.comp (measurable_pi_apply k)

theorem Y01 (k : ℕ) : ∀ ω : ℕ → Bool, g (ω k) = 0 ∨ g (ω k) = 1 := by
  intro ω; unfold g; split_ifs <;> simp

theorem intY (k : ℕ) : μ[fun ω : ℕ → Bool => g (ω k)] = 1 / 2 := by
  rw [integral_of_ae_eq_zero_or_one (Y_meas k).aemeasurable (Filter.Eventually.of_forall (Y01 k))]
  have : {ω : ℕ → Bool | g (ω k) = 1} = {ω | ω k = true} := by
    ext ω; simp [g]
  rw [this, measReal_coord]

theorem intY' (k : ℕ) : μ[fun ω : ℕ → Bool => 1 - g (ω k)] = 1 / 2 := by
  rw [integral_one_sub_of_ae_eq_zero_or_one (Y_meas k).aemeasurable
    (Filter.Eventually.of_forall (Y01 k))]
  have : {ω : ℕ → Bool | g (ω k) = 0} = {ω | ω k = false} := by
    ext ω; simp [g]
  rw [this, measReal_coord]

theorem indep_coord (n : ℕ) :
    Indep (⨆ i ∈ ({n + 1} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance)
      (F n) μ := by
  have hI : iIndepFun (fun i (ω : ℕ → Bool) => ω i) μ := by
    unfold μ
    exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hI
  have := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hI
    (S := ({n + 1} : Set ℕ)) (T := Set.Iic n) (by
      rw [Set.disjoint_singleton_left]; simp)
  exact this

theorem Xsucc (n : ℕ) : X (n + 1) - X n = fun ω => g (ω (n + 1)) := by
  funext ω; simp [X, Finset.sum_range_succ]

theorem condE (n : ℕ) (f : Bool → ℝ) (hf : μ[fun ω : ℕ → Bool => f (ω (n + 1))] = 1 / 2) :
    μ[fun ω : ℕ → Bool => f (ω (n + 1)) | F n] =ᵐ[μ] fun _ => 1 / 2 := by
  have hle1 : (⨆ i ∈ ({n + 1} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance) ≤ MeasurableSpace.pi :=
    iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
  have hsm : StronglyMeasurable[⨆ i ∈ ({n + 1} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance]
      (fun ω : ℕ → Bool => f (ω (n + 1))) := by
    apply Measurable.stronglyMeasurable
    have hm : Measurable[⨆ i ∈ ({n + 1} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance]
        (fun ω : ℕ → Bool => ω (n + 1)) := by
      refine Measurable.mono (comap_measurable _) ?_ le_rfl
      exact le_iSup₂ (f := fun i (_ : i ∈ ({n + 1} : Set ℕ)) =>
        MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance) (n + 1) rfl
    exact (measurable_of_finite f).comp hm
  have := condExp_indep_eq hle1 (F.le n) hsm (indep_coord n)
  rw [hf] at this
  exact this

theorem disproof_main : ¬ (∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
    Submartingale X ℱ μ →
    (∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω) →
    (∃ K : ℝ, ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) →
    (∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω) →
    ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ a > (0 : ℝ),
      μ.real {ω | X n ω < a} < C * a / Real.sqrt n) := by
  intro h
  have g0 : ∀ b, 0 ≤ g b := fun b => by unfold g; split_ifs <;> norm_num
  have g1 : ∀ b, g b ≤ 1 := fun b => by unfold g; split_ifs <;> norm_num
  have hadp : StronglyAdapted F X := by
    intro n
    apply Measurable.stronglyMeasurable
    unfold X
    apply Finset.measurable_sum
    intro i hi
    have hm : Measurable[F n] (fun ω : ℕ → Bool => ω (i + 1)) := by
      refine Measurable.mono (comap_measurable _) ?_ le_rfl
      have hi' : i + 1 ∈ Set.Iic n := by
        simp only [Finset.mem_range] at hi; simp only [Set.mem_Iic]; omega
      exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iic n) =>
        MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance) (i + 1) hi'
    exact (measurable_of_finite g).comp hm
  have hint : ∀ n, Integrable (X n) μ := by
    intro n
    unfold X
    apply integrable_finsetSum
    intro i _
    refine Integrable.of_bound (Y_meas (i + 1)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 _)]; exact g1 _
  have hsub : Submartingale X F μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun n => ?_
    apply condExp_nonneg
    rw [Xsucc]
    exact Filter.Eventually.of_forall fun ω => g0 _
  have hnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω := fun n =>
    Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => g0 _
  have hK : ∃ K : ℝ, ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K := by
    refine ⟨1, fun n => Filter.Eventually.of_forall fun ω => ?_⟩
    have := congrFun (Xsucc n) ω
    simp only [Pi.sub_apply] at this
    rw [this, abs_of_nonneg (g0 _)]; exact g1 _
  have hv : ∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (F n) (X (n + 1) - X n) μ ω := by
    refine ⟨1 / 4, by norm_num, fun n => ?_⟩
    rw [Xsucc]
    have h1 := condVar_of_ae_eq_zero_or_one (F.le n) (Y_meas (n + 1)).aemeasurable
      (μ := μ) (Filter.Eventually.of_forall (Y01 (n + 1)))
    have h2 := condE n g (intY (n + 1))
    have h3 := condE n (fun b => 1 - g b) (intY' (n + 1))
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    rw [e1]
    simp only [Pi.mul_apply]
    have e3' : μ[1 - fun ω : ℕ → Bool => g (ω (n + 1)) | F n] ω = 1 / 2 := by
      rw [← e3]; rfl
    rw [e2, e3']; norm_num
  obtain ⟨C, hC, hb⟩ := h μ F X hsub hnn hK hv
  have := hb 1 one_pos (1 / (4 * C)) (by positivity)
  have hsub' : {ω : ℕ → Bool | ω 1 = false} ⊆ {ω | X 1 ω < 1 / (4 * C)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have h0 : X 1 ω = 0 := by simp [X, g, hω]
    rw [h0]; positivity
  have hm := measureReal_mono (μ := μ) hsub'
  rw [measReal_coord] at hm
  have e : C * (1 / (4 * C)) / Real.sqrt ((1 : ℕ) : ℝ) = 1 / 4 := by
    simp; field_simp
  rw [e] at this
  linarith

end OMA.P492357

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := OMA.P492357.disproof_main
