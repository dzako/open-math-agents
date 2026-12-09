import OMAStatements.S_mo_109384

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable def muBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure muBool := by
  constructor
  simp [muBool, ENNReal.inv_two_add_inv_two]

private def xProc : ℕ → Bool → ℝ
  | 0, _ => -3
  | _ + 1, b => if b then -3 else 0

private def lblProc : ℕ → Bool → Bool
  | 0, _ => true
  | _ + 1, b => b

private lemma xProc_meas : ∀ i, Measurable (xProc i) := fun _ => Measurable.of_discrete

private lemma lblProc_meas : ∀ i, Measurable (lblProc i) := fun _ => Measurable.of_discrete

private lemma xProc_bounded : ∀ i ω, |xProc i ω| ≤ (3 : ℝ) := by
  intro i ω
  cases i <;> cases ω <;> simp [xProc] <;> norm_num

private lemma diffMarg_aux :
    ∃ i j, muBool.map (xProc i) ≠ muBool.map (xProc j) := by
  refine ⟨0, 1, ?_⟩
  intro heq
  have h0 : (muBool.map (xProc 0)) {(0 : ℝ)} = (muBool.map (xProc 1)) {(0 : ℝ)} := by
    rw [heq]
  rw [Measure.map_apply (xProc_meas 0) (measurableSet_singleton 0),
      Measure.map_apply (xProc_meas 1) (measurableSet_singleton 0)] at h0
  have hpre0 : xProc 0 ⁻¹' {(0 : ℝ)} = ∅ := by
    ext b
    simp [xProc]
  have hpre1 : xProc 1 ⁻¹' {(0 : ℝ)} = {false} := by
    ext b
    cases b <;> simp [xProc]
  rw [hpre0, hpre1] at h0
  simp [muBool] at h0
  have h0' := congr_arg ENNReal.toReal h0
  norm_num at h0'

private lemma dep_aux : ¬ iIndepFun xProc muBool := by
  intro hind
  have hind12 : IndepFun (xProc 1) (xProc 2) muBool := hind.indepFun (by decide : (1 : ℕ) ≠ 2)
  have heq := hind12.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton (0 : ℝ))
  have hpre : ∀ k, xProc (k + 1) ⁻¹' {(0 : ℝ)} = {false} := by
    intro k
    ext b
    cases b <;> simp [xProc]
  rw [hpre 0, hpre 1, Set.inter_self] at heq
  simp [muBool] at heq
  have heq' := congr_arg ENNReal.toReal heq
  norm_num at heq'

private lemma lawA_aux :
    OMA.S_mo_109384.classLaw muBool xProc lblProc true (Measure.dirac (-3 : ℝ)) := by
  intro i s hs
  cases i with
  | zero =>
    have h1 : {ω : Bool | lblProc 0 ω = true} = Set.univ := by ext b; simp [lblProc]
    rw [h1, Measure.dirac_apply' _ hs]
    by_cases hm : (-3 : ℝ) ∈ s
    · have h2 : {ω : Bool | lblProc 0 ω = true ∧ xProc 0 ω ∈ s} = Set.univ := by
        ext b; simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]
    · have h2 : {ω : Bool | lblProc 0 ω = true ∧ xProc 0 ω ∈ s} = ∅ := by
        ext b; simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]
  | succ k =>
    have h1 : {ω : Bool | lblProc (k + 1) ω = true} = {true} := by
      ext b; cases b <;> simp [lblProc]
    rw [h1, Measure.dirac_apply' _ hs]
    by_cases hm : (-3 : ℝ) ∈ s
    · have h2 : {ω : Bool | lblProc (k + 1) ω = true ∧ xProc (k + 1) ω ∈ s} = {true} := by
        ext b; cases b <;> simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]
    · have h2 : {ω : Bool | lblProc (k + 1) ω = true ∧ xProc (k + 1) ω ∈ s} = ∅ := by
        ext b; cases b <;> simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]

private lemma lawB_aux :
    OMA.S_mo_109384.classLaw muBool xProc lblProc false (Measure.dirac (0 : ℝ)) := by
  intro i s hs
  cases i with
  | zero =>
    have h1 : {ω : Bool | lblProc 0 ω = false} = ∅ := by ext b; simp [lblProc]
    have h2 : {ω : Bool | lblProc 0 ω = false ∧ xProc 0 ω ∈ s} = ∅ := by
      ext b; simp [lblProc]
    rw [h1, h2]
    simp
  | succ k =>
    have h1 : {ω : Bool | lblProc (k + 1) ω = false} = {false} := by
      ext b; cases b <;> simp [lblProc]
    rw [h1, Measure.dirac_apply' _ hs]
    by_cases hm : (0 : ℝ) ∈ s
    · have h2 : {ω : Bool | lblProc (k + 1) ω = false ∧ xProc (k + 1) ω ∈ s} = {false} := by
        ext b; cases b <;> simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]
    · have h2 : {ω : Bool | lblProc (k + 1) ω = false ∧ xProc (k + 1) ω ∈ s} = ∅ := by
        ext b; cases b <;> simp [lblProc, xProc, hm]
      rw [h2]
      simp [hm]

private lemma stop_aux :
    IsStoppingTime (OMA.S_mo_109384.past xProc xProc_meas)
      (fun _ : Bool => ((0 : ℕ) : WithTop ℕ)) := by
  intro i
  convert MeasurableSet.univ
  ext ω
  simp

private lemma intT_aux : Integrable (fun _ : Bool => ((0 : ℕ) : ℝ)) muBool := by
  have h0 : (fun _ : Bool => ((0 : ℕ) : ℝ)) = fun _ => (0 : ℝ) := by ext; simp
  rw [h0]
  exact integrable_const 0

private lemma future_aux :
    OMA.S_mo_109384.survivalIndependentOfFuture muBool xProc (fun _ => 0) := by
  intro j s _hs
  cases j with
  | zero =>
    have hev : {ω : Bool | 0 ≤ (0 : ℕ)} = Set.univ := by ext; simp
    simp only [hev, Set.univ_inter, measure_univ, one_mul]
  | succ k =>
    have hev : {ω : Bool | k + 1 ≤ (0 : ℕ)} = ∅ := by ext; simp
    simp only [hev, Set.empty_inter, measure_empty, zero_mul]

private lemma diffClass_aux : (Measure.dirac (-3 : ℝ)) ≠ (Measure.dirac (0 : ℝ)) := by
  intro heq
  have h0 : (Measure.dirac (-3 : ℝ)) {(0 : ℝ)} = (Measure.dirac (0 : ℝ)) {(0 : ℝ)} := by
    rw [heq]
  simp at h0

private lemma intA_aux : Integrable (fun x : ℝ => x) (Measure.dirac (-3 : ℝ)) :=
  integrable_dirac (by simp)

private lemma intB_aux : Integrable (fun x : ℝ => x) (Measure.dirac (0 : ℝ)) :=
  integrable_dirac (by simp)

private lemma meanA_aux : (∫ x : ℝ, x ∂(Measure.dirac (-3 : ℝ))) < -2 := by
  rw [integral_dirac]
  norm_num

private lemma meanB_aux : (∫ x : ℝ, x ∂(Measure.dirac (0 : ℝ))) < 1 := by
  rw [integral_dirac]
  norm_num

private lemma bal_aux : ∀ᵐ ω ∂muBool,
    OMA.S_mo_109384.labeledCount lblProc (fun _ => 0) false ω ≤
    OMA.S_mo_109384.labeledCount lblProc (fun _ => 0) true ω := by
  filter_upwards with ω
  simp [OMA.S_mo_109384.labeledCount]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro hmain
  have hres := hmain muBool xProc lblProc (fun _ => 0)
    (Measure.dirac (-3 : ℝ)) (Measure.dirac (0 : ℝ)) 3
    xProc_meas lblProc_meas xProc_bounded dep_aux diffMarg_aux
    stop_aux intT_aux future_aux diffClass_aux
    lawA_aux lawB_aux intA_aux intB_aux meanA_aux meanB_aux bal_aux
  have hlt := hres.1
  have hsum : (fun ω => OMA.S_mo_109384.stoppedSum xProc (fun _ => 0) ω) = fun _ => 0 := by
    ext ω; simp [OMA.S_mo_109384.stoppedSum]
  have hzero : (fun _ : Bool => ((0 : ℕ) : ℝ)) = fun _ => (0 : ℝ) := by ext; simp
  rw [hsum, hzero, integral_zero] at hlt
  norm_num at hlt
