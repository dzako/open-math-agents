import OMAStatements.S_mo_242129

open OMA.S_mo_242129
open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_242129

lemma measure_smul_le_smul {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞} {μ ν : Measure α}
    (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_iff.mpr fun s _ => by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr

lemma measure_smul_le_smul_right {α : Type*} [MeasurableSpace α] {c d : ℝ≥0∞}
    (h : c ≤ d) (μ : Measure α) : c • μ ≤ d • μ :=
  Measure.le_iff.mpr fun s _ => by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr

/-! ### Section 1: Basic measure helpers -/

instance instIsProbabilityMeasureUnitLaw : IsProbabilityMeasure unitLaw where
  measure_univ := by
    simp [unitLaw, Measure.restrict_apply_univ, Real.volume_Icc]

instance instIsProbabilityMeasureSampleLaw (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  dsimp [sampleLaw]
  infer_instance

lemma unitLaw_ae_mem : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

lemma unitLaw_prod_ae_mem :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ z ∂(unitLaw.prod unitLaw), z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst unitLaw_ae_mem
  have h2 : ∀ᵐ z ∂(unitLaw.prod unitLaw), z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd unitLaw_ae_mem
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩

lemma sampleLaw_ae_mem (n : ℕ) :
    ∀ᵐ x ∂(sampleLaw n), ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
    unitLaw_ae_mem

lemma measurePreserving_pair_eval {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin n → ℝ => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  have hpre :
      (fun x : Fin n → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun k : Fin n => if k = i then s else if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hi, hj⟩ k
      split_ifs with hki hkj
      · subst hki; exact hi
      · subst hkj; exact hj
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · have := h j
        simpa [hij.symm] using this
  rw [hpre, Measure.pi_pi]
  have hprod :
      (∏ k : Fin n, μ k (if k = i then s else if k = j then t else Set.univ)) =
        μ i s * μ j t := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin n => μ k (if k = i then s else if k = j then t else Set.univ))
      (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase i)
      (fun k : Fin n => μ k (if k = i then s else if k = j then t else Set.univ)) hj_mem]
    simp only [hij.symm, ite_false, ite_true]
    have hrest :
        ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
          μ k (if k = i then s else if k = j then t else Set.univ) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [hki, hkj]
    rw [hrest, mul_one]
  exact hprod

lemma measurePreserving_bipartite_eval {n : ℕ} (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i j : Fin n) :
    MeasurePreserving (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (xy.1 i, xy.2 j))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      (μ.prod ν) := by
  have h1 := measurePreserving_eval (fun _ : Fin n => μ) i
  have h2 := measurePreserving_eval (fun _ : Fin n => ν) j
  exact h1.prod h2

lemma measure_pi_smul_const {n : ℕ} (c : ℝ≥0∞) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  haveI : IsFiniteMeasure (c • μ) := ⟨by
    simp [Measure.smul_apply, ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)]⟩
  refine Measure.pi_eq (μ := fun _ : Fin n => c • μ) fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma measure_pi_mono :
    ∀ {n : ℕ} {μ ν : Fin n → Measure ℝ}
      [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)],
      (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    refine Measure.le_iff.mpr fun s _ => ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := by
        ext y
        simp [Subsingleton.elim y x, hx]
      rw [hs]
      simp [Measure.pi_univ]
  | n + 1, μ, ν, _, _, h => by
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))
    have h2 := MeasureTheory.measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))
    have ih : Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ≤
        Measure.pi (fun i : Fin n => ν ((0 : Fin (n + 1)).succAbove i)) :=
      measure_pi_mono (fun i => h ((0 : Fin (n + 1)).succAbove i))
    have hprod :
        (μ 0).prod (Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))) ≤
          (ν 0).prod (Measure.pi (fun i : Fin n => ν ((0 : Fin (n + 1)).succAbove i))) :=
      Measure.prod_mono (h 0) ih
    have hmap :
        Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) (Measure.pi μ) ≤
          Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
            (Measure.pi ν) := by
      rw [h1.map_eq, h2.map_eq]
      exact hprod
    refine Measure.le_iff.mpr fun s hs => ?_
    have hpre :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) '' s) = s :=
      Set.preimage_image_eq s
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).injective
    have hle := hmap ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) '' s)
    rw [Measure.map_apply
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurable
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableSet_image.mpr hs),
      Measure.map_apply
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurable
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableSet_image.mpr hs),
      hpre] at hle
    exact hle

lemma sampleLaw_eq_volume_restrict (n : ℕ) :
    sampleLaw n = volume.restrict (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
  dsimp [sampleLaw, unitLaw]
  rw [← Measure.restrict_pi_pi]
  rfl

lemma integral_le_of_le_measure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {f : α → ℝ}
    (hμν : μ ≤ ν) (hf_nonneg : 0 ≤ᵐ[ν] f) (hf_int : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have hf_int_μ : Integrable f μ := hf_int.mono_measure hμν
  have hf_nonneg_μ : 0 ≤ᵐ[μ] f := (Measure.absolutelyContinuous_of_le hμν) hf_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hf_nonneg_μ hf_int_μ.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_int.aestronglyMeasurable]
  exact ENNReal.toReal_mono (hf_int.lintegral_lt_top.ne) (lintegral_mono' hμν le_rfl)

/-! ### Section 2: Dyadic cube density lemma -/

def dyadicCube (n m : ℕ) (a : Fin n → Fin (2 ^ m)) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i =>
    Set.Ico ((a i : ℝ) / (2 : ℝ) ^ m) (((a i : ℝ) + 1) / (2 : ℝ) ^ m)

lemma dyadicCube_subset_Ico (n m : ℕ) (a : Fin n → Fin (2 ^ m)) :
    dyadicCube n m a ⊆ Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 := by
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨le_trans (by positivity) hxi.1, lt_of_lt_of_le hxi.2 ?_⟩
  rw [div_le_one h2pos]
  have ha : (a i : ℕ) + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (a i).isLt
  exact_mod_cast ha

lemma dyadicCube_subset_Icc (n m : ℕ) (a : Fin n → Fin (2 ^ m)) :
    dyadicCube n m a ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
  (dyadicCube_subset_Ico n m a).trans (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)

lemma dyadicCube_measurableSet (n m : ℕ) (a : Fin n → Fin (2 ^ m)) :
    MeasurableSet (dyadicCube n m a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_dyadicCube (n m : ℕ) (a : Fin n → Fin (2 ^ m)) :
    volume (dyadicCube n m a) = (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ m)) ^ n := by
  dsimp [dyadicCube]
  rw [MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin n,
      volume (Set.Ico ((a i : ℝ) / (2 : ℝ) ^ m) (((a i : ℝ) + 1) / (2 : ℝ) ^ m)) =
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ m) := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp [hterm]

lemma dyadicCube_subset_of_mem_of_le {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {a₁ : Fin n → Fin (2 ^ m₁)} {a₂ : Fin n → Fin (2 ^ m₂)} {x : Fin n → ℝ}
    (hx₁ : x ∈ dyadicCube n m₁ a₁) (hx₂ : x ∈ dyadicCube n m₂ a₂) :
    dyadicCube n m₂ a₂ ⊆ dyadicCube n m₁ a₁ := by
  intro y hy i _
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  have hyi := hy i (Set.mem_univ i)
  set k := m₂ - m₁
  have hm2 : m₂ = m₁ + k := (Nat.add_sub_of_le hm).symm
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
  have h2m2 : (0 : ℝ) < (2 : ℝ) ^ m₂ := by positivity
  have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ k := by
    rw [hm2, pow_add]
  have h1_lo : ((a₁ i : ℕ) * 2 ^ k : ℝ) ≤ x i * (2 : ℝ) ^ m₂ := by
    have := (div_le_iff₀ h2m1).mp h1.1
    calc ((a₁ i : ℕ) * 2 ^ k : ℝ)
        = (a₁ i : ℝ) * (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ (x i * (2 : ℝ) ^ m₁) * (2 : ℝ) ^ k := by gcongr
      _ = x i * (2 : ℝ) ^ m₂ := by rw [hpow]; ring
  have h1_hi : x i * (2 : ℝ) ^ m₂ < (((a₁ i : ℕ) + 1) * 2 ^ k : ℝ) := by
    have := (lt_div_iff₀ h2m1).mp h1.2
    calc x i * (2 : ℝ) ^ m₂
        = (x i * (2 : ℝ) ^ m₁) * (2 : ℝ) ^ k := by rw [hpow]; ring
      _ < ((a₁ i : ℝ) + 1) * (2 : ℝ) ^ k := by gcongr
      _ = (((a₁ i : ℕ) + 1) * 2 ^ k : ℝ) := by push_cast; rfl
  have h2_lo : (a₂ i : ℝ) ≤ x i * (2 : ℝ) ^ m₂ := (div_le_iff₀ h2m2).mp h2.1
  have h2_hi : x i * (2 : ℝ) ^ m₂ < (a₂ i : ℝ) + 1 := (lt_div_iff₀ h2m2).mp h2.2
  have hnat_lo : (a₁ i : ℕ) * 2 ^ k ≤ (a₂ i : ℕ) := by
    have hlt : ((a₁ i : ℕ) * 2 ^ k : ℝ) < ((a₂ i : ℕ) + 1 : ℝ) := lt_of_le_of_lt h1_lo h2_hi
    have hlt' : (a₁ i : ℕ) * 2 ^ k < (a₂ i : ℕ) + 1 := by exact_mod_cast hlt
    exact Nat.lt_succ_iff.mp hlt'
  have hnat_hi : (a₂ i : ℕ) + 1 ≤ ((a₁ i : ℕ) + 1) * 2 ^ k := by
    have hlt : ((a₂ i : ℕ) : ℝ) < (((a₁ i : ℕ) + 1) * 2 ^ k : ℝ) := lt_of_le_of_lt h2_lo h1_hi
    have hlt' : (a₂ i : ℕ) < ((a₁ i : ℕ) + 1) * 2 ^ k := by exact_mod_cast hlt
    exact Nat.succ_le_of_lt hlt'
  constructor
  · rw [div_le_iff₀ h2m1]
    have hy_lo : (a₂ i : ℝ) ≤ y i * (2 : ℝ) ^ m₂ := (div_le_iff₀ h2m2).mp hyi.1
    have hlo_real : ((a₁ i : ℕ) * 2 ^ k : ℝ) ≤ (a₂ i : ℝ) := by exact_mod_cast hnat_lo
    have hmul : (a₁ i : ℝ) * (2 : ℝ) ^ k ≤ y i * (2 : ℝ) ^ m₁ * (2 : ℝ) ^ k := by
      calc (a₁ i : ℝ) * (2 : ℝ) ^ k
          = ((a₁ i : ℕ) * 2 ^ k : ℝ) := by push_cast; rfl
        _ ≤ (a₂ i : ℝ) := hlo_real
        _ ≤ y i * (2 : ℝ) ^ m₂ := hy_lo
        _ = y i * (2 : ℝ) ^ m₁ * (2 : ℝ) ^ k := by rw [hpow]; ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  · rw [lt_div_iff₀ h2m1]
    have hy_hi : y i * (2 : ℝ) ^ m₂ < (a₂ i : ℝ) + 1 := (lt_div_iff₀ h2m2).mp hyi.2
    have hhi_real : ((a₂ i : ℕ) + 1 : ℝ) ≤ (((a₁ i : ℕ) + 1) * 2 ^ k : ℝ) := by
      exact_mod_cast hnat_hi
    have hmul : y i * (2 : ℝ) ^ m₁ * (2 : ℝ) ^ k < ((a₁ i : ℝ) + 1) * (2 : ℝ) ^ k := by
      calc y i * (2 : ℝ) ^ m₁ * (2 : ℝ) ^ k
          = y i * (2 : ℝ) ^ m₂ := by rw [hpow]; ring
        _ < (a₂ i : ℝ) + 1 := hy_hi
        _ = ((a₂ i : ℕ) + 1 : ℝ) := by push_cast; rfl
        _ ≤ (((a₁ i : ℕ) + 1) * 2 ^ k : ℝ) := hhi_real
        _ = ((a₁ i : ℝ) + 1) * (2 : ℝ) ^ k := by push_cast; rfl
    exact lt_of_mul_lt_mul_right hmul (by positivity)

lemma dyadicCube_eq_of_mem {n m : ℕ} {a₁ a₂ : Fin n → Fin (2 ^ m)} {x : Fin n → ℝ}
    (hx₁ : x ∈ dyadicCube n m a₁) (hx₂ : x ∈ dyadicCube n m a₂) :
    a₁ = a₂ := by
  funext i
  ext
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1_lo : (a₁ i : ℝ) ≤ x i * (2 : ℝ) ^ m := (div_le_iff₀ h2m).mp h1.1
  have h1_hi : x i * (2 : ℝ) ^ m < (a₁ i : ℝ) + 1 := (lt_div_iff₀ h2m).mp h1.2
  have h2_lo : (a₂ i : ℝ) ≤ x i * (2 : ℝ) ^ m := (div_le_iff₀ h2m).mp h2.1
  have h2_hi : x i * (2 : ℝ) ^ m < (a₂ i : ℝ) + 1 := (lt_div_iff₀ h2m).mp h2.2
  have hlt1 : (a₁ i : ℕ) < (a₂ i : ℕ) + 1 := by exact_mod_cast lt_of_le_of_lt h1_lo h2_hi
  have hlt2 : (a₂ i : ℕ) < (a₁ i : ℕ) + 1 := by exact_mod_cast lt_of_le_of_lt h2_lo h1_hi
  omega

lemma exists_dyadicCube_subset_open {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUo : IsOpen U) (hUsub : U ⊆ Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ (m : ℕ) (a : Fin n → Fin (2 ^ m)), x ∈ dyadicCube n m a ∧ dyadicCube n m a ⊆ U := by
  rcases Metric.isOpen_iff.mp hUo x hx with ⟨ε, hε, hball⟩
  rcases exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨m, hm⟩
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ m < ε := by
    simpa [one_div, inv_pow] using hm
  have hx_ioo := hUsub hx
  have hlt : ∀ i : Fin n, ⌊x i * (2 : ℝ) ^ m⌋₊ < 2 ^ m := by
    intro i
    have hxi := hx_ioo i (Set.mem_univ i)
    have hmul : x i * (2 : ℝ) ^ m < (2 : ℝ) ^ m := by
      calc x i * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := by gcongr; exact hxi.2
        _ = (2 : ℝ) ^ m := one_mul _
    exact (Nat.floor_lt (mul_nonneg hxi.1.le h2m_pos.le)).mpr (by exact_mod_cast hmul)
  let a : Fin n → Fin (2 ^ m) := fun i => ⟨⌊x i * (2 : ℝ) ^ m⌋₊, hlt i⟩
  refine ⟨m, a, ?_, ?_⟩
  · intro i _
    have hxi := hx_ioo i (Set.mem_univ i)
    refine ⟨(div_le_iff₀ h2m_pos).mpr (Nat.floor_le (mul_nonneg hxi.1.le h2m_pos.le)),
      (lt_div_iff₀ h2m_pos).mpr (Nat.lt_floor_add_one _)⟩
  · intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have hxi := hx_ioo i (Set.mem_univ i)
    have hx_lo : (a i : ℝ) / (2 : ℝ) ^ m ≤ x i :=
      (div_le_iff₀ h2m_pos).mpr (Nat.floor_le (mul_nonneg hxi.1.le h2m_pos.le))
    have hx_hi : x i < ((a i : ℝ) + 1) / (2 : ℝ) ^ m :=
      (lt_div_iff₀ h2m_pos).mpr (Nat.lt_floor_add_one _)
    have hyi := hy i (Set.mem_univ i)
    have hy_lo : (a i : ℝ) / (2 : ℝ) ^ m ≤ y i := hyi.1
    have hy_hi : y i < ((a i : ℝ) + 1) / (2 : ℝ) ^ m := hyi.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hinv_lt, show ((a i : ℝ) + 1) / (2 : ℝ) ^ m - (a i : ℝ) / (2 : ℝ) ^ m =
      (1 : ℝ) / (2 : ℝ) ^ m by ring]

lemma exists_dyadic_cube_density {n : ℕ} {E : Set (Fin n → ℝ)}
    (hEm : MeasurableSet E)
    (hEsub : E ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    (hEpos : 0 < volume E) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (m : ℕ) (a : Fin n → Fin (2 ^ m)),
      ENNReal.ofReal (1 - η) * volume (dyadicCube n m a) < volume (E ∩ dyadicCube n m a) := by
  let IooBox : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1
  let IccBox : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1
  have hIoo_open : IsOpen IooBox := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hdiff_null : volume (IccBox \ IooBox) = 0 := by
    have hsub : IccBox \ IooBox ⊆ ⋃ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' {0, 1} := by
      intro x hx
      rcases hx with ⟨hxIcc, hxIoo⟩
      simp only [IooBox, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo,
        not_forall, not_and_or, not_lt] at hxIoo
      rcases hxIoo with ⟨i, hi | hi⟩
      · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have h0 := (hxIcc i (Set.mem_univ i)).1
        simp [le_antisymm hi h0]
      · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have h1 := (hxIcc i (Set.mem_univ i)).2
        simp [le_antisymm h1 hi]
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hpair : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
      Set.Finite.measure_zero (by simp) volume
    exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℝ)) hpair
  let E' := E ∩ IooBox
  have hE'm : MeasurableSet E' := hEm.inter hIoo_open.measurableSet
  have hE'_eq : volume E' = volume E := by
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hsub : E \ E' ⊆ IccBox \ IooBox := fun x ⟨hxE, hxE'⟩ =>
      ⟨hEsub hxE, fun h => hxE' ⟨hxE, h⟩⟩
    have hnull : volume (E \ E') = 0 := measure_mono_null hsub hdiff_null
    calc volume E = volume (E' ∪ (E \ E')) := by
          congr 1; ext x; simp [E']
      _ ≤ volume E' + volume (E \ E') := measure_union_le _ _
      _ = volume E' := by rw [hnull, add_zero]
  have hE'_pos : 0 < volume E' := hE'_eq.symm ▸ hEpos
  have hE'_lt_top : volume E' < ⊤ := by
    calc volume E' ≤ volume IccBox := measure_mono (Set.inter_subset_left.trans hEsub)
      _ = 1 := by
          dsimp [IccBox]
          rw [MeasureTheory.volume_pi_pi]
          simp [Real.volume_Icc]
      _ < ⊤ := ENNReal.one_lt_top
  have h1η_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - η) := ENNReal.ofReal_pos.mpr (by linarith)
  have h1η_lt_one : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  have hlt_div : volume E' < volume E' / ENNReal.ofReal (1 - η) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h1η_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    calc volume E' * ENNReal.ofReal (1 - η)
        < volume E' * 1 :=
          ENNReal.mul_lt_mul_right hE'_pos.ne' hE'_lt_top.ne h1η_lt_one
      _ = volume E' := mul_one _
  rcases E'.exists_isOpen_lt_of_lt (volume E' / ENNReal.ofReal (1 - η)) hlt_div with
    ⟨U₀, hE'U₀, hU₀_open, hU₀_lt⟩
  let U := U₀ ∩ IooBox
  have hUo : IsOpen U := hU₀_open.inter hIoo_open
  have hE'U : E' ⊆ U := Set.subset_inter hE'U₀ Set.inter_subset_right
  have hU_lt : ENNReal.ofReal (1 - η) * volume U < volume E' := by
    have hU_le : volume U < volume E' / ENNReal.ofReal (1 - η) :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU₀_lt
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl h1η_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hU_le
  -- Decompose U into maximal dyadic cubes
  let Idx := Σ m : ℕ, Fin n → Fin (2 ^ m)
  let isMax (p : Idx) : Prop :=
    dyadicCube n p.1 p.2 ⊆ U ∧
    ∀ m' < p.1, ∀ a' : Fin n → Fin (2 ^ m'),
      ¬ (dyadicCube n p.1 p.2 ⊆ dyadicCube n m' a' ∧ dyadicCube n m' a' ⊆ U)
  let F := {p : Idx // isMax p}
  have hU_eq : U = ⋃ p : F, dyadicCube n p.1.1 p.1.2 := by
    ext x
    constructor
    · intro hx
      classical
      have hex : ∃ m : ℕ, ∃ a : Fin n → Fin (2 ^ m),
          x ∈ dyadicCube n m a ∧ dyadicCube n m a ⊆ U :=
        exists_dyadicCube_subset_open hUo Set.inter_subset_right hx
      let m := Nat.find hex
      rcases Nat.find_spec hex with ⟨a, hxa, haU⟩
      have hmax : isMax ⟨m, a⟩ := by
        refine ⟨haU, fun m' hm' a' ⟨hsub, ha'U⟩ => ?_⟩
        exact Nat.find_min hex hm' ⟨a', hsub hxa, ha'U⟩
      exact Set.mem_iUnion.mpr ⟨⟨⟨m, a⟩, hmax⟩, hxa⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
      exact p.2.1 hxp
  have hdisj : Pairwise (Function.onFun Disjoint fun p : F => dyadicCube n p.1.1 p.1.2) := by
    intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    apply hpq
    ext
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub := dyadicCube_subset_of_mem_of_le (le_of_lt hlt) hxp hxq
        exact q.2.2 p.1.1 hlt p.1.2 ⟨hsub, p.2.1⟩
      · have hsub := dyadicCube_subset_of_mem_of_le (le_of_lt hgt) hxq hxp
        exact p.2.2 q.1.1 hgt q.1.2 ⟨hsub, q.2.1⟩
    · have hm_eq : p.1.1 = q.1.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact q.2.2 p.1.1 hlt p.1.2
            ⟨dyadicCube_subset_of_mem_of_le (le_of_lt hlt) hxp hxq, p.2.1⟩
        · exact p.2.2 q.1.1 hgt q.1.2
            ⟨dyadicCube_subset_of_mem_of_le (le_of_lt hgt) hxq hxp, q.2.1⟩
      cases p with | mk p1 p2 =>
      cases q with | mk q1 q2 =>
      cases p1 with | mk m1 a1 =>
      cases q1 with | mk m2 a2 =>
      dsimp at hm_eq
      subst hm_eq
      exact heq_of_eq (dyadicCube_eq_of_mem hxp hxq)
  have hU_vol : volume U = ∑' p : F, volume (dyadicCube n p.1.1 p.1.2) := by
    rw [hU_eq, measure_iUnion hdisj (fun p => dyadicCube_measurableSet n p.1.1 p.1.2)]
  have hE'_inter_vol : volume E' = ∑' p : F, volume (E' ∩ dyadicCube n p.1.1 p.1.2) := by
    have hE'_eq_union : E' = ⋃ p : F, (E' ∩ dyadicCube n p.1.1 p.1.2) := by
      rw [← Set.inter_iUnion, ← hU_eq, Set.inter_eq_left.mpr hE'U]
    have hdisj' : Pairwise (Function.onFun Disjoint fun p : F => E' ∩ dyadicCube n p.1.1 p.1.2) :=
      fun p q hpq => (hdisj hpq).mono Set.inter_subset_right Set.inter_subset_right
    conv_lhs => rw [hE'_eq_union]
    rw [measure_iUnion hdisj'
      (fun p => hE'm.inter (dyadicCube_measurableSet n p.1.1 p.1.2))]
  have htsum_lt :
      ∑' p : F, (ENNReal.ofReal (1 - η) * volume (dyadicCube n p.1.1 p.1.2)) <
        ∑' p : F, volume (E' ∩ dyadicCube n p.1.1 p.1.2) := by
    rw [ENNReal.tsum_mul_left, ← hU_vol, ← hE'_inter_vol]
    exact hU_lt
  by_contra hno
  push_neg at hno
  have hle :
      ∑' p : F, volume (E' ∩ dyadicCube n p.1.1 p.1.2) ≤
        ∑' p : F, (ENNReal.ofReal (1 - η) * volume (dyadicCube n p.1.1 p.1.2)) := by
    refine ENNReal.tsum_le_tsum fun p => ?_
    exact (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans
      (hno p.1.1 p.1.2)
  exact not_lt_of_ge hle htsum_lt

/-! ### Section 3: Rank-one and product density formulas -/

lemma rank_one_prod_identity {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (by
      classical
      exact ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2), (f (x ij.1) * f (x ij.2))) =
    ∏ v : Fin n, (f (x v)) ^ Nat.card (G.neighborSet v) := by
  classical
  set E := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)
  rw [Finset.prod_mul_distrib]
  have h1 :
      ∏ ij ∈ E, f (x ij.1) =
        ∏ v : Fin n, (f (x v)) ^ (E.filter (fun ij => ij.1 = v)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.prod_congr rfl
    intro v _
    rw [Finset.prod_congr rfl (fun ij hij => by
      have := (Finset.mem_filter.mp hij).2
      rw [this])]
    simp
  have h2 :
      ∏ ij ∈ E, f (x ij.2) =
        ∏ v : Fin n, (f (x v)) ^ (E.filter (fun ij => ij.2 = v)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.prod_congr rfl
    intro v _
    rw [Finset.prod_congr rfl (fun ij hij => by
      have := (Finset.mem_filter.mp hij).2
      rw [this])]
    simp
  rw [h1, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← pow_add]
  congr 1
  have hcard1 :
      (E.filter (fun ij => ij.1 = v)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun w => v < w ∧ G.Adj v w)).card := by
    refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
    · intro ij hij
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rcases hij with ⟨⟨hlt, hadj⟩, rfl⟩
      exact ⟨hlt, hadj⟩
    · intro ij₁ hij₁ ij₂ hij₂ heq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
      exact Prod.ext (hij₁.2.trans hij₂.2.symm) heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(v, w), by simp [E, hw.1, hw.2], rfl⟩
  have hcard2 :
      (E.filter (fun ij => ij.2 = v)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun w => w < v ∧ G.Adj v w)).card := by
    refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
    · intro ij hij
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rcases hij with ⟨⟨hlt, hadj⟩, rfl⟩
      exact ⟨hlt, hadj.symm⟩
    · intro ij₁ hij₁ ij₂ hij₂ heq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
      exact Prod.ext heq (hij₁.2.trans hij₂.2.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(w, v), by simp [E, hw.1, hw.2.symm], rfl⟩
  rw [hcard1, hcard2, ← Finset.card_union_of_disjoint]
  · have hunion :
        (Finset.univ.filter (fun w => v < w ∧ G.Adj v w)) ∪
          (Finset.univ.filter (fun w => w < v ∧ G.Adj v w)) =
        Finset.univ.filter (fun w => G.Adj v w) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hgt, h⟩
    rw [hunion, Nat.card_eq_fintype_card]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun w => ⟨w.1, by
          have := (Finset.mem_filter.mp w.2).2
          exact this⟩
        invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact not_lt_of_gt hw1.1 hw2.1

lemma density_rank_one (n : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) :
    density G (fun z => f z.1 * f z.2) =
      ∏ v : Fin n, ∫ x, (f x) ^ Nat.card (G.neighborSet v) ∂unitLaw := by
  dsimp [density, sampleLaw]
  simp_rw [rank_one_prod_identity G f]
  exact integral_fintype_prod_eq_prod
    (fun (v : Fin n) (x : ℝ) => (f x) ^ Nat.card (G.neighborSet v))

lemma integral_pow_unitLaw (d : ℕ) :
    ∫ x : ℝ, x ^ d ∂unitLaw = 1 / ((d : ℝ) + 1) := by
  dsimp [unitLaw]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_pow]

lemma density_product_kernel (n : ℕ) (G : SimpleGraph (Fin n)) :
    density G (fun z => z.1 * z.2) =
      ∏ v : Fin n, 1 / ((Nat.card (G.neighborSet v) : ℝ) + 1) := by
  have h := density_rank_one n G id
  simpa [integral_pow_unitLaw] using h

/-! ### Section 4: Bipartite density limit -/

lemma graphon_ae_mem_Icc {W : Kernel} (hW : IsGraphon W) :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [unitLaw_prod_ae_mem] with z ⟨hz1, hz2⟩
  exact (hW.2 z.1 z.2 hz1 hz2).2

lemma essSup_graphon_nonneg {W : Kernel} (hW : IsGraphon W) :
    0 ≤ essSup W (unitLaw.prod unitLaw) := by
  rw [essSup_eq_sInf]
  refine le_csInf ?_ fun a ha => ?_
  · refine ⟨1, ?_⟩
    have hae : ∀ᵐ z ∂(unitLaw.prod unitLaw), ¬ (1 < W z) := by
      filter_upwards [graphon_ae_mem_Icc hW] with z hz using not_lt.mpr hz.2
    simpa using ae_iff.mp hae
  · by_contra hlt
    push Not at hlt
    have hsub : {z : ℝ × ℝ | 0 ≤ W z} ⊆ {z : ℝ × ℝ | a < W z} :=
      fun z hz => lt_of_lt_of_le hlt hz
    have h1 : (unitLaw.prod unitLaw) {z : ℝ × ℝ | 0 ≤ W z} = 1 := by
      rw [← measure_univ (μ := unitLaw.prod unitLaw)]
      refine measure_congr ?_
      filter_upwards [graphon_ae_mem_Icc hW] with z hz
      exact propext (iff_true_intro hz.1)
    have hle := measure_mono (μ := unitLaw.prod unitLaw) hsub
    rw [h1, ha] at hle
    exact absurd hle (by simp)

lemma essSup_graphon_le_one {W : Kernel} (hW : IsGraphon W) :
    essSup W (unitLaw.prod unitLaw) ≤ 1 := by
  rw [essSup_eq_sInf]
  refine csInf_le ?_ ?_
  · refine ⟨0, fun a ha => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {z : ℝ × ℝ | 0 ≤ W z} ⊆ {z : ℝ × ℝ | a < W z} :=
      fun z hz => lt_of_lt_of_le hlt hz
    have h1 : (unitLaw.prod unitLaw) {z : ℝ × ℝ | 0 ≤ W z} = 1 := by
      rw [← measure_univ (μ := unitLaw.prod unitLaw)]
      refine measure_congr ?_
      filter_upwards [graphon_ae_mem_Icc hW] with z hz
      exact propext (iff_true_intro hz.1)
    have hle := measure_mono (μ := unitLaw.prod unitLaw) hsub
    rw [h1, ha] at hle
    exact absurd hle (by simp)
  · have hae : ∀ᵐ z ∂(unitLaw.prod unitLaw), ¬ (1 < W z) := by
      filter_upwards [graphon_ae_mem_Icc hW] with z hz using not_lt.mpr hz.2
    simpa using ae_iff.mp hae

lemma graphon_ae_le_essSup {W : Kernel} (hW : IsGraphon W) :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ≤ essSup W (unitLaw.prod unitLaw) := by
  refine ae_le_essSup ?_
  exact ⟨1, by filter_upwards [graphon_ae_mem_Icc hW] with z hz using hz.2⟩

lemma bipartite_integrand_measurable {W : Kernel} (hW : IsGraphon W)
    (omitMatching : Bool) (n : ℕ) :
    Measurable fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, ∏ j : Fin n,
        if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j) := by
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  by_cases h : omitMatching && decide (i = j)
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hW.1.comp ((measurable_pi_apply i).comp measurable_fst |>.prodMk
      ((measurable_pi_apply j).comp measurable_snd))

lemma bipartiteDensity_nonneg {W : Kernel} (hW : IsGraphon W)
    (omitMatching : Bool) (n : ℕ) :
    0 ≤ bipartiteDensity omitMatching W n := by
  dsimp [bipartiteDensity]
  refine integral_nonneg_of_ae ?_
  have hall : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
      ∀ i j : Fin n, 0 ≤ W (xy.1 i, xy.2 j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hmp := measurePreserving_bipartite_eval unitLaw unitLaw i j
    have h0 : ∀ᵐ z ∂(unitLaw.prod unitLaw), 0 ≤ W z := by
      filter_upwards [graphon_ae_mem_Icc hW] with z hz using hz.1
    exact hmp.quasiMeasurePreserving.ae h0
  filter_upwards [hall] with xy hxy
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · norm_num
  · exact hxy i j

lemma bipartiteDensity_false_le_true {W : Kernel} (hW : IsGraphon W) (n : ℕ) :
    bipartiteDensity false W n ≤ bipartiteDensity true W n := by
  dsimp [bipartiteDensity]
  have hall : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
      ∀ i j : Fin n, W (xy.1 i, xy.2 j) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_bipartite_eval unitLaw unitLaw i j).quasiMeasurePreserving.ae
      (graphon_ae_mem_Icc hW)
  have hint_false : Integrable
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j))
      ((sampleLaw n).prod (sampleLaw n)) := by
    refine Integrable.of_bound
      (by simpa using (bipartite_integrand_measurable hW false n).aestronglyMeasurable) 1 ?_
    filter_upwards [hall] with xy hxy
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun j _ => (hxy i j).1)]
    exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (hxy i j).1)
      (fun i _ => Finset.prod_le_one (fun j _ => (hxy i j).1) (fun j _ => (hxy i j).2))
  have hint_true : Integrable
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ i : Fin n, ∏ j : Fin n,
          if true && decide (i = j) then 1 else W (xy.1 i, xy.2 j))
      ((sampleLaw n).prod (sampleLaw n)) := by
    refine Integrable.of_bound
      (bipartite_integrand_measurable hW true n).aestronglyMeasurable 1 ?_
    filter_upwards [hall] with xy hxy
    have hnn : 0 ≤ ∏ i : Fin n, ∏ j : Fin n,
        if true && decide (i = j) then 1 else W (xy.1 i, xy.2 j) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs
        · norm_num
        · exact (hxy i j).1
    rw [Real.norm_of_nonneg hnn]
    refine Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs
      · norm_num
      · exact (hxy i j).1) (fun i _ => Finset.prod_le_one (fun j _ => by
        split_ifs
        · norm_num
        · exact (hxy i j).1) (fun j _ => by
          split_ifs
          · norm_num
          · exact (hxy i j).2))
  refine integral_mono_ae (by simpa using hint_false) hint_true ?_
  filter_upwards [hall] with xy hxy
  refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => by
    simpa using (hxy i j).1) (fun i _ => Finset.prod_le_prod (fun j _ => by
      simpa using (hxy i j).1) (fun j _ => ?_))
  by_cases hij : i = j
  · subst hij
    simp [(hxy i i).2]
  · simp [hij]

lemma bipartiteDensity_le_essSup_pow {W : Kernel} (hW : IsGraphon W)
    (omitMatching : Bool) (n : ℕ) :
    bipartiteDensity omitMatching W n ≤
      (essSup W (unitLaw.prod unitLaw)) ^ (n * n - n) := by
  set M := essSup W (unitLaw.prod unitLaw)
  have hM0 : 0 ≤ M := essSup_graphon_nonneg hW
  have hM1 : M ≤ 1 := essSup_graphon_le_one hW
  have hall : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
      ∀ i j : Fin n, 0 ≤ W (xy.1 i, xy.2 j) ∧ W (xy.1 i, xy.2 j) ≤ M := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hmp := measurePreserving_bipartite_eval unitLaw unitLaw i j
    have hpair : ∀ᵐ z ∂(unitLaw.prod unitLaw), 0 ≤ W z ∧ W z ≤ M := by
      filter_upwards [graphon_ae_mem_Icc hW, graphon_ae_le_essSup hW] with z hz1 hz2
      exact ⟨hz1.1, hz2⟩
    exact hmp.quasiMeasurePreserving.ae hpair
  have hint : Integrable
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∏ i : Fin n, ∏ j : Fin n,
          if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j))
      ((sampleLaw n).prod (sampleLaw n)) := by
    refine Integrable.of_bound
      (bipartite_integrand_measurable hW omitMatching n).aestronglyMeasurable 1 ?_
    filter_upwards [hall] with xy hxy
    have hnn : 0 ≤ ∏ i : Fin n, ∏ j : Fin n,
        if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs
        · norm_num
        · exact (hxy i j).1
    rw [Real.norm_of_nonneg hnn]
    refine Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs
      · norm_num
      · exact (hxy i j).1) (fun i _ => Finset.prod_le_one (fun j _ => by
        split_ifs
        · norm_num
        · exact (hxy i j).1) (fun j _ => by
          split_ifs
          · norm_num
          · exact (hxy i j).2.trans hM1))
  dsimp [bipartiteDensity]
  calc ∫ xy, ∏ i : Fin n, ∏ j : Fin n,
        (if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j))
        ∂((sampleLaw n).prod (sampleLaw n))
      ≤ ∫ _xy : (Fin n → ℝ) × (Fin n → ℝ), M ^ (n * n - n)
        ∂((sampleLaw n).prod (sampleLaw n)) := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hall] with xy hxy
        have hstep1 :
            ∏ i : Fin n, ∏ j : Fin n,
              (if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j)) ≤
            ∏ i : Fin n, ∏ j : Fin n, (if i = j then (1 : ℝ) else M) := by
          refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => by
            split_ifs
            · norm_num
            · exact (hxy i j).1) (fun i _ => Finset.prod_le_prod (fun j _ => by
              split_ifs
              · norm_num
              · exact (hxy i j).1) (fun j _ => ?_))
          by_cases hij : i = j
          · simp only [hij, decide_true, Bool.and_true, ↓reduceIte]
            cases omitMatching
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (hxy j j).2.trans hM1
            · simp
          · simp [hij, (hxy i j).2]
        have hstep2 :
            ∏ i : Fin n, ∏ j : Fin n, (if i = j then (1 : ℝ) else M) = M ^ (n * n - n) := by
          have hrow : ∀ i : Fin n, ∏ j : Fin n, (if i = j then (1 : ℝ) else M) = M ^ (n - 1) := by
            intro i
            rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => if i = j then (1 : ℝ) else M)
              (Finset.mem_univ i)]
            simp only [ite_true, one_mul]
            have hconst :
                ∏ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else M) =
                ∏ _j ∈ Finset.univ.erase i, M := by
              refine Finset.prod_congr rfl fun j hj => ?_
              simp [Ne.symm (Finset.ne_of_mem_erase hj)]
            rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
          congr 1
          cases n with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
        exact hstep1.trans_eq hstep2
    _ = M ^ (n * n - n) := by simp

lemma sidorenko_bipartite_lower {μ₀ μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (∫ z, g z ∂(μ₀.prod μ₁)) ^ (n * n) ≤
      ∫ xy, (∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j))
        ∂((Measure.pi fun _ : Fin n => μ₀).prod (Measure.pi fun _ : Fin n => μ₁)) := by
  let P₀ := Measure.pi (fun _ : Fin n => μ₀)
  let P₁ := Measure.pi (fun _ : Fin n => μ₁)
  haveI : IsProbabilityMeasure P₀ := by dsimp [P₀]; infer_instance
  haveI : IsProbabilityMeasure P₁ := by dsimp [P₁]; infer_instance
  have hprod_meas : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j)) :=
    Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
      hg_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hprod_int : Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j)) (P₀.prod P₁) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (Eventually.of_forall fun xy => ?_)
    have hnn : 0 ≤ ∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (hg_bdd _).1
    rw [Real.norm_of_nonneg hnn]
    exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (hg_bdd _).1)
      (fun i _ => Finset.prod_le_one (fun j _ => (hg_bdd _).1) (fun j _ => (hg_bdd _).2))
  have hstep1 :
      ∫ xy, (∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j)) ∂(P₀.prod P₁) =
        ∫ x, (∫ y, (∏ i : Fin n, g (x i, y)) ∂μ₁) ^ n ∂P₀ := by
    rw [MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hswap : (fun y : Fin n → ℝ => ∏ i : Fin n, ∏ j : Fin n, g (x i, y j)) =
        (fun y : Fin n → ℝ => ∏ j : Fin n, (∏ i : Fin n, g (x i, y j))) := by
      ext y; exact Finset.prod_comm
    rw [hswap]
    simpa [P₁] using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ₁)
      (fun y : ℝ => ∏ i : Fin n, g (x i, y))
  -- Apply Jensen for t ↦ t ^ n on [0, ∞) to P₀
  let φ : (Fin n → ℝ) → ℝ := fun x => ∫ y, (∏ i : Fin n, g (x i, y)) ∂μ₁
  have hφ_meas : Measurable φ :=
    (Finset.measurable_prod _ fun i _ =>
      hg_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    ).stronglyMeasurable.integral_prod_right'.measurable
  have hφ_bdd : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨integral_nonneg fun y => Finset.prod_nonneg fun i _ => (hg_bdd _).1, ?_⟩
    calc φ x ≤ ∫ _y : ℝ, (1 : ℝ) ∂μ₁ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
            Finset.prod_nonneg fun i _ => (hg_bdd _).1) (integrable_const 1)
            (Eventually.of_forall fun y =>
              Finset.prod_le_one (fun i _ => (hg_bdd _).1) (fun i _ => (hg_bdd _).2))
      _ = 1 := by simp
  have hφ_int : Integrable φ P₀ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hφ_bdd x).1]; exact (hφ_bdd x).2)
  have hφn_int : Integrable (fun x => (φ x) ^ n) P₀ :=
    Integrable.of_bound (hφ_meas.pow_const n).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (hφ_bdd x).1 n)]
      exact pow_le_one₀ (hφ_bdd x).1 (hφ_bdd x).2)
  have hjensen1 : (∫ x, φ x ∂P₀) ^ n ≤ ∫ x, (φ x) ^ n ∂P₀ :=
    (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
      (Eventually.of_forall fun x => (hφ_bdd x).1) hφ_int hφn_int
  -- Fubini on ∫ x, φ x ∂P₀
  have hfub_int : Integrable (fun xy : (Fin n → ℝ) × ℝ => ∏ i : Fin n, g (xy.1 i, xy.2))
      (P₀.prod μ₁) := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun i _ =>
        hg_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
      ).aestronglyMeasurable 1 (Eventually.of_forall fun xy => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (hg_bdd _).1)]
    exact Finset.prod_le_one (fun i _ => (hg_bdd _).1) (fun i _ => (hg_bdd _).2)
  have hstep2 :
      ∫ x, φ x ∂P₀ = ∫ y, (∫ x, g (x, y) ∂μ₀) ^ n ∂μ₁ := by
    calc ∫ x, φ x ∂P₀
        = ∫ xy, (∏ i : Fin n, g (xy.1 i, xy.2)) ∂(P₀.prod μ₁) :=
          (MeasureTheory.integral_prod _ hfub_int).symm
      _ = ∫ y, ∫ x, (∏ i : Fin n, g (x i, y)) ∂P₀ ∂μ₁ :=
          MeasureTheory.integral_prod_symm _ hfub_int
      _ = ∫ y, (∫ x, g (x, y) ∂μ₀) ^ n ∂μ₁ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simpa [P₀] using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ₀)
            (fun x : ℝ => g (x, y))
  -- Apply Jensen for t ↦ t ^ n on [0, ∞) to μ₁
  let ψ : ℝ → ℝ := fun y => ∫ x, g (x, y) ∂μ₀
  have hψ_meas : Measurable ψ :=
    hg_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hψ_bdd : ∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y
    refine ⟨integral_nonneg fun x => (hg_bdd _).1, ?_⟩
    calc ψ y ≤ ∫ _x : ℝ, (1 : ℝ) ∂μ₀ :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => (hg_bdd _).1) (integrable_const 1)
            (Eventually.of_forall fun x => (hg_bdd _).2)
      _ = 1 := by simp
  have hψ_int : Integrable ψ μ₁ :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hψ_bdd y).1]; exact (hψ_bdd y).2)
  have hψn_int : Integrable (fun y => (ψ y) ^ n) μ₁ :=
    Integrable.of_bound (hψ_meas.pow_const n).aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (pow_nonneg (hψ_bdd y).1 n)]
      exact pow_le_one₀ (hψ_bdd y).1 (hψ_bdd y).2)
  have hjensen2 : (∫ y, ψ y ∂μ₁) ^ n ≤ ∫ y, (ψ y) ^ n ∂μ₁ :=
    (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
      (Eventually.of_forall fun y => (hψ_bdd y).1) hψ_int hψn_int
  have hψ_eq : ∫ y, ψ y ∂μ₁ = ∫ z, g z ∂(μ₀.prod μ₁) := by
    have hg_int : Integrable g (μ₀.prod μ₁) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hg_bdd z).1]; exact (hg_bdd z).2)
    exact (MeasureTheory.integral_prod_symm g hg_int).symm
  have hnonneg : 0 ≤ (∫ y, ψ y ∂μ₁) ^ n := pow_nonneg (integral_nonneg fun y => (hψ_bdd y).1) n
  calc (∫ z, g z ∂(μ₀.prod μ₁)) ^ (n * n)
      = ((∫ y, ψ y ∂μ₁) ^ n) ^ n := by rw [← hψ_eq, pow_mul]
    _ ≤ (∫ y, (ψ y) ^ n ∂μ₁) ^ n := pow_le_pow_left₀ hnonneg hjensen2 n
    _ = (∫ x, φ x ∂P₀) ^ n := by rw [← hstep2]
    _ ≤ ∫ x, (φ x) ^ n ∂P₀ := hjensen1
    _ = ∫ xy, (∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j)) ∂(P₀.prod P₁) := hstep1.symm

lemma tendsto_bipartiteDensity {W : Kernel} (hW : IsGraphon W) (omitMatching : Bool) :
    Tendsto (fun n : ℕ => (bipartiteDensity omitMatching W n) ^ (1 / (n : ℝ) ^ 2))
      atTop (𝓝 (essSup W (unitLaw.prod unitLaw))) := by
  set M := essSup W (unitLaw.prod unitLaw)
  have hM0 : 0 ≤ M := essSup_graphon_nonneg hW
  have hM1 : M ≤ 1 := essSup_graphon_le_one hW
  by_cases hM_zero : M = 0
  · rw [hM_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hbd0 : bipartiteDensity omitMatching W n = 0 := by
      refine le_antisymm ?_ (bipartiteDensity_nonneg hW omitMatching n)
      have hle := bipartiteDensity_le_essSup_pow hW omitMatching n
      have hpos : 0 < n * n - n := Nat.sub_pos_of_lt (by nlinarith)
      rw [show essSup W (unitLaw.prod unitLaw) = 0 from hM_zero, zero_pow hpos.ne'] at hle
      exact hle
    have hpow_ne : (1 / (n : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hbd0, Real.zero_rpow hpow_ne]
  have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound eventually: M ^ (1 - 1 / n) < M + ε
  have hupper_tendsto : Tendsto (fun n : ℕ => M ^ (1 - 1 / (n : ℝ))) atTop (𝓝 M) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    have hcomp : Tendsto (fun n : ℕ => M ^ ((1 : ℝ) - 1 / (n : ℝ))) atTop (𝓝 (M ^ (1 : ℝ))) :=
      (Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp h1
    simpa [Real.rpow_one] using hcomp
  have hupper_ev : ∀ᶠ n : ℕ in atTop,
      (bipartiteDensity omitMatching W n) ^ (1 / (n : ℝ) ^ 2) < M + ε := by
    filter_upwards [eventually_ge_atTop 2,
      hupper_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right M hε))] with n hn hlt
    have hnn : 0 ≤ bipartiteDensity omitMatching W n := bipartiteDensity_nonneg hW omitMatching n
    have hle := bipartiteDensity_le_essSup_pow hW omitMatching n
    have hexp_pos : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hpow_le : (bipartiteDensity omitMatching W n) ^ (1 / (n : ℝ) ^ 2) ≤
        (M ^ (n * n - n)) ^ (1 / (n : ℝ) ^ 2) :=
      Real.rpow_le_rpow hnn hle hexp_pos
    have hpow_eq : (M ^ (n * n - n)) ^ (1 / (n : ℝ) ^ 2) = M ^ (1 - 1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]
      congr 1
      have hle_nat : n ≤ n * n := by nlinarith
      rw [Nat.cast_sub hle_nat, Nat.cast_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    exact lt_of_le_of_lt (hpow_le.trans_eq hpow_eq) hlt
  -- Lower bound eventually: M - ε < (bipartiteDensity omitMatching W n) ^ (1 / n^2)
  have hlower_ev : ∀ᶠ n : ℕ in atTop,
      M - ε < (bipartiteDensity omitMatching W n) ^ (1 / (n : ℝ) ^ 2) := by
    let d : ℝ := min (ε / 4) (M / 4)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    let c : ℝ := M - d
    have hc_pos : 0 < c := by
      have : d ≤ M / 4 := min_le_right _ _
      dsimp only [c]
      linarith
    have hc_lt : c < M := by
      dsimp only [c]
      linarith
    let η : ℝ := min (ε / (4 * M)) (1 / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hcη_gt : M - ε < c * (1 - η) := by
      have hd_le : d ≤ ε / 4 := min_le_left _ _
      have hη_le : η ≤ ε / (4 * M) := min_le_left _ _
      have hMη : M * η ≤ ε / 4 := by
        calc M * η ≤ M * (ε / (4 * M)) := by gcongr
          _ = ε / 4 := by field_simp [hM_pos.ne']
      have hcη : c * η ≤ M * η := by gcongr
      dsimp only [c]
      nlinarith
    have hmeas_pos : 0 < (unitLaw.prod unitLaw) {z : ℝ × ℝ | c < W z} := by
      rw [pos_iff_ne_zero]
      intro hzero
      have hM_le : M ≤ c := by
        rw [show M = essSup W (unitLaw.prod unitLaw) from rfl, essSup_eq_sInf]
        refine csInf_le ?_ hzero
        refine ⟨0, fun a ha => ?_⟩
        by_contra hlt
        push_neg at hlt
        have hsub : {z : ℝ × ℝ | 0 ≤ W z} ⊆ {z : ℝ × ℝ | a < W z} :=
          fun z hz => lt_of_lt_of_le hlt hz
        have h1 : (unitLaw.prod unitLaw) {z : ℝ × ℝ | 0 ≤ W z} = 1 := by
          rw [← measure_univ (μ := unitLaw.prod unitLaw)]
          refine measure_congr ?_
          filter_upwards [graphon_ae_mem_Icc hW] with z hz
          exact propext (iff_true_intro hz.1)
        have hle := measure_mono (μ := unitLaw.prod unitLaw) hsub
        rw [h1, ha] at hle
        exact absurd hle (by simp)
      linarith
    let A : Set (Fin 2 → ℝ) :=
      {x | (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1) ∧ c ≤ W (x 0, x 1)}
    have hAm : MeasurableSet A := by
      have h1 : MeasurableSet {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by
        simpa [Set.pi] using MeasurableSet.univ_pi fun _ : Fin 2 => measurableSet_Icc (a := (0 : ℝ)) (b := 1)
      have h2 : MeasurableSet {x : Fin 2 → ℝ | c ≤ W (x 0, x 1)} :=
        measurableSet_le measurable_const
          (hW.1.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
      exact h1.inter h2
    have hAsub : A ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1 :=
      fun x hx i _ => hx.1 i
    have hApos : 0 < volume A := by
      have hmp := measurePreserving_pair_eval (fun _ : Fin 2 => unitLaw) (by decide : (0 : Fin 2) ≠ 1)
      have hvolA : volume A = sampleLaw 2 {x : Fin 2 → ℝ | c ≤ W (x 0, x 1)} := by
        have hmeas_cW : MeasurableSet {x : Fin 2 → ℝ | c ≤ W (x 0, x 1)} :=
          measurableSet_le measurable_const
            (hW.1.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
        rw [sampleLaw_eq_volume_restrict, Measure.restrict_apply hmeas_cW]
        congr 1
        ext x
        simp only [A, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          forall_true_left, and_comm]
      rw [hvolA]
      dsimp [sampleLaw]
      have hpre :
          (fun x : Fin 2 → ℝ => (x 0, x 1)) ⁻¹' {z : ℝ × ℝ | c ≤ W z} =
            {x : Fin 2 → ℝ | c ≤ W (x 0, x 1)} := rfl
      rw [← hpre, hmp.measure_preimage (measurableSet_le measurable_const hW.1).nullMeasurableSet]
      exact lt_of_lt_of_le hmeas_pos
        (measure_mono (μ := unitLaw.prod unitLaw) fun z (hz : c < W z) => le_of_lt hz)
    rcases exists_dyadic_cube_density hAm hAsub hApos hη_pos hη_lt_one with ⟨m, a, hdens⟩
    let r : ℝ := (1 : ℝ) / (2 : ℝ) ^ m
    have hr_pos : 0 < r := by positivity
    let I0 : Set ℝ := Set.Ico ((a 0 : ℝ) / (2 : ℝ) ^ m) (((a 0 : ℝ) + 1) / (2 : ℝ) ^ m)
    let I1 : Set ℝ := Set.Ico ((a 1 : ℝ) / (2 : ℝ) ^ m) (((a 1 : ℝ) + 1) / (2 : ℝ) ^ m)
    have hI0_sub : I0 ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      refine ⟨le_trans (by positivity) ht.1, le_of_lt (lt_of_lt_of_le ht.2 ?_)⟩
      rw [div_le_one h2m]
      exact_mod_cast Nat.succ_le_of_lt (a 0).isLt
    have hI1_sub : I1 ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      refine ⟨le_trans (by positivity) ht.1, le_of_lt (lt_of_lt_of_le ht.2 ?_)⟩
      rw [div_le_one h2m]
      exact_mod_cast Nat.succ_le_of_lt (a 1).isLt
    have hI0_vol : unitLaw I0 = ENNReal.ofReal r := by
      rw [unitLaw, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hI0_sub,
        Real.volume_Ico]
      congr 1; dsimp [r]; ring
    have hI1_vol : unitLaw I1 = ENNReal.ofReal r := by
      rw [unitLaw, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hI1_sub,
        Real.volume_Ico]
      congr 1; dsimp [r]; ring
    let μ0 : Measure ℝ := (ENNReal.ofReal r)⁻¹ • unitLaw.restrict I0
    let μ1 : Measure ℝ := (ENNReal.ofReal r)⁻¹ • unitLaw.restrict I1
    have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
      simp only [μ0, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hI0_vol]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top⟩
    have hμ1_prob : IsProbabilityMeasure μ1 := ⟨by
      simp only [μ1, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hI1_vol]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top⟩
    have hμ0_le : ENNReal.ofReal r • μ0 ≤ unitLaw := by
      dsimp [μ0]
      rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top, one_smul]
      exact Measure.restrict_le_self
    have hμ1_le : ENNReal.ofReal r • μ1 ≤ unitLaw := by
      dsimp [μ1]
      rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top, one_smul]
      exact Measure.restrict_le_self
    -- Show ∫ g d(μ0 × μ1) ≥ 1 - η where g = 1_{c ≤ W}
    let g : ℝ × ℝ → ℝ := fun z => if c ≤ W z then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_le measurable_const hW.1) measurable_const measurable_const
    have hg_bdd : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
      dsimp [g]; split_ifs <;> norm_num
    have hg_int_ge : 1 - η ≤ ∫ z, g z ∂(μ0.prod μ1) := by
      have hg_ind : g = Set.indicator {z : ℝ × ℝ | c ≤ W z} (fun _ => (1 : ℝ)) := by
        ext z; simp [g, Set.indicator]
      rw [hg_ind, integral_indicator_const _ (measurableSet_le measurable_const hW.1),
        smul_eq_mul, mul_one]
      have hprod_meas_eq :
          (μ0.prod μ1) {z : ℝ × ℝ | c ≤ W z} =
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) * volume (A ∩ dyadicCube 2 m a) := by
        have hmp := measurePreserving_pair_eval (fun _ : Fin 2 => unitLaw)
          (by decide : (0 : Fin 2) ≠ 1)
        have hprod_smul :
            μ0.prod μ1 =
              ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) •
                (unitLaw.restrict I0).prod (unitLaw.restrict I1) := by
          dsimp [μ0, μ1]
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        rw [hprod_smul, Measure.smul_apply, smul_eq_mul]
        congr 1
        rw [Measure.prod_restrict, Measure.restrict_apply (measurableSet_le measurable_const hW.1)]
        have hpre :
            (fun x : Fin 2 → ℝ => (x 0, x 1)) ⁻¹' ({z : ℝ × ℝ | c ≤ W z} ∩ I0 ×ˢ I1) =
              A ∩ dyadicCube 2 m a := by
          ext x
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_prod, A,
            dyadicCube, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor
          · rintro ⟨hcW, h0, h1⟩
            refine ⟨⟨fun i => ?_, hcW⟩, fun i => ?_⟩
            · fin_cases i
              · exact hI0_sub h0
              · exact hI1_sub h1
            · fin_cases i
              · exact h0
              · exact h1
          · rintro ⟨⟨_, hcW⟩, hcube⟩
            exact ⟨hcW, hcube 0, hcube 1⟩
        rw [← hmp.measure_preimage
          ((measurableSet_le measurable_const hW.1).inter (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet,
          hpre]
        change sampleLaw 2 (A ∩ dyadicCube 2 m a) = volume (A ∩ dyadicCube 2 m a)
        rw [sampleLaw_eq_volume_restrict, Measure.restrict_apply
            (hAm.inter (dyadicCube_measurableSet 2 m a)),
          Set.inter_eq_left.mpr (Set.inter_subset_left.trans hAsub)]
      rw [Measure.real, hprod_meas_eq]
      have hvol_cube : volume (dyadicCube 2 m a) = ENNReal.ofReal r * ENNReal.ofReal r := by
        rw [volume_dyadicCube, pow_two]
      have hge_enn : ENNReal.ofReal (1 - η) ≤
          ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) * volume (A ∩ dyadicCube 2 m a) := by
        have hlt := hdens
        rw [hvol_cube] at hlt
        have hmul :
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) *
              (ENNReal.ofReal (1 - η) * (ENNReal.ofReal r * ENNReal.ofReal r)) ≤
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) *
              volume (A ∩ dyadicCube 2 m a) := by
          gcongr
        have hcancel :
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) *
              (ENNReal.ofReal (1 - η) * (ENNReal.ofReal r * ENNReal.ofReal r)) =
            ENNReal.ofReal (1 - η) := by
          have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
          have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
          calc ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) *
                (ENNReal.ofReal (1 - η) * (ENNReal.ofReal r * ENNReal.ofReal r))
              = ENNReal.ofReal (1 - η) *
                  (((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r) *
                   ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r)) := by ring
            _ = ENNReal.ofReal (1 - η) * (1 * 1) := by
                rw [ENNReal.inv_mul_cancel hr0 hrtop]
            _ = ENNReal.ofReal (1 - η) := by simp
        rwa [hcancel] at hmul
      have hfin : ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) *
          volume (A ∩ dyadicCube 2 m a) ≠ ⊤ := by
        rw [← hprod_meas_eq]
        exact measure_ne_top (μ0.prod μ1) _
      have htoReal := ENNReal.toReal_mono hfin hge_enn
      rwa [ENNReal.toReal_ofReal (by linarith)] at htoReal
    -- Now lower bound bipartiteDensity for every n ≥ 1
    have hlower_tendsto :
        Tendsto (fun n : ℕ => r ^ (2 / (n : ℝ)) * (c * (1 - η)))
          atTop (𝓝 (c * (1 - η))) := by
      have h2n : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hr_tend : Tendsto (fun n : ℕ => r ^ ((2 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        have hcomp : Tendsto (fun n : ℕ => r ^ ((2 : ℝ) / (n : ℝ))) atTop (𝓝 (r ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hr_pos.ne').tendsto.comp h2n
        simpa [Real.rpow_zero] using hcomp
      simpa [one_mul] using hr_tend.mul tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1,
      hlower_tendsto.eventually (lt_mem_nhds hcη_gt)] with n hn hgt
    have hbd_ge :
        r ^ (2 * n) * (c * (1 - η)) ^ (n * n) ≤ bipartiteDensity omitMatching W n := by
      have hfalse_le : bipartiteDensity false W n ≤ bipartiteDensity omitMatching W n := by
        cases omitMatching
        · exact le_rfl
        · exact bipartiteDensity_false_le_true hW n
      refine le_trans ?_ hfalse_le
      let P0 := Measure.pi (fun _ : Fin n => μ0)
      let P1 := Measure.pi (fun _ : Fin n => μ1)
      have hP0_le : (ENNReal.ofReal r) ^ n • P0 ≤ sampleLaw n := by
        have : IsFiniteMeasure (ENNReal.ofReal r • μ0) := ⟨by simp [Measure.smul_apply]⟩
        rw [← measure_pi_smul_const (ENNReal.ofReal r) μ0 ENNReal.ofReal_ne_top]
        exact measure_pi_mono (fun _ => hμ0_le)
      have hP1_le : (ENNReal.ofReal r) ^ n • P1 ≤ sampleLaw n := by
        have : IsFiniteMeasure (ENNReal.ofReal r • μ1) := ⟨by simp [Measure.smul_apply]⟩
        rw [← measure_pi_smul_const (ENNReal.ofReal r) μ1 ENNReal.ofReal_ne_top]
        exact measure_pi_mono (fun _ => hμ1_le)
      have hP_le :
          ((ENNReal.ofReal r) ^ n * (ENNReal.ofReal r) ^ n) • (P0.prod P1) ≤
            (sampleLaw n).prod (sampleLaw n) := by
        rw [← smul_smul, ← Measure.prod_smul_right, ← Measure.prod_smul_left]
        exact Measure.prod_mono hP0_le hP1_le
      have hW_int : Integrable
          (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j))
          ((sampleLaw n).prod (sampleLaw n)) := by
        have hall : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
            ∀ i j : Fin n, W (xy.1 i, xy.2 j) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
          exact (measurePreserving_bipartite_eval unitLaw unitLaw i j).quasiMeasurePreserving.ae
            (graphon_ae_mem_Icc hW)
        refine Integrable.of_bound
          (by simpa using (bipartite_integrand_measurable hW false n).aestronglyMeasurable) 1 ?_
        filter_upwards [hall] with xy hxy
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
          Finset.prod_nonneg fun j _ => (hxy i j).1)]
        exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (hxy i j).1)
          (fun i _ => Finset.prod_le_one (fun j _ => (hxy i j).1) (fun j _ => (hxy i j).2))
      have hW_nonneg : 0 ≤ᵐ[(sampleLaw n).prod (sampleLaw n)]
          (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)) := by
        have hall : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
            ∀ i j : Fin n, 0 ≤ W (xy.1 i, xy.2 j) := by
          have h0 : ∀ᵐ z ∂(unitLaw.prod unitLaw), 0 ≤ W z := by
            filter_upwards [graphon_ae_mem_Icc hW] with z hz using hz.1
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
          exact (measurePreserving_bipartite_eval unitLaw unitLaw i j).quasiMeasurePreserving.ae h0
        filter_upwards [hall] with xy hxy
        exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hxy i j
      have hstep_meas := integral_le_of_le_measure hP_le hW_nonneg hW_int
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr_pos.le, ← pow_add, ← two_mul] at hstep_meas
      have hW_ge_cg :
          c ^ (n * n) * ∫ xy, (∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j)) ∂(P0.prod P1) ≤
            ∫ xy, (∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)) ∂(P0.prod P1) := by
        rw [← integral_const_mul]
        have hg_prod_int : Integrable
            (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              c ^ (n * n) * ∏ i : Fin n, ∏ j : Fin n, g (xy.1 i, xy.2 j))
            (P0.prod P1) := by
          refine Integrable.const_mul ?_ _
          refine Integrable.of_bound
            (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
              hg_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
                ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
            1 (Eventually.of_forall fun xy => ?_)
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
            Finset.prod_nonneg fun j _ => (hg_bdd _).1)]
          exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (hg_bdd _).1)
            (fun i _ => Finset.prod_le_one (fun j _ => (hg_bdd _).1) (fun j _ => (hg_bdd _).2))
        have hW_int_P : Integrable
            (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              ∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)) (P0.prod P1) := by
          have hP_ac : P0.prod P1 ≤
              ((ENNReal.ofReal r)⁻¹ ^ n * (ENNReal.ofReal r)⁻¹ ^ n) •
                ((sampleLaw n).prod (sampleLaw n)) := by
            have h1 : P0 ≤ (ENNReal.ofReal r)⁻¹ ^ n • sampleLaw n := by
              have := measure_smul_le_smul (c := (ENNReal.ofReal r)⁻¹ ^ n) hP0_le
              rwa [smul_smul, ← mul_pow,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
                one_pow, one_smul] at this
            have h2 : P1 ≤ (ENNReal.ofReal r)⁻¹ ^ n • sampleLaw n := by
              have := measure_smul_le_smul (c := (ENNReal.ofReal r)⁻¹ ^ n) hP1_le
              rwa [smul_smul, ← mul_pow,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
                one_pow, one_smul] at this
            calc P0.prod P1 ≤ ((ENNReal.ofReal r)⁻¹ ^ n • sampleLaw n).prod
                  ((ENNReal.ofReal r)⁻¹ ^ n • sampleLaw n) := Measure.prod_mono h1 h2
              _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
          refine (hW_int.smul_measure ?_).mono_measure hP_ac
          exact ENNReal.mul_ne_top
            (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr_pos).ne'))
            (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr_pos).ne'))
        have hall_P : ∀ᵐ xy ∂(P0.prod P1), ∀ i j : Fin n, 0 ≤ W (xy.1 i, xy.2 j) := by
          have hP_ac : P0.prod P1 ≪ (sampleLaw n).prod (sampleLaw n) := by
            intro s hs
            have hle := hP_le s
            rw [Measure.smul_apply, smul_eq_mul, hs] at hle
            have hcoef : (ENNReal.ofReal r) ^ n * (ENNReal.ofReal r) ^ n ≠ 0 := by
              exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr_pos).ne')
                (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr_pos).ne')
            exact (mul_eq_zero.mp (le_antisymm hle zero_le')).resolve_left hcoef
          have hall_unit : ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)),
              ∀ i j : Fin n, 0 ≤ W (xy.1 i, xy.2 j) := by
            have h0 : ∀ᵐ z ∂(unitLaw.prod unitLaw), 0 ≤ W z := by
              filter_upwards [graphon_ae_mem_Icc hW] with z hz using hz.1
            rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
            exact (measurePreserving_bipartite_eval unitLaw unitLaw i j).quasiMeasurePreserving.ae h0
          exact hP_ac hall_unit
        refine integral_mono_ae hg_prod_int hW_int_P ?_
        filter_upwards [hall_P] with xy hxy
        have hconst : c ^ (n * n) = ∏ _i : Fin n, ∏ _j : Fin n, c := by
          simp [Finset.prod_const, ← pow_mul]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun i _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hc_pos.le)
          (Finset.prod_nonneg fun _ _ => (hg_bdd _).1)) (fun i _ => ?_)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun j _ => mul_nonneg hc_pos.le (hg_bdd _).1) (fun j _ => ?_)
        dsimp [g]
        split_ifs with h
        · linarith
        · simp [hxy i j]
      have hsid := sidorenko_bipartite_lower (μ₀ := μ0) (μ₁ := μ1) hg_meas hg_bdd n
      have hsid' : (1 - η) ^ (n * n) ≤ (∫ z, g z ∂(μ0.prod μ1)) ^ (n * n) :=
        pow_le_pow_left₀ (by linarith) hg_int_ge (n * n)
      have hcombine : r ^ (2 * n) * (c * (1 - η)) ^ (n * n) ≤
          r ^ (2 * n) * ∫ xy, (∏ i : Fin n, ∏ j : Fin n, W (xy.1 i, xy.2 j)) ∂(P0.prod P1) := by
        rw [mul_pow]
        gcongr
        exact (mul_le_mul_of_nonneg_left (hsid'.trans hsid) (pow_nonneg hc_pos.le _)).trans
          hW_ge_cg
      exact hcombine.trans (by simpa [bipartiteDensity] using hstep_meas)
    have hrpow_le := Real.rpow_le_rpow
      (mul_nonneg (pow_nonneg hr_pos.le _) (pow_nonneg (mul_nonneg hc_pos.le (by linarith)) _))
      hbd_ge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    have hrpow_eq :
        (r ^ (2 * n) * (c * (1 - η)) ^ (n * n)) ^ (1 / (n : ℝ) ^ 2) =
          r ^ (2 / (n : ℝ)) * (c * (1 - η)) := by
      have hcη_nn : 0 ≤ c * (1 - η) := mul_nonneg hc_pos.le (by linarith)
      rw [Real.mul_rpow (pow_nonneg hr_pos.le _) (pow_nonneg hcη_nn _),
        ← Real.rpow_natCast r, ← Real.rpow_natCast (c * (1 - η)),
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hcη_nn]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have h1 : ((2 * n : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) = 2 / (n : ℝ) := by
        push_cast; field_simp [hn_ne]
      have h2 : ((n * n : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) = 1 := by
        push_cast; field_simp [hn_ne]
      rw [h1, h2, Real.rpow_one]
    exact lt_of_lt_of_le hgt (hrpow_eq ▸ hrpow_le)
  rcases eventually_atTop.mp (hupper_ev.and hlower_ev) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hup, hlo⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Section 5: Clique density variational limit -/

def pairsFin (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)

lemma card_pairsFin (n : ℕ) : (pairsFin n).card = n.choose 2 := by
  induction n with
  | zero => simp [pairsFin]
  | succ k ih =>
    have hsplit :
        pairsFin (k + 1) =
          (pairsFin k).map ⟨fun ij => (ij.1.castSucc, ij.2.castSucc), fun a b h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Fin.castSucc_inj.mp h.1) (Fin.castSucc_inj.mp h.2)⟩ ∪
          (Finset.univ : Finset (Fin k)).map ⟨fun i => (i.castSucc, Fin.last k), fun a b h => by
            simp only [Prod.mk.injEq] at h
            exact Fin.castSucc_inj.mp h.1⟩ := by
      ext ⟨i, j⟩
      simp only [pairsFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · refine Fin.lastCases ?_ ?_ j
        · intro hlt
          right
          have hi_ne : i ≠ Fin.last k := ne_of_lt hlt
          exact ⟨i.castPred hi_ne, Prod.ext (Fin.castSucc_castPred i hi_ne) rfl⟩
        · intro j' hlt
          left
          have hi_ne : i ≠ Fin.last k := by
            intro h
            rw [h] at hlt
            exact not_lt_of_ge (Fin.le_last _) hlt
          refine ⟨(i.castPred hi_ne, j'), ?_, Prod.ext (Fin.castSucc_castPred i hi_ne) rfl⟩
          rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred i hi_ne]
          exact hlt
      · rintro (⟨⟨a, b⟩, hab, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact Fin.castSucc_lt_castSucc_iff.mpr hab
        · exact Fin.castSucc_lt_last a
    rw [hsplit, Finset.card_union_of_disjoint]
    · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, ih]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · rw [Finset.disjoint_left]
      intro ij hij1 hij2
      simp only [Finset.mem_map] at hij1 hij2
      rcases hij1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases hij2 with ⟨c, _, hc⟩
      have h2 := congrArg Prod.snd hc
      exact Fin.castSucc_ne_last b h2.symm

lemma density_top_eq (n : ℕ) (W : Kernel) :
    density (⊤ : SimpleGraph (Fin n)) W =
      ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂(sampleLaw n) := by
  dsimp [density, pairsFin]
  congr 1
  ext x
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext ij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact ne_of_lt

lemma cliqueEnergy_bounds {W : Kernel} (hW : IsGraphon W)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_ae : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) :
    Real.log δ ≤ cliqueEnergy W ∧ cliqueEnergy W ≤ 0 ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) →
      Real.log δ ≤ ∫ z, Real.log (W z) ∂(ν.prod ν) ∧
      ∫ z, Real.log (W z) ∂(ν.prod ν) ≤ cliqueEnergy W) := by
  set S : Set ℝ := {e : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧
    e = ∫ z, Real.log (W z) ∂(ν.prod ν)}
  have hmem_bounds : ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) →
      Real.log δ ≤ ∫ z, Real.log (W z) ∂(ν.prod ν) ∧
      ∫ z, Real.log (W z) ∂(ν.prod ν) ≤ 0 := by
    intro ν hν ⟨C, hC_lt_top, hν_le⟩
    have hprod_le : ν.prod ν ≤ (C * C) • (unitLaw.prod unitLaw) := by
      calc ν.prod ν ≤ (C • unitLaw).prod (C • unitLaw) := Measure.prod_mono hν_le hν_le
        _ = (C * C) • (unitLaw.prod unitLaw) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    have hprod_ac : ν.prod ν ≪ unitLaw.prod unitLaw :=
      Measure.absolutelyContinuous_of_le_smul hprod_le
    have hae : ∀ᵐ z ∂(ν.prod ν), δ ≤ W z ∧ W z ≤ 1 := by
      refine hprod_ac ?_
      filter_upwards [hδ_ae, graphon_ae_mem_Icc hW] with z hz1 hz2 using ⟨hz1, hz2.2⟩
    have hlog_ae : ∀ᵐ z ∂(ν.prod ν), Real.log δ ≤ Real.log (W z) ∧ Real.log (W z) ≤ 0 := by
      filter_upwards [hae] with z ⟨h1, h2⟩
      exact ⟨Real.log_le_log hδ_pos h1, Real.log_nonpos (le_trans hδ_pos.le h1) h2⟩
    have hint : Integrable (fun z => Real.log (W z)) (ν.prod ν) := by
      refine Integrable.of_bound (Real.measurable_log.comp hW.1).aestronglyMeasurable |Real.log δ| ?_
      filter_upwards [hlog_ae] with z ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_of_nonpos h2]
      have hneg : Real.log δ ≤ 0 := le_trans h1 h2
      rw [abs_of_nonpos hneg]
      linarith
    constructor
    · calc Real.log δ = ∫ _z : ℝ × ℝ, Real.log δ ∂(ν.prod ν) := by simp
        _ ≤ ∫ z, Real.log (W z) ∂(ν.prod ν) :=
          integral_mono_ae (integrable_const _) hint (hlog_ae.mono fun z hz => hz.1)
    · calc ∫ z, Real.log (W z) ∂(ν.prod ν) ≤ ∫ _z : ℝ × ℝ, (0 : ℝ) ∂(ν.prod ν) :=
          integral_mono_ae hint (integrable_const _) (hlog_ae.mono fun z hz => hz.2)
        _ = 0 := by simp
  have hS_nonempty : S.Nonempty :=
    ⟨∫ z, Real.log (W z) ∂(unitLaw.prod unitLaw), unitLaw, inferInstance,
      ⟨1, ENNReal.one_lt_top, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨0, ?_⟩
    rintro e ⟨ν, hν, hC, rfl⟩
    exact (hmem_bounds ν hν hC).2
  have hM_ge : Real.log δ ≤ cliqueEnergy W := by
    rcases hS_nonempty with ⟨e, he⟩
    rcases he with ⟨ν, hν, hC, rfl⟩
    exact (hmem_bounds ν hν hC).1.trans (le_csSup hS_bdd ⟨ν, hν, hC, rfl⟩)
  have hM_le : cliqueEnergy W ≤ 0 := by
    refine csSup_le hS_nonempty ?_
    rintro e ⟨ν, hν, hC, rfl⟩
    exact (hmem_bounds ν hν hC).2
  refine ⟨hM_ge, hM_le, fun ν hν hC => ⟨(hmem_bounds ν hν hC).1,
    le_csSup hS_bdd ⟨ν, hν, hC, rfl⟩⟩⟩

lemma tendsto_cliqueEnergy {W : Kernel} (hW : IsGraphon W)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) :
    Tendsto (fun n : ℕ =>
      Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ))
      atTop (𝓝 (cliqueEnergy W)) := by
  rcases hδ with ⟨δ, hδ_pos, hδ_ae⟩
  set M := cliqueEnergy W
  have ⟨hM_ge, hM_le, hM_spec⟩ := cliqueEnergy_bounds hW hδ_pos hδ_ae
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: eventually M - ε < log (density ⊤ W) / n.choose 2
  have hlower_ev : ∀ᶠ n : ℕ in atTop,
      M - ε < Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) := by
    set S : Set ℝ := {e : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧
      e = ∫ z, Real.log (W z) ∂(ν.prod ν)}
    have hS_nonempty : S.Nonempty :=
      ⟨∫ z, Real.log (W z) ∂(unitLaw.prod unitLaw), unitLaw, inferInstance,
        ⟨1, ENNReal.one_lt_top, by simp⟩, rfl⟩
    rcases exists_lt_of_lt_csSup hS_nonempty (show M - ε / 2 < M by linarith) with
      ⟨e, ⟨ν, hν_prob, ⟨C, hC_lt_top, hν_le⟩, rfl⟩, he_gt⟩
    let c : ℝ := max C.toReal 1
    have hc_ge_one : 1 ≤ c := le_max_right _ _
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
    have hC_le_c : C ≤ ENNReal.ofReal c := by
      calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC_lt_top.ne).symm
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hν_le_c : ν ≤ ENNReal.ofReal c • unitLaw :=
      hν_le.trans (measure_smul_le_smul_right hC_le_c unitLaw)
    have hinv_le : (ENNReal.ofReal c)⁻¹ • ν ≤ unitLaw := by
      have := measure_smul_le_smul (c := (ENNReal.ofReal c)⁻¹) hν_le_c
      rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne'
        ENNReal.ofReal_ne_top, one_smul] at this
    have hpen_tendsto :
        Tendsto (fun n : ℕ => -((n : ℝ) * Real.log c) / (n.choose 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (-2 * Real.log c) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hsub
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have hn1 : 1 ≤ n := by omega
        have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
        norm_num
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [hch]
      field_simp [hn0, hn1]
    filter_upwards [eventually_ge_atTop 2,
      hpen_tendsto.eventually (lt_mem_nhds (show -(ε / 2) < 0 by linarith))] with n hn hpen
    let Pν := Measure.pi (fun _ : Fin n => ν)
    have : IsProbabilityMeasure Pν := by dsimp [Pν]; infer_instance
    have hPν_le : (ENNReal.ofReal c)⁻¹ ^ n • Pν ≤ sampleLaw n := by
      have : IsFiniteMeasure ((ENNReal.ofReal c)⁻¹ • ν) := ⟨by
        simp [Measure.smul_apply, hc_pos]⟩
      rw [← measure_pi_smul_const (ENNReal.ofReal c)⁻¹ ν
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne')]
      exact measure_pi_mono (fun _ => hinv_le)
    have hall_unit : ∀ᵐ x ∂(sampleLaw n),
        ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1 := by
      have hpair : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z ∧ W z ≤ 1 := by
        filter_upwards [hδ_ae, graphon_ae_mem_Icc hW] with z hz1 hz2 using ⟨hz1, hz2.2⟩
      rw [ae_all_iff]
      intro ij
      by_cases hij : ij ∈ pairsFin n
      · have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
        filter_upwards
          [(measurePreserving_pair_eval (fun _ : Fin n => unitLaw) hne).quasiMeasurePreserving.ae
            hpair] with x hx _
        exact hx
      · exact Eventually.of_forall fun _ h => absurd h hij
    have hprod_meas : Measurable (fun x : Fin n → ℝ =>
        ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) :=
      Finset.measurable_prod _ fun ij _ =>
        hW.1.comp ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))
    have hprod_int : Integrable (fun x : Fin n → ℝ =>
        ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) (sampleLaw n) := by
      refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hall_unit] with x hx
      have hnn : 0 ≤ ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) :=
        Finset.prod_nonneg fun ij hij => le_trans hδ_pos.le (hx ij hij).1
      rw [Real.norm_of_nonneg hnn]
      exact Finset.prod_le_one (fun ij hij => le_trans hδ_pos.le (hx ij hij).1)
        (fun ij hij => (hx ij hij).2)
    have hprod_nonneg : 0 ≤ᵐ[sampleLaw n] (fun x : Fin n → ℝ =>
        ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) := by
      filter_upwards [hall_unit] with x hx
      exact Finset.prod_nonneg fun ij hij => le_trans hδ_pos.le (hx ij hij).1
    have hstep1 := integral_le_of_le_measure hPν_le hprod_nonneg hprod_int
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hc_pos.le] at hstep1
    have hPν_ac : Pν ≪ sampleLaw n :=
      Measure.absolutelyContinuous_of_le_smul (by
        have := measure_smul_le_smul (c := (ENNReal.ofReal c) ^ n) hPν_le
        rwa [smul_smul, ← mul_pow,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
          one_pow, one_smul] at this)
    have hall_Pν : ∀ᵐ x ∂Pν,
        ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1 :=
      hPν_ac hall_unit
    have hprod_eq_exp :
        (fun x : Fin n → ℝ => ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) =ᵐ[Pν]
        (fun x : Fin n → ℝ => Real.exp (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)))) := by
      filter_upwards [hall_Pν] with x hx
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun ij hij => ?_
      exact (Real.exp_log (lt_of_lt_of_le hδ_pos (hx ij hij).1)).symm
    have hsum_int : Integrable
        (fun x : Fin n → ℝ => ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) Pν := by
      refine Integrable.of_bound
        (Finset.measurable_sum _ fun ij _ =>
          (Real.measurable_log.comp hW.1).comp
            ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))).aestronglyMeasurable
        ((n.choose 2 : ℝ) * |Real.log δ|) ?_
      filter_upwards [hall_Pν] with x hx
      calc ‖∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))‖
          ≤ ∑ ij ∈ pairsFin n, ‖Real.log (W (x ij.1, x ij.2))‖ := norm_sum_le _ _
        _ ≤ ∑ _ij ∈ pairsFin n, |Real.log δ| := by
            refine Finset.sum_le_sum fun ij hij => ?_
            have h1 := Real.log_le_log hδ_pos (hx ij hij).1
            have h2 := Real.log_nonpos (le_trans hδ_pos.le (hx ij hij).1) (hx ij hij).2
            rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]
            linarith
        _ = (n.choose 2 : ℝ) * |Real.log δ| := by
            simp [card_pairsFin]
    have hexp_int : Integrable
        (fun x : Fin n → ℝ => Real.exp (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)))) Pν := by
      refine Integrable.congr ?_ hprod_eq_exp
      have hPν_le_smul : Pν ≤ (ENNReal.ofReal c) ^ n • sampleLaw n := by
        have := measure_smul_le_smul (c := (ENNReal.ofReal c) ^ n) hPν_le
        rwa [smul_smul, ← mul_pow,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
          one_pow, one_smul] at this
      exact (hprod_int.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mono_measure
        hPν_le_smul
    have hjensen :
        Real.exp (∫ x, ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)) ∂Pν) ≤
          ∫ x, Real.exp (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) ∂Pν :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hsum_int hexp_int
    have hsum_eval :
        ∫ x, ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)) ∂Pν =
          (n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν) := by
      have hterm_int : ∀ ij ∈ pairsFin n,
          Integrable (fun x : Fin n → ℝ => Real.log (W (x ij.1, x ij.2))) Pν := by
        intro ij hij
        refine Integrable.of_bound
          ((Real.measurable_log.comp hW.1).comp
            ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))).aestronglyMeasurable
          |Real.log δ| ?_
        filter_upwards [hall_Pν] with x hx
        have h1 := Real.log_le_log hδ_pos (hx ij hij).1
        have h2 := Real.log_nonpos (le_trans hδ_pos.le (hx ij hij).1) (hx ij hij).2
        rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]
        linarith
      rw [integral_finsetSum _ hterm_int]
      have hterm_eq : ∀ ij ∈ pairsFin n,
          ∫ x, Real.log (W (x ij.1, x ij.2)) ∂Pν = ∫ z, Real.log (W z) ∂(ν.prod ν) := by
        intro ij hij
        have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
        rw [← (measurePreserving_pair_eval (fun _ : Fin n => ν) hne).map_eq,
          integral_map ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2)).aemeasurable
            (Real.measurable_log.comp hW.1).aestronglyMeasurable]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, card_pairsFin, nsmul_eq_mul]
    have hdens_ge :
        c⁻¹ ^ n * Real.exp ((n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν)) ≤
          density (⊤ : SimpleGraph (Fin n)) W := by
      rw [density_top_eq]
      calc c⁻¹ ^ n * Real.exp ((n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν))
          = c⁻¹ ^ n * Real.exp (∫ x, ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)) ∂Pν) := by
            rw [hsum_eval]
        _ ≤ c⁻¹ ^ n * ∫ x, Real.exp (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) ∂Pν := by
            gcongr
        _ = c⁻¹ ^ n * ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂Pν := by
            rw [integral_congr_ae hprod_eq_exp]
        _ ≤ ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂(sampleLaw n) := hstep1
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      have : 0 < n.choose 2 := Nat.choose_pos hn
      exact_mod_cast this
    have hlog_ge :
        -((n : ℝ) * Real.log c) + (n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν) ≤
          Real.log (density (⊤ : SimpleGraph (Fin n)) W) := by
      have hpos_lhs : 0 < c⁻¹ ^ n *
          Real.exp ((n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν)) := by positivity
      have h := Real.log_le_log hpos_lhs hdens_ge
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv,
        Real.log_exp] at h
      linarith
    have hdiv_ge :
        -((n : ℝ) * Real.log c) / (n.choose 2 : ℝ) + ∫ z, Real.log (W z) ∂(ν.prod ν) ≤
          Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) := by
      calc -((n : ℝ) * Real.log c) / (n.choose 2 : ℝ) + ∫ z, Real.log (W z) ∂(ν.prod ν)
          = (-((n : ℝ) * Real.log c) + (n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν)) /
              (n.choose 2 : ℝ) := by field_simp [hch_pos.ne']
        _ ≤ Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) := by gcongr
    linarith
  -- Upper bound: eventually log (density ⊤ W) / n.choose 2 < M + ε
  have hupper_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) < M + ε := by
    let ε' : ℝ := ε / 2
    have hε'_pos : 0 < ε' := half_pos hε
    have hdenom_pos : 0 < M + ε' - Real.log δ := by linarith
    let η : ℝ := ε' / (2 * (M + ε' - Real.log δ))
    have hη_pos : 0 < η := by positivity
    have hη_lt_one : η < 1 := by
      dsimp [η]
      rw [div_lt_one (by linarith)]
      linarith
    have hmix_eq : (1 - η) * (M + ε') + η * Real.log δ = M + ε' / 2 := by
      dsimp [η]
      field_simp [hdenom_pos.ne']
      ring
    have hN_tend : Tendsto (fun n : ℕ => (M + ε' / 2 - Real.log δ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      hN_tend.eventually (gt_mem_nhds (show (0 : ℝ) < ε' / 2 by linarith))] with n hn hn_small
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      have : 0 < n.choose 2 := Nat.choose_pos hn
      exact_mod_cast this
    have hall_unit : ∀ᵐ x ∂(sampleLaw n),
        ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1 := by
      have hpair : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z ∧ W z ≤ 1 := by
        filter_upwards [hδ_ae, graphon_ae_mem_Icc hW] with z hz1 hz2 using ⟨hz1, hz2.2⟩
      rw [ae_all_iff]
      intro ij
      by_cases hij : ij ∈ pairsFin n
      · have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
        filter_upwards
          [(measurePreserving_pair_eval (fun _ : Fin n => unitLaw) hne).quasiMeasurePreserving.ae
            hpair] with x hx _
        exact hx
      · exact Eventually.of_forall fun _ h => absurd h hij
    -- Key claim: sampleLaw n-a.e., average log W ≤ M + ε'
    have hae_le : ∀ᵐ x ∂(sampleLaw n),
        (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) / (n.choose 2 : ℝ) ≤ M + ε' := by
      by_contra hnot
      let E : Set (Fin n → ℝ) :=
        {x | (∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) ∧
             (∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1) ∧
             M + ε' < (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) / (n.choose 2 : ℝ)}
      have hEm : MeasurableSet E := by
        have h1 : MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := by
          simpa [Set.pi] using
            MeasurableSet.univ_pi fun _ : Fin n => measurableSet_Icc (a := (0 : ℝ)) (b := 1)
        have h2 : MeasurableSet {x : Fin n → ℝ |
            ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1} := by
          have : {x : Fin n → ℝ |
              ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1} =
            ⋂ ij ∈ pairsFin n, {x : Fin n → ℝ | δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1} := by
            ext x; simp
          rw [this]
          refine Finset.measurableSet_biInter _ fun ij _ => ?_
          have hmij : Measurable (fun x : Fin n → ℝ => W (x ij.1, x ij.2)) :=
            hW.1.comp ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))
          exact (measurableSet_le measurable_const hmij).inter
            (measurableSet_le hmij measurable_const)
        have h3 : MeasurableSet {x : Fin n → ℝ |
            M + ε' < (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) / (n.choose 2 : ℝ)} :=
          measurableSet_lt measurable_const
            ((Finset.measurable_sum _ fun ij _ =>
              (Real.measurable_log.comp hW.1).comp
                ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))).div_const _)
        exact h1.inter (h2.inter h3)
      have hEsub : E ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
        fun x hx i _ => hx.1 i
      have hEpos : 0 < volume E := by
        rw [pos_iff_ne_zero]
        intro hvol0
        apply hnot
        have hEnull : sampleLaw n E = 0 := by
          rw [sampleLaw_eq_volume_restrict, Measure.restrict_apply hEm,
            Set.inter_eq_left.mpr hEsub]
          exact hvol0
        have hcompl : ∀ᵐ x ∂(sampleLaw n), x ∉ E := by
          simpa [ae_iff] using hEnull
        filter_upwards [sampleLaw_ae_mem n, hall_unit, hcompl] with x hx1 hx2 hx3
        by_contra hgt
        push Not at hgt
        exact hx3 ⟨hx1, hx2, hgt⟩
      rcases exists_dyadic_cube_density hEm hEsub hEpos hη_pos hη_lt_one with ⟨m, a, hdens⟩
      let r : ℝ := (1 : ℝ) / (2 : ℝ) ^ m
      have hr_pos : 0 < r := by positivity
      let I : Fin n → Set ℝ := fun k =>
        Set.Ico ((a k : ℝ) / (2 : ℝ) ^ m) (((a k : ℝ) + 1) / (2 : ℝ) ^ m)
      have hI_sub : ∀ k : Fin n, I k ⊆ Set.Icc (0 : ℝ) 1 := by
        intro k t ht
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        refine ⟨le_trans (by positivity) ht.1, le_of_lt (lt_of_lt_of_le ht.2 ?_)⟩
        rw [div_le_one h2m]
        exact_mod_cast Nat.succ_le_of_lt (a k).isLt
      have hI_vol : ∀ k : Fin n, unitLaw (I k) = ENNReal.ofReal r := by
        intro k
        rw [unitLaw, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (hI_sub k),
          Real.volume_Ico]
        congr 1; dsimp [r]; ring
      let μ : Fin n → Measure ℝ := fun k => (ENNReal.ofReal r)⁻¹ • unitLaw.restrict (I k)
      have hμ_prob : ∀ k : Fin n, IsProbabilityMeasure (μ k) := fun k => ⟨by
        simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hI_vol k]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top⟩
      have hμ_le : ∀ k : Fin n, μ k ≤ (ENNReal.ofReal r)⁻¹ • unitLaw := fun k =>
        measure_smul_le_smul Measure.restrict_le_self
      let ν : Measure ℝ := (n : ℝ≥0∞)⁻¹ • Measure.sum μ
      have hn_enn_ne0 : (n : ℝ≥0∞) ≠ 0 := by
        have : n ≠ 0 := by omega
        exact_mod_cast this
      have hn_enn_netop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hν_prob : IsProbabilityMeasure ν := ⟨by
        simp [ν, Measure.smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel hn_enn_ne0 hn_enn_netop]⟩
      have hν_le : ν ≤ (ENNReal.ofReal r)⁻¹ • unitLaw := by
        refine Measure.le_iff.mpr fun s hs => ?_
        simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hs, tsum_fintype]
        calc (n : ℝ≥0∞)⁻¹ * ∑ k : Fin n, μ k s
            ≤ (n : ℝ≥0∞)⁻¹ * ∑ _k : Fin n, ((ENNReal.ofReal r)⁻¹ * unitLaw s) := by
              gcongr with k
              exact hμ_le k s
          _ = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ((ENNReal.ofReal r)⁻¹ * unitLaw s)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) * ((ENNReal.ofReal r)⁻¹ * unitLaw s) := by ring
          _ = (ENNReal.ofReal r)⁻¹ * unitLaw s := by
              rw [ENNReal.inv_mul_cancel hn_enn_ne0 hn_enn_netop, one_mul]
      have hν_energy_le : ∫ z, Real.log (W z) ∂(ν.prod ν) ≤ M :=
        (hM_spec ν hν_prob ⟨(ENNReal.ofReal r)⁻¹,
          ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hr_pos), hν_le⟩).2
      -- Expand ∫ log W d(ν × ν)
      have hν_prod_eq :
          ν.prod ν = ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) •
            Measure.sum (fun ij : Fin n × Fin n => (μ ij.1).prod (μ ij.2)) := by
        dsimp [ν]
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_sum]
      have hpair_int : ∀ i j : Fin n,
          Integrable (fun z : ℝ × ℝ => Real.log (W z)) ((μ i).prod (μ j)) := by
        intro i j
        have hprod_le : (μ i).prod (μ j) ≤
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) • (unitLaw.prod unitLaw) := by
          calc (μ i).prod (μ j) ≤
                ((ENNReal.ofReal r)⁻¹ • unitLaw).prod ((ENNReal.ofReal r)⁻¹ • unitLaw) :=
                Measure.prod_mono (hμ_le i) (hμ_le j)
            _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        have hprod_ac := Measure.absolutelyContinuous_of_le_smul hprod_le
        have hae : ∀ᵐ z ∂((μ i).prod (μ j)), δ ≤ W z ∧ W z ≤ 1 :=
          hprod_ac (by filter_upwards [hδ_ae, graphon_ae_mem_Icc hW] with z hz1 hz2 using ⟨hz1, hz2.2⟩)
        refine Integrable.of_bound (Real.measurable_log.comp hW.1).aestronglyMeasurable |Real.log δ| ?_
        filter_upwards [hae] with z ⟨h1, h2⟩
        have hl1 := Real.log_le_log hδ_pos h1
        have hl2 := Real.log_nonpos (le_trans hδ_pos.le h1) h2
        rw [Real.norm_eq_abs, abs_of_nonpos hl2, abs_of_nonpos (le_trans hl1 hl2)]
        linarith
      have hν_int_expand :
          ∫ z, Real.log (W z) ∂(ν.prod ν) =
            (1 / ((n : ℝ) * (n : ℝ))) *
              ∑ i : Fin n, ∑ j : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ j)) := by
        rw [hν_prod_eq, integral_smul_measure, smul_eq_mul]
        have hcoef : ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹).toReal = 1 / ((n : ℝ) * (n : ℝ)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          ring
        rw [hcoef]
        congr 1
        have hsum_eq :
            Measure.sum (fun ij : Fin n × Fin n => (μ ij.1).prod (μ ij.2)) =
              ∑ ij : Fin n × Fin n, (μ ij.1).prod (μ ij.2) := by
          ext s hs
          simp
        rw [hsum_eq, integral_finsetSum_measure (fun ij _ => hpair_int ij.1 ij.2),
          Fintype.sum_prod_type]
      -- Bound diagonal terms and use symmetry for off-diagonal terms
      have hdiag_ge : ∀ i : Fin n,
          Real.log δ ≤ ∫ z, Real.log (W z) ∂((μ i).prod (μ i)) := fun i =>
        (hM_spec (μ i) (hμ_prob i) ⟨(ENNReal.ofReal r)⁻¹,
          ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hr_pos), hμ_le i⟩).1
      have hsymm_eq : ∀ i j : Fin n,
          ∫ z, Real.log (W z) ∂((μ i).prod (μ j)) =
            ∫ z, Real.log (W z) ∂((μ j).prod (μ i)) := by
        intro i j
        have hswap := Measure.prod_swap (μ := μ j) (ν := μ i)
        rw [← hswap, integral_map measurable_swap.aemeasurable
          (show AEStronglyMeasurable (fun z : ℝ × ℝ => Real.log (W z)) _ from
            (Real.measurable_log.comp hW.1).aestronglyMeasurable)]
        have hprod_le : (μ j).prod (μ i) ≤
            ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r)⁻¹) • (unitLaw.prod unitLaw) := by
          calc (μ j).prod (μ i) ≤
                ((ENNReal.ofReal r)⁻¹ • unitLaw).prod ((ENNReal.ofReal r)⁻¹ • unitLaw) :=
                Measure.prod_mono (hμ_le j) (hμ_le i)
            _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        have hae := (Measure.absolutelyContinuous_of_le_smul hprod_le) unitLaw_prod_ae_mem
        refine integral_congr_ae ?_
        filter_upwards [hae] with z ⟨hz1, hz2⟩
        simp only [Prod.swap, (hW.2 z.2 z.1 hz2 hz1).1]
      -- Lower bound ∑_{i < j} ∫ log W d(μ i × μ j) using Measure.pi μ and E
      let Pμ := Measure.pi μ
      have : IsProbabilityMeasure Pμ := by dsimp [Pμ]; infer_instance
      have hPμ_eq :
          Pμ = ((ENNReal.ofReal r)⁻¹) ^ n •
            (sampleLaw n).restrict (dyadicCube n m a) := by
        dsimp [Pμ, μ, sampleLaw, dyadicCube]
        rw [Measure.restrict_pi_pi]
        refine Measure.pi_eq fun s hs => ?_
        simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hPμ_E : 1 - η < (Pμ E).toReal := by
        have hPE_eq :
            Pμ E = ((ENNReal.ofReal r)⁻¹) ^ n * volume (E ∩ dyadicCube n m a) := by
          rw [hPμ_eq, Measure.smul_apply, smul_eq_mul, sampleLaw_eq_volume_restrict,
            Measure.restrict_restrict (dyadicCube_measurableSet n m a),
            Set.inter_eq_left.mpr (dyadicCube_subset_Icc n m a),
            Measure.restrict_apply hEm]
        have hvol_cube : volume (dyadicCube n m a) = (ENNReal.ofReal r) ^ n := by
          rw [volume_dyadicCube]
        have hlt_enn : ENNReal.ofReal (1 - η) < Pμ E := by
          rw [hPE_eq]
          have hcoef_ne0 : ((ENNReal.ofReal r)⁻¹) ^ n ≠ 0 :=
            pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          have hcoef_netop : ((ENNReal.ofReal r)⁻¹) ^ n ≠ ⊤ :=
            ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr_pos).ne')
          have hmul := ENNReal.mul_lt_mul_right hcoef_ne0 hcoef_netop hdens
          rw [hvol_cube] at hmul
          have hcancel :
              ((ENNReal.ofReal r)⁻¹) ^ n * (ENNReal.ofReal (1 - η) * (ENNReal.ofReal r) ^ n) =
                ENNReal.ofReal (1 - η) := by
            calc ((ENNReal.ofReal r)⁻¹) ^ n * (ENNReal.ofReal (1 - η) * (ENNReal.ofReal r) ^ n)
                = ENNReal.ofReal (1 - η) * (((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r) ^ n) := by
                  rw [mul_pow]; ring
              _ = ENNReal.ofReal (1 - η) := by
                  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne'
                    ENNReal.ofReal_ne_top, one_pow, mul_one]
          rwa [hcancel] at hmul
        have htoReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top Pμ E)).mpr
          hlt_enn
        rwa [ENNReal.toReal_ofReal (by linarith)] at htoReal
      have hPμ_ac : Pμ ≪ sampleLaw n := by
        have hle : Pμ ≤ ((ENNReal.ofReal r)⁻¹) ^ n • sampleLaw n := by
          rw [hPμ_eq]
          exact measure_smul_le_smul Measure.restrict_le_self
        exact Measure.absolutelyContinuous_of_le_smul hle
      have hall_Pμ : ∀ᵐ x ∂Pμ,
          ∀ ij ∈ pairsFin n, δ ≤ W (x ij.1, x ij.2) ∧ W (x ij.1, x ij.2) ≤ 1 :=
        hPμ_ac hall_unit
      let gsum : (Fin n → ℝ) → ℝ := fun x => ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))
      have hgsum_int : Integrable gsum Pμ := by
        refine Integrable.of_bound
          (Finset.measurable_sum _ fun ij _ =>
            (Real.measurable_log.comp hW.1).comp
              ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))).aestronglyMeasurable
          ((n.choose 2 : ℝ) * |Real.log δ|) ?_
        filter_upwards [hall_Pμ] with x hx
        calc ‖gsum x‖ ≤ ∑ ij ∈ pairsFin n, ‖Real.log (W (x ij.1, x ij.2))‖ := norm_sum_le _ _
          _ ≤ ∑ _ij ∈ pairsFin n, |Real.log δ| := by
              refine Finset.sum_le_sum fun ij hij => ?_
              have h1 := Real.log_le_log hδ_pos (hx ij hij).1
              have h2 := Real.log_nonpos (le_trans hδ_pos.le (hx ij hij).1) (hx ij hij).2
              rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]
              linarith
          _ = (n.choose 2 : ℝ) * |Real.log δ| := by simp [card_pairsFin]
      have hgsum_ge_step :
          (n.choose 2 : ℝ) * (M + ε' / 2) ≤ ∫ x, gsum x ∂Pμ := by
        let lowerFn : (Fin n → ℝ) → ℝ :=
          fun x => if x ∈ E then (n.choose 2 : ℝ) * (M + ε') else (n.choose 2 : ℝ) * Real.log δ
        have hsplit : ∀ x, lowerFn x =
            Set.indicator E (fun _ => (n.choose 2 : ℝ) * (M + ε')) x +
            Set.indicator Eᶜ (fun _ => (n.choose 2 : ℝ) * Real.log δ) x := by
          intro x
          dsimp [lowerFn]
          by_cases hxE : x ∈ E <;> simp [hxE]
        have hlower_int : Integrable lowerFn Pμ := by
          have : lowerFn = fun x =>
              Set.indicator E (fun _ => (n.choose 2 : ℝ) * (M + ε')) x +
              Set.indicator Eᶜ (fun _ => (n.choose 2 : ℝ) * Real.log δ) x := funext hsplit
          rw [this]
          exact ((integrable_const _).indicator hEm).add
            ((integrable_const _).indicator hEm.compl)
        have hlower_le : lowerFn ≤ᵐ[Pμ] gsum := by
          filter_upwards [hall_Pμ] with x hx
          dsimp [lowerFn, gsum]
          split_ifs with hxE
          · have hlt := (lt_div_iff₀ hch_pos).mp hxE.2.2
            linarith
          · calc (n.choose 2 : ℝ) * Real.log δ = ∑ _ij ∈ pairsFin n, Real.log δ := by
                  simp [card_pairsFin]
              _ ≤ ∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2)) :=
                  Finset.sum_le_sum fun ij hij => Real.log_le_log hδ_pos (hx ij hij).1
        have hlower_eval :
            ∫ x, lowerFn x ∂Pμ =
              (Pμ E).toReal * ((n.choose 2 : ℝ) * (M + ε')) +
              (1 - (Pμ E).toReal) * ((n.choose 2 : ℝ) * Real.log δ) := by
          simp_rw [hsplit]
          rw [integral_add
            ((integrable_const _).indicator hEm)
            ((integrable_const _).indicator hEm.compl),
            integral_indicator_const _ hEm, integral_indicator_const _ hEm.compl,
            smul_eq_mul, smul_eq_mul]
          have hcompl_real : (Pμ Eᶜ).toReal = 1 - (Pμ E).toReal := by
            rw [prob_compl_eq_one_sub hEm, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
              ENNReal.toReal_one]
          simp only [Measure.real, hcompl_real]
        have hlin : (n.choose 2 : ℝ) * (M + ε' / 2) ≤ ∫ x, lowerFn x ∂Pμ := by
          rw [hlower_eval, ← hmix_eq]
          have hdiff : 0 < (n.choose 2 : ℝ) * (M + ε' - Real.log δ) := by positivity
          nlinarith [hPμ_E]
        exact hlin.trans (integral_mono_ae hlower_int hgsum_int hlower_le)
      have hgsum_eq_sum :
          ∫ x, gsum x ∂Pμ = ∑ ij ∈ pairsFin n, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) := by
        dsimp [gsum]
        have hterm_int : ∀ ij ∈ pairsFin n,
            Integrable (fun x : Fin n → ℝ => Real.log (W (x ij.1, x ij.2))) Pμ := by
          intro ij hij
          refine Integrable.of_bound
            ((Real.measurable_log.comp hW.1).comp
              ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))).aestronglyMeasurable
            |Real.log δ| ?_
          filter_upwards [hall_Pμ] with x hx
          have h1 := Real.log_le_log hδ_pos (hx ij hij).1
          have h2 := Real.log_nonpos (le_trans hδ_pos.le (hx ij hij).1) (hx ij hij).2
          rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]
          linarith
        rw [integral_finsetSum _ hterm_int]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
        rw [← (measurePreserving_pair_eval μ hne).map_eq,
          integral_map ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2)).aemeasurable
            (Real.measurable_log.comp hW.1).aestronglyMeasurable]
      -- Combine diagonal + 2 * upper-triangular
      have hdouble_split :
          ∑ i : Fin n, ∑ j : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ j)) =
            (∑ i : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ i))) +
            2 * ∑ ij ∈ pairsFin n, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) := by
        rw [← Fintype.sum_prod_type (f := fun ij : Fin n × Fin n =>
          ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)))]
        let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 = ij.2)
        let U : Finset (Fin n × Fin n) := pairsFin n
        let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.2 < ij.1)
        have huniv : (Finset.univ : Finset (Fin n × Fin n)) = D ∪ (U ∪ L) := by
          ext ⟨i, j⟩
          simp only [D, U, L, pairsFin, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          rcases lt_trichotomy i j with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hd1 : Disjoint D (U ∪ L) := by
          rw [Finset.disjoint_left]
          intro ⟨i, j⟩ h1 h2
          simp only [D, U, L, pairsFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          rcases h2 with h2 | h2 <;> [exact ne_of_lt h2 h1; exact ne_of_gt h2 h1]
        have hd2 : Disjoint U L := by
          rw [Finset.disjoint_left]
          intro ⟨i, j⟩ h1 h2
          simp only [U, L, pairsFin, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact not_lt_of_gt h1 h2
        rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
        have hD : ∑ ij ∈ D, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) =
            ∑ i : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ i)) := by
          refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Prod.ext hab (ha.symm.trans (hab.trans hb))
          · intro i _
            exact ⟨(i, i), by simp [D], rfl⟩
          · intro ij hij
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            rw [hij]
        have hL : ∑ ij ∈ L, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) =
            ∑ ij ∈ U, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) := by
          refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
          · intro ij hij
            simp only [L, U, pairsFin, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
            exact hij
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext hab.2 hab.1
          · intro ij hij
            simp only [U, pairsFin, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            exact ⟨(ij.2, ij.1), by simp [L, hij], rfl⟩
          · intro ij _
            exact hsymm_eq ij.1 ij.2
        rw [hD, hL, two_mul]
      have hν_gt_M : M < ∫ z, Real.log (W z) ∂(ν.prod ν) := by
        rw [hν_int_expand, hdouble_split]
        have hdiag_sum : (n : ℝ) * Real.log δ ≤
            ∑ i : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ i)) := by
          calc (n : ℝ) * Real.log δ = ∑ _i : Fin n, Real.log δ := by simp
            _ ≤ ∑ i : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ i)) :=
              Finset.sum_le_sum fun i _ => hdiag_ge i
        have hoff_sum : (n.choose 2 : ℝ) * (M + ε' / 2) ≤
            ∑ ij ∈ pairsFin n, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2)) :=
          hgsum_eq_sum ▸ hgsum_ge_step
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have h2ch : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Nat.choose_two_right]
          have hn1 : 1 ≤ n := by omega
          have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
          ring
        have hcomb :
            M + ε' / 2 - (M + ε' / 2 - Real.log δ) / (n : ℝ) ≤
              (1 / ((n : ℝ) * (n : ℝ))) *
                ((∑ i : Fin n, ∫ z, Real.log (W z) ∂((μ i).prod (μ i))) +
                  2 * ∑ ij ∈ pairsFin n, ∫ z, Real.log (W z) ∂((μ ij.1).prod (μ ij.2))) := by
          have hlhs :
              M + ε' / 2 - (M + ε' / 2 - Real.log δ) / (n : ℝ) =
                (1 / ((n : ℝ) * (n : ℝ))) *
                  ((n : ℝ) * Real.log δ + 2 * ((n.choose 2 : ℝ) * (M + ε' / 2))) := by
            have : 2 * ((n.choose 2 : ℝ) * (M + ε' / 2)) =
                (n : ℝ) * ((n : ℝ) - 1) * (M + ε' / 2) := by
              rw [← mul_assoc, h2ch]
            rw [this]
            field_simp [hn_pos.ne']
            ring
          rw [hlhs]
          gcongr
        linarith
      exact not_lt_of_ge hν_energy_le hν_gt_M
    -- Now integrate the a.e. bound
    have hprod_meas : Measurable (fun x : Fin n → ℝ =>
        ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) :=
      Finset.measurable_prod _ fun ij _ =>
        hW.1.comp ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2))
    have hprod_int : Integrable (fun x : Fin n → ℝ =>
        ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2)) (sampleLaw n) := by
      refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hall_unit] with x hx
      have hnn : 0 ≤ ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) :=
        Finset.prod_nonneg fun ij hij => le_trans hδ_pos.le (hx ij hij).1
      rw [Real.norm_of_nonneg hnn]
      exact Finset.prod_le_one (fun ij hij => le_trans hδ_pos.le (hx ij hij).1)
        (fun ij hij => (hx ij hij).2)
    have hdens_le :
        density (⊤ : SimpleGraph (Fin n)) W ≤ Real.exp ((n.choose 2 : ℝ) * (M + ε')) := by
      rw [density_top_eq]
      calc ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂(sampleLaw n)
          ≤ ∫ _x : Fin n → ℝ, Real.exp ((n.choose 2 : ℝ) * (M + ε')) ∂(sampleLaw n) := by
            refine integral_mono_ae hprod_int (integrable_const _) ?_
            filter_upwards [hall_unit, hae_le] with x hx hle
            have heq : ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) =
                Real.exp (∑ ij ∈ pairsFin n, Real.log (W (x ij.1, x ij.2))) := by
              rw [Real.exp_sum]
              refine Finset.prod_congr rfl fun ij hij => ?_
              exact (Real.exp_log (lt_of_lt_of_le hδ_pos (hx ij hij).1)).symm
            rw [heq]
            exact Real.exp_le_exp.mpr ((div_le_iff₀ hch_pos).mp hle |>.trans_eq (mul_comm _ _))
        _ = Real.exp ((n.choose 2 : ℝ) * (M + ε')) := by simp
    have hdens_pos : 0 < density (⊤ : SimpleGraph (Fin n)) W := by
      rw [density_top_eq]
      have hge : δ ^ (n.choose 2) ≤ ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂(sampleLaw n) := by
        calc δ ^ (n.choose 2) = ∫ _x : Fin n → ℝ, δ ^ (n.choose 2) ∂(sampleLaw n) := by simp
          _ ≤ ∫ x, ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) ∂(sampleLaw n) := by
            refine integral_mono_ae (integrable_const _) hprod_int ?_
            filter_upwards [hall_unit] with x hx
            calc δ ^ (n.choose 2) = ∏ _ij ∈ pairsFin n, δ := by simp [card_pairsFin]
              _ ≤ ∏ ij ∈ pairsFin n, W (x ij.1, x ij.2) :=
                Finset.prod_le_prod (fun _ _ => hδ_pos.le) (fun ij hij => (hx ij hij).1)
      exact lt_of_lt_of_le (pow_pos hδ_pos _) hge
    have hlog_le : Real.log (density (⊤ : SimpleGraph (Fin n)) W) ≤
        (n.choose 2 : ℝ) * (M + ε') := by
      simpa [Real.log_exp] using Real.log_le_log hdens_pos hdens_le
    have hdiv_le : Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) ≤ M + ε' :=
      (div_le_iff₀ hch_pos).mpr (hlog_le.trans_eq (mul_comm _ _))
    dsimp only [ε'] at hdiv_le
    linarith
  rcases eventually_atTop.mp (hupper_ev.and hlower_ev) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hup, hlo⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.P_mo_242129

theorem OMA.solution : type_of% @OMA.S_mo_242129.main := by
  refine ⟨fun W hW => ⟨fun omitMatching => OMA.P_mo_242129.tendsto_bipartiteDensity hW omitMatching,
    fun hδ => OMA.P_mo_242129.tendsto_cliqueEnergy hW hδ⟩,
    fun n G f _ _ => OMA.P_mo_242129.density_rank_one n G f,
    fun n G => OMA.P_mo_242129.density_product_kernel n G⟩
