-- Credit: @longvvy
import OMAStatements.S_mo_447910
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
open OMA.S_mo_447910

namespace OMA_mo_447910

/-! ### Section 1: Basic measure facts and a dense open set of small measure -/

private lemma mu_univ_eq_one : μ Set.univ = 1 := by
  simp [μ, Real.volume_Icc]

private instance instIsFiniteMeasureMu : IsFiniteMeasure μ := by
  constructor
  rw [mu_univ_eq_one]
  exact ENNReal.one_lt_top

private lemma ae_finset_ball {ι : Type*} (I : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ i ∈ I, ∀ᵐ x ∂μ, P i x) : ∀ᵐ x ∂μ, ∀ i ∈ I, P i x := by
  have h' : ∀ i ∈ (I : Set ι), ∀ᵐ x ∂μ, P i x := fun i hi => h i hi
  exact (ae_ball_iff (Finset.countable_toSet I)).mpr h'

private lemma measure_eq_zero_of_ae_notMem {s : Set ℝ} (h : ∀ᵐ x ∂μ, x ∉ s) : μ s = 0 := by
  have h' := ae_iff.mp h
  simpa using h'

private noncomputable def ratEnum : ℕ → ℚ :=
  Classical.choose (exists_surjective_nat ℚ)

private lemma ratEnum_surj : Function.Surjective ratEnum :=
  Classical.choose_spec (exists_surjective_nat ℚ)

private noncomputable def denseOpen : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo ((ratEnum n : ℝ) - (1 / 2 : ℝ) ^ (n + 3))
    ((ratEnum n : ℝ) + (1 / 2 : ℝ) ^ (n + 3))

private lemma denseOpen_isOpen : IsOpen denseOpen :=
  isOpen_iUnion fun _ => isOpen_Ioo

private lemma denseOpen_measurable : MeasurableSet denseOpen :=
  denseOpen_isOpen.measurableSet

private lemma rat_mem_denseOpen (q : ℚ) : (q : ℝ) ∈ denseOpen := by
  obtain ⟨n, hn⟩ := ratEnum_surj q
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [hn]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
  constructor <;> linarith

private lemma mu_denseOpen_le : μ denseOpen ≤ 1 / 2 := by
  have hle : μ denseOpen ≤ volume denseOpen := Measure.restrict_le_self _
  refine hle.trans ?_
  calc volume denseOpen
      ≤ ∑' n : ℕ, volume (Set.Ioo ((ratEnum n : ℝ) - (1 / 2 : ℝ) ^ (n + 3))
          ((ratEnum n : ℝ) + (1 / 2 : ℝ) ^ (n + 3))) := measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
        congr 1; ext n
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (summable_nat_add_iff 2).mpr hsum
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        congr 1
        have h1 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) = fun n => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
          ext n; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp

private lemma mu_compl_denseOpen_pos : 0 < μ denseOpenᶜ := by
  have hsum : μ denseOpen + μ denseOpenᶜ = μ Set.univ :=
    measure_add_measure_compl denseOpen_measurable
  rw [mu_univ_eq_one] at hsum
  have hle : μ denseOpen ≤ 1 / 2 := mu_denseOpen_le
  by_contra h
  push Not at h
  have hz : μ denseOpenᶜ = 0 := nonpos_iff_eq_zero.mp h
  rw [hz, add_zero] at hsum
  rw [hsum] at hle
  have h2 : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact not_lt_of_ge hle h2

private lemma mu_Ioo_inter_denseOpen_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < μ (Set.Ioo a b ∩ denseOpen) := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  have hq_mem : (q : ℝ) ∈ Set.Ioo a b ∩ denseOpen := ⟨⟨hqa, hqb⟩, rat_mem_denseOpen q⟩
  have hopen : IsOpen (Set.Ioo a b ∩ denseOpen) := isOpen_Ioo.inter denseOpen_isOpen
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen (q : ℝ) hq_mem
  have hsub : Set.Ioo ((q : ℝ) - δ) ((q : ℝ) + δ) ⊆ Set.Ioo a b ∩ denseOpen := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hsubIcc : Set.Ioo ((q : ℝ) - δ) ((q : ℝ) + δ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h1 := (hsub hx).1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hvol : μ (Set.Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [μ, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsubIcc, Real.volume_Ioo]
    congr 1; ring
  have hpos : 0 < ENNReal.ofReal (2 * δ) := ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.trans_le (hvol ▸ measure_mono hsub)

/-! ### Section 2: Measure algebra as a complete Boolean algebra -/

private abbrev MSet := {s : Set ℝ // MeasurableSet s}

private def mSetoid : Setoid MSet where
  r s t := (s.1 : Set ℝ) =ᵐ[μ] t.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private def MeasAlg : Type := Quotient mSetoid

private def mkMA (s : Set ℝ) (hs : MeasurableSet s) : MeasAlg :=
  Quotient.mk mSetoid ⟨s, hs⟩

private noncomputable def repMA (b : MeasAlg) : Set ℝ :=
  (Quotient.out (s := mSetoid) b).1

private lemma repMA_measurable (b : MeasAlg) : MeasurableSet (repMA b) :=
  (Quotient.out (s := mSetoid) b).2

private lemma mkMA_repMA (b : MeasAlg) : mkMA (repMA b) (repMA_measurable b) = b :=
  Quotient.out_eq (s := mSetoid) b

private lemma mkMA_eq_iff {s t : Set ℝ} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    mkMA s hs = mkMA t ht ↔ s =ᵐ[μ] t :=
  Quotient.eq (r := mSetoid)

private lemma repMA_mkMA {s : Set ℝ} (hs : MeasurableSet s) :
    repMA (mkMA s hs) =ᵐ[μ] s :=
  mkMA_eq_iff.mp (mkMA_repMA (mkMA s hs))

private lemma ae_eq_iff_mem {s t : Set ℝ} :
    s =ᵐ[μ] t ↔ ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t := by
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact eq_iff_iff.mp hx
  · intro h
    filter_upwards [h] with x hx
    exact propext hx

private def maLE : MeasAlg → MeasAlg → Prop :=
  Quotient.lift₂ (s₁ := mSetoid) (s₂ := mSetoid)
    (fun s t : MSet => ∀ᵐ x ∂μ, x ∈ s.1 → x ∈ t.1) <| by
    intro s₁ t₁ s₂ t₂ hs ht
    apply propext
    have hs' := ae_eq_iff_mem.mp hs
    have ht' := ae_eq_iff_mem.mp ht
    constructor <;> intro h <;> filter_upwards [h, hs', ht'] with x hx hxs hxt hmem
    · exact hxt.mp (hx (hxs.mpr hmem))
    · exact hxt.mpr (hx (hxs.mp hmem))

private def maSup : MeasAlg → MeasAlg → MeasAlg :=
  Quotient.lift₂ (s₁ := mSetoid) (s₂ := mSetoid)
    (fun s t : MSet => mkMA (s.1 ∪ t.1) (s.2.union t.2)) <| by
    intro s₁ t₁ s₂ t₂ hs ht
    rw [mkMA_eq_iff, ae_eq_iff_mem]
    have hs' := ae_eq_iff_mem.mp hs
    have ht' := ae_eq_iff_mem.mp ht
    filter_upwards [hs', ht'] with x hxs hxt
    simp [hxs, hxt]

private def maInf : MeasAlg → MeasAlg → MeasAlg :=
  Quotient.lift₂ (s₁ := mSetoid) (s₂ := mSetoid)
    (fun s t : MSet => mkMA (s.1 ∩ t.1) (s.2.inter t.2)) <| by
    intro s₁ t₁ s₂ t₂ hs ht
    rw [mkMA_eq_iff, ae_eq_iff_mem]
    have hs' := ae_eq_iff_mem.mp hs
    have ht' := ae_eq_iff_mem.mp ht
    filter_upwards [hs', ht'] with x hxs hxt
    simp [hxs, hxt]

private def maCompl : MeasAlg → MeasAlg :=
  Quotient.lift (s := mSetoid) (fun s : MSet => mkMA s.1ᶜ s.2.compl) <| by
    intro s₁ s₂ hs
    rw [mkMA_eq_iff, ae_eq_iff_mem]
    have hs' := ae_eq_iff_mem.mp hs
    filter_upwards [hs'] with x hxs
    simp [hxs]

private def maSDiff : MeasAlg → MeasAlg → MeasAlg :=
  Quotient.lift₂ (s₁ := mSetoid) (s₂ := mSetoid)
    (fun s t : MSet => mkMA (s.1 \ t.1) (s.2.diff t.2)) <| by
    intro s₁ t₁ s₂ t₂ hs ht
    rw [mkMA_eq_iff, ae_eq_iff_mem]
    have hs' := ae_eq_iff_mem.mp hs
    have ht' := ae_eq_iff_mem.mp ht
    filter_upwards [hs', ht'] with x hxs hxt
    simp [hxs, hxt]

private def maBot : MeasAlg := mkMA ∅ .empty
private def maTop : MeasAlg := mkMA Set.univ .univ

private instance instBooleanAlgebraMeasAlg : BooleanAlgebra MeasAlg where
  le := maLE
  lt a b := maLE a b ∧ ¬ maLE b a
  le_refl a := Quotient.inductionOn (s := mSetoid) a fun _ => Eventually.of_forall fun _ h => h
  le_trans a b c := Quotient.inductionOn₃ (s₁ := mSetoid) (s₂ := mSetoid) (s₃ := mSetoid) a b c
    fun _ _ _ h1 h2 => by
      filter_upwards [h1, h2] with x hx1 hx2 hm using hx2 (hx1 hm)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun s t h1 h2 => by
    apply Quotient.sound (s := mSetoid)
    show (s.1 : Set ℝ) =ᵐ[μ] t.1
    rw [ae_eq_iff_mem]
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  sup := maSup
  inf := maInf
  compl := maCompl
  sdiff := maSDiff
  bot := maBot
  top := maTop
  himp a b := maSup (maCompl a) b
  le_sup_left a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun _ _ =>
    Eventually.of_forall fun _ h => Or.inl h
  le_sup_right a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun _ _ =>
    Eventually.of_forall fun _ h => Or.inr h
  sup_le a b c := Quotient.inductionOn₃ (s₁ := mSetoid) (s₂ := mSetoid) (s₃ := mSetoid) a b c
    fun _ _ _ h1 h2 => by
      filter_upwards [h1, h2] with x hx1 hx2 hm using hm.elim hx1 hx2
  inf_le_left a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun _ _ =>
    Eventually.of_forall fun _ h => h.1
  inf_le_right a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun _ _ =>
    Eventually.of_forall fun _ h => h.2
  le_inf a b c := Quotient.inductionOn₃ (s₁ := mSetoid) (s₂ := mSetoid) (s₃ := mSetoid) a b c
    fun _ _ _ h1 h2 => by
      filter_upwards [h1, h2] with x hx1 hx2 hm using ⟨hx1 hm, hx2 hm⟩
  le_sup_inf a b c := Quotient.inductionOn₃ (s₁ := mSetoid) (s₂ := mSetoid) (s₃ := mSetoid) a b c
    fun _ _ _ => Eventually.of_forall fun _ hx => by
      rcases hx with ⟨h1 | h2, h1' | h3⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h1'
      · exact Or.inr ⟨h2, h3⟩
  bot_le a := Quotient.inductionOn (s := mSetoid) a fun _ =>
    Eventually.of_forall fun _ h => h.elim
  le_top a := Quotient.inductionOn (s := mSetoid) a fun _ =>
    Eventually.of_forall fun _ _ => trivial
  inf_compl_le_bot a := Quotient.inductionOn (s := mSetoid) a fun _ =>
    Eventually.of_forall fun _ h => h.2 h.1
  top_le_sup_compl a := Quotient.inductionOn (s := mSetoid) a fun s =>
    Eventually.of_forall fun x _ => em (x ∈ s.1)
  sdiff_eq a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun s t => by
    change mkMA (s.1 \ t.1) _ = mkMA (s.1 ∩ t.1ᶜ) _
    rw [mkMA_eq_iff]; exact EventuallyEq.rfl
  himp_eq a b := Quotient.inductionOn₂ (s₁ := mSetoid) (s₂ := mSetoid) a b fun s t => by
    change mkMA (s.1ᶜ ∪ t.1) _ = mkMA (t.1 ∪ s.1ᶜ) _
    rw [mkMA_eq_iff, Set.union_comm]
    exact EventuallyEq.rfl

private lemma mkMA_bot : mkMA ∅ .empty = ⊥ := rfl
private lemma mkMA_top : mkMA Set.univ .univ = ⊤ := rfl
private lemma mkMA_union {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    mkMA (s ∪ t) (hs.union ht) = mkMA s hs ⊔ mkMA t ht := rfl
private lemma mkMA_inter {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    mkMA (s ∩ t) (hs.inter ht) = mkMA s hs ⊓ mkMA t ht := rfl
private lemma mkMA_compl {s : Set ℝ} (hs : MeasurableSet s) :
    mkMA sᶜ hs.compl = (mkMA s hs)ᶜ := rfl

private lemma mkMA_eq_bot_iff {s : Set ℝ} {hs : MeasurableSet s} :
    mkMA s hs = ⊥ ↔ μ s = 0 := by
  change mkMA s hs = mkMA ∅ .empty ↔ μ s = 0
  rw [mkMA_eq_iff, ae_eq_empty]

private lemma mkMA_le_iff {s t : Set ℝ} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    mkMA s hs ≤ mkMA t ht ↔ μ (s \ t) = 0 := by
  change (∀ᵐ x ∂μ, x ∈ s → x ∈ t) ↔ μ (s \ t) = 0
  rw [ae_iff]
  have hset : {a : ℝ | ¬ (a ∈ s → a ∈ t)} = s \ t := by
    ext x; simp
  rw [hset]

private noncomputable def maMeas (b : MeasAlg) : ℝ :=
  (μ (repMA b)).toReal

private lemma maMeas_eq {s : Set ℝ} (hs : MeasurableSet s) :
    maMeas (mkMA s hs) = (μ s).toReal := by
  unfold maMeas
  rw [measure_congr (repMA_mkMA hs)]

private lemma maMeas_nonneg (b : MeasAlg) : 0 ≤ maMeas b := ENNReal.toReal_nonneg

private lemma maMeas_le_one (b : MeasAlg) : maMeas b ≤ 1 := by
  unfold maMeas
  have h : μ (repMA b) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq mu_univ_eq_one
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr h |>.trans_eq ENNReal.toReal_one

private lemma maMeas_eq_zero_iff (b : MeasAlg) : maMeas b = 0 ↔ b = ⊥ := by
  rw [← mkMA_repMA b, maMeas_eq, mkMA_eq_bot_iff]
  have hne : μ (repMA b) ≠ ⊤ := measure_ne_top μ _
  constructor
  · intro h
    rcases ENNReal.toReal_eq_zero_iff (μ (repMA b)) |>.mp h with h0 | htop
    · exact h0
    · exact (hne htop).elim
  · intro h; simp [h]

private lemma maMeas_add_sdiff {a b : MeasAlg} :
    maMeas (a ⊔ b) = maMeas a + maMeas (b \ a) := by
  induction a using Quotient.inductionOn (s := mSetoid) with | h s =>
  induction b using Quotient.inductionOn (s := mSetoid) with | h t =>
  change maMeas (mkMA (s.1 ∪ t.1) _) = maMeas (mkMA s.1 s.2) + maMeas (mkMA (t.1 \ s.1) _)
  rw [maMeas_eq, maMeas_eq, maMeas_eq]
  have hu : s.1 ∪ t.1 = s.1 ∪ (t.1 \ s.1) := (Set.union_sdiff_self).symm
  rw [hu, measure_union disjoint_sdiff_self_right (t.2.diff s.2),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

private lemma maMeas_mono {a b : MeasAlg} (h : a ≤ b) : maMeas a ≤ maMeas b := by
  have h1 : a ⊔ b = b := sup_eq_right.mpr h
  rw [← h1, maMeas_add_sdiff]
  linarith [maMeas_nonneg (b \ a)]

/-- Completeness of the measure algebra: every subset has a least upper bound. -/
private lemma exists_isLUB_measAlg (S : Set MeasAlg) : ∃ b : MeasAlg, IsLUB S b := by
  classical
  by_cases hS : S.Nonempty
  · let F : Set MeasAlg := {x | ∃ (T : Finset MeasAlg) (hT : T.Nonempty), (↑T : Set MeasAlg) ⊆ S ∧ x = T.sup' hT id}
    have hF_ne : F.Nonempty := by
      obtain ⟨a, ha⟩ := hS
      exact ⟨a, {a}, Finset.singleton_nonempty a, by simpa using ha, by simp⟩
    have hF_bdd : BddAbove (maMeas '' F) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact maMeas_le_one x⟩
    let M := sSup (maMeas '' F)
    have hseq : ∀ n : ℕ, ∃ x ∈ F, M - 1 / ((n : ℝ) + 1) < maMeas x := fun n => by
      have hlt : M - 1 / ((n : ℝ) + 1) < M := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨r, ⟨x, hxF, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hF_ne.image maMeas) hlt
      exact ⟨x, hxF, hr⟩
    choose seq hseqF hseqM using hseq
    let E : Set ℝ := ⋃ n : ℕ, repMA (seq n)
    have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun n => repMA_measurable (seq n)
    refine ⟨mkMA E hE_meas, ?_, ?_⟩
    · intro a ha
      have hdiff_zero : maMeas (a \ mkMA E hE_meas) = 0 := by
        by_contra hne
        have hpos : 0 < maMeas (a \ mkMA E hE_meas) :=
          lt_of_le_of_ne (maMeas_nonneg _) (Ne.symm hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have hsn_le_E : seq n ≤ mkMA E hE_meas := by
          rw [← mkMA_repMA (seq n), mkMA_le_iff]
          have hsub : repMA (seq n) ⊆ E := Set.subset_iUnion (fun k => repMA (seq k)) n
          rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
        have hdiff_le : a \ mkMA E hE_meas ≤ a \ seq n := sdiff_le_sdiff_left hsn_le_E
        have hmemF : seq n ⊔ a ∈ F := by
          obtain ⟨T, hTne, hTS, hTeq⟩ := hseqF n
          refine ⟨insert a T, Finset.insert_nonempty a T, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact ha
            · exact hTS hxT
          · rw [Finset.sup'_insert hTne, hTeq, sup_comm]
            rfl
        have hleM : maMeas (seq n ⊔ a) ≤ M :=
          le_csSup hF_bdd ⟨seq n ⊔ a, hmemF, rfl⟩
        have h1 := hseqM n
        have h2 : maMeas (seq n ⊔ a) = maMeas (seq n) + maMeas (a \ seq n) := maMeas_add_sdiff
        have h3 : maMeas (a \ mkMA E hE_meas) ≤ maMeas (a \ seq n) := maMeas_mono hdiff_le
        linarith
      have hbot : a \ mkMA E hE_meas = ⊥ := (maMeas_eq_zero_iff _).mp hdiff_zero
      exact sdiff_eq_bot_iff.mp hbot
    · intro b hb
      rw [← mkMA_repMA b, mkMA_le_iff]
      have hsub : E \ repMA b ⊆ ⋃ n : ℕ, repMA (seq n) \ repMA b := by
        intro x ⟨hxE, hxb⟩
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxE
        exact Set.mem_iUnion.mpr ⟨n, hxn, hxb⟩
      refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
      have hle : seq n ≤ b := by
        obtain ⟨T, hTne, hTS, hTeq⟩ := hseqF n
        rw [hTeq]
        exact Finset.sup'_le hTne _ fun x hx => hb (hTS hx)
      rw [← mkMA_repMA (seq n), ← mkMA_repMA b, mkMA_le_iff] at hle
      exact hle
  · refine ⟨⊥, ?_, fun _ _ => bot_le⟩
    intro a ha
    exact (hS ⟨a, ha⟩).elim

/-! ### Section 3: Sikorski's Extension Theorem via graphs of partial homomorphisms -/

private lemma bool_mix_inf (p₁ p₂ q₁ q₂ t : MeasAlg) :
    ((p₁ ⊓ t) ⊔ (p₂ ⊓ tᶜ)) ⊓ ((q₁ ⊓ t) ⊔ (q₂ ⊓ tᶜ)) =
      ((p₁ ⊓ q₁) ⊓ t) ⊔ ((p₂ ⊓ q₂) ⊓ tᶜ) := by
  rw [inf_sup_left, inf_sup_right, inf_sup_right]
  have h1 : (p₁ ⊓ t) ⊓ (q₂ ⊓ tᶜ) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans_eq inf_compl_eq_bot)
  have h2 : (p₂ ⊓ tᶜ) ⊓ (q₁ ⊓ t) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans_eq compl_inf_eq_bot)
  rw [h1, h2, sup_bot_eq, bot_sup_eq]
  congr 1
  · calc (p₁ ⊓ t) ⊓ (q₁ ⊓ t) = p₁ ⊓ q₁ ⊓ (t ⊓ t) := by ac_rfl
      _ = p₁ ⊓ q₁ ⊓ t := by rw [inf_idem]
  · calc (p₂ ⊓ tᶜ) ⊓ (q₂ ⊓ tᶜ) = p₂ ⊓ q₂ ⊓ (tᶜ ⊓ tᶜ) := by ac_rfl
      _ = p₂ ⊓ q₂ ⊓ tᶜ := by rw [inf_idem]

private lemma bool_mix_compl (p₁ p₂ t : MeasAlg) :
    ((p₁ ⊓ t) ⊔ (p₂ ⊓ tᶜ))ᶜ = (p₁ᶜ ⊓ t) ⊔ (p₂ᶜ ⊓ tᶜ) := by
  rw [compl_sup, compl_inf, compl_inf, compl_compl]
  rw [inf_sup_left, inf_sup_right, inf_sup_right]
  rw [compl_inf_eq_bot, sup_bot_eq, inf_comm tᶜ p₂ᶜ]
  have hle : p₁ᶜ ⊓ p₂ᶜ ≤ (p₁ᶜ ⊓ t) ⊔ (p₂ᶜ ⊓ tᶜ) := by
    calc p₁ᶜ ⊓ p₂ᶜ = (p₁ᶜ ⊓ p₂ᶜ ⊓ t) ⊔ (p₁ᶜ ⊓ p₂ᶜ ⊓ tᶜ) := by
          rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      _ ≤ (p₁ᶜ ⊓ t) ⊔ (p₂ᶜ ⊓ tᶜ) :=
          sup_le_sup (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right)
  calc p₁ᶜ ⊓ p₂ᶜ ⊔ p₂ᶜ ⊓ tᶜ ⊔ p₁ᶜ ⊓ t
      = (p₁ᶜ ⊓ p₂ᶜ) ⊔ ((p₁ᶜ ⊓ t) ⊔ (p₂ᶜ ⊓ tᶜ)) := by ac_rfl
    _ = (p₁ᶜ ⊓ t) ⊔ (p₂ᶜ ⊓ tᶜ) := sup_eq_right.mpr hle

private def IsPartialHom (G : Set (MeasAlg × MeasAlg)) : Prop :=
  (∀ x y₁ y₂, (x, y₁) ∈ G → (x, y₂) ∈ G → y₁ = y₂) ∧
  (⊥, ⊥) ∈ G ∧ (⊤, ⊤) ∈ G ∧
  (∀ x₁ y₁ x₂ y₂, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G → (x₁ ⊔ x₂, y₁ ⊔ y₂) ∈ G) ∧
  (∀ x₁ y₁ x₂ y₂, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G → (x₁ ⊓ x₂, y₁ ⊓ y₂) ∈ G) ∧
  (∀ x y, (x, y) ∈ G → (xᶜ, yᶜ) ∈ G)

private lemma partialHom_mono {G : Set (MeasAlg × MeasAlg)} (hG : IsPartialHom G)
    {x₁ y₁ x₂ y₂ : MeasAlg} (h1 : (x₁, y₁) ∈ G) (h2 : (x₂, y₂) ∈ G) (hle : x₁ ≤ x₂) :
    y₁ ≤ y₂ := by
  have hinf := hG.2.2.2.2.1 x₁ y₁ x₂ y₂ h1 h2
  rw [inf_eq_left.mpr hle] at hinf
  have heq := hG.1 x₁ y₁ (y₁ ⊓ y₂) h1 hinf
  exact inf_eq_left.mp heq.symm

private lemma partialHom_extend_one {G : Set (MeasAlg × MeasAlg)} (hG : IsPartialHom G)
    (x : MeasAlg) :
    ∃ G' : Set (MeasAlg × MeasAlg), IsPartialHom G' ∧ G ⊆ G' ∧ ∃ y, (x, y) ∈ G' := by
  obtain ⟨y, hyLUB⟩ := exists_isLUB_measAlg {v : MeasAlg | ∃ u, (u, v) ∈ G ∧ u ≤ x}
  let G' : Set (MeasAlg × MeasAlg) :=
    {p | ∃ a₁ b₁ a₂ b₂, (a₁, b₁) ∈ G ∧ (a₂, b₂) ∈ G ∧
      p = ((a₁ ⊓ x) ⊔ (a₂ ⊓ xᶜ), (b₁ ⊓ y) ⊔ (b₂ ⊓ yᶜ))}
  have hfunc : ∀ z w₁ w₂, (z, w₁) ∈ G' → (z, w₂) ∈ G' → w₁ = w₂ := by
    rintro z w₁ w₂ ⟨a₁, b₁, a₂, b₂, ha1, ha2, h1⟩ ⟨c₁, d₁, c₂, d₂, hc1, hc2, h2⟩
    have hz1 : z = (a₁ ⊓ x) ⊔ (a₂ ⊓ xᶜ) := (Prod.mk.inj h1).1
    have hw1 : w₁ = (b₁ ⊓ y) ⊔ (b₂ ⊓ yᶜ) := (Prod.mk.inj h1).2
    have hz2 : z = (c₁ ⊓ x) ⊔ (c₂ ⊓ xᶜ) := (Prod.mk.inj h2).1
    have hw2 : w₂ = (d₁ ⊓ y) ⊔ (d₂ ⊓ yᶜ) := (Prod.mk.inj h2).2
    have hx_eq : a₁ ⊓ x = c₁ ⊓ x := by
      have h := congrArg (· ⊓ x) (hz1.symm.trans hz2)
      simpa [inf_sup_right, inf_assoc, inf_compl_eq_bot] using h
    have hxc_eq : a₂ ⊓ xᶜ = c₂ ⊓ xᶜ := by
      have h := congrArg (· ⊓ xᶜ) (hz1.symm.trans hz2)
      simpa [inf_sup_right, inf_assoc, compl_inf_eq_bot] using h
    have hy_eq : b₁ ⊓ y = d₁ ⊓ y := by
      have hle_side : ∀ {u₁ v₁ u₂ v₂}, (u₁, v₁) ∈ G → (u₂, v₂) ∈ G →
          u₁ ⊓ x ≤ u₂ ⊓ x → v₁ ⊓ y ≤ v₂ ⊓ y := by
        intro u₁ v₁ u₂ v₂ hu1 hu2 hux
        have hx_le : x ≤ u₁ᶜ ⊔ u₂ := by
          have h1' : u₁ ⊓ x ≤ u₂ := hux.trans inf_le_left
          calc x = (u₁ ⊓ x) ⊔ (u₁ᶜ ⊓ x) := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
            _ ≤ u₂ ⊔ u₁ᶜ := sup_le_sup h1' inf_le_left
            _ = u₁ᶜ ⊔ u₂ := sup_comm _ _
        have hmem : (u₁ᶜ ⊔ u₂, v₁ᶜ ⊔ v₂) ∈ G :=
          hG.2.2.2.1 _ _ _ _ (hG.2.2.2.2.2 _ _ hu1) hu2
        have hy_le : y ≤ v₁ᶜ ⊔ v₂ := hyLUB.2 <| by
          rintro v ⟨u, huG, hux'⟩
          exact partialHom_mono hG huG hmem (hux'.trans hx_le)
        refine le_inf ?_ inf_le_right
        calc v₁ ⊓ y ≤ v₁ ⊓ (v₁ᶜ ⊔ v₂) := inf_le_inf_left v₁ hy_le
          _ = v₁ ⊓ v₂ := by rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
          _ ≤ v₂ := inf_le_right
      exact le_antisymm (hle_side ha1 hc1 (le_of_eq hx_eq)) (hle_side hc1 ha1 (le_of_eq hx_eq.symm))
    have hyc_eq : b₂ ⊓ yᶜ = d₂ ⊓ yᶜ := by
      have hle_side : ∀ {u₁ v₁ u₂ v₂}, (u₁, v₁) ∈ G → (u₂, v₂) ∈ G →
          u₁ ⊓ xᶜ ≤ u₂ ⊓ xᶜ → v₁ ⊓ yᶜ ≤ v₂ ⊓ yᶜ := by
        intro u₁ v₁ u₂ v₂ hu1 hu2 hux
        have hle_x : u₁ ⊓ u₂ᶜ ≤ x := by
          have h1' : u₁ ⊓ u₂ᶜ ⊓ xᶜ = ⊥ := by
            have h2' : u₁ ⊓ xᶜ ≤ u₂ := hux.trans inf_le_left
            have h3' : u₁ ⊓ xᶜ ⊓ u₂ᶜ ≤ u₂ ⊓ u₂ᶜ := inf_le_inf_right _ h2'
            rw [inf_compl_eq_bot, le_bot_iff] at h3'
            simpa [inf_assoc, inf_comm, inf_left_comm] using h3'
          calc u₁ ⊓ u₂ᶜ = (u₁ ⊓ u₂ᶜ ⊓ x) ⊔ (u₁ ⊓ u₂ᶜ ⊓ xᶜ) := by
                rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
            _ = u₁ ⊓ u₂ᶜ ⊓ x := by rw [h1', sup_bot_eq]
            _ ≤ x := inf_le_right
        have hmem : (u₁ ⊓ u₂ᶜ, v₁ ⊓ v₂ᶜ) ∈ G :=
          hG.2.2.2.2.1 _ _ _ _ hu1 (hG.2.2.2.2.2 _ _ hu2)
        have hv_le : v₁ ⊓ v₂ᶜ ≤ y := hyLUB.1 ⟨u₁ ⊓ u₂ᶜ, hmem, hle_x⟩
        have hbot : v₁ ⊓ yᶜ ⊓ v₂ᶜ = ⊥ := by
          have h1' : v₁ ⊓ v₂ᶜ ⊓ yᶜ ≤ y ⊓ yᶜ := inf_le_inf_right _ hv_le
          rw [inf_compl_eq_bot, le_bot_iff] at h1'
          simpa [inf_assoc, inf_comm, inf_left_comm] using h1'
        have hv1_le_v2 : v₁ ⊓ yᶜ ≤ v₂ := by
          calc v₁ ⊓ yᶜ = (v₁ ⊓ yᶜ ⊓ v₂) ⊔ (v₁ ⊓ yᶜ ⊓ v₂ᶜ) := by
                rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
            _ = v₁ ⊓ yᶜ ⊓ v₂ := by rw [hbot, sup_bot_eq]
            _ ≤ v₂ := inf_le_right
        exact le_inf hv1_le_v2 inf_le_right
      exact le_antisymm (hle_side ha2 hc2 (le_of_eq hxc_eq)) (hle_side hc2 ha2 (le_of_eq hxc_eq.symm))
    rw [hw1, hw2, hy_eq, hyc_eq]
  have hsub : G ⊆ G' := by
    rintro ⟨a, b⟩ hab
    refine ⟨a, b, a, b, hab, hab, ?_⟩
    simp [← inf_sup_left, sup_compl_eq_top]
  refine ⟨G', ⟨hfunc, hsub hG.2.1, hsub hG.2.2.1, ?_, ?_, ?_⟩, hsub, y, ?_⟩
  · rintro _ _ _ _ ⟨a₁, b₁, a₂, b₂, ha1, ha2, h1⟩ ⟨c₁, d₁, c₂, d₂, hc1, hc2, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨a₁ ⊔ c₁, b₁ ⊔ d₁, a₂ ⊔ c₂, b₂ ⊔ d₂,
      hG.2.2.2.1 _ _ _ _ ha1 hc1, hG.2.2.2.1 _ _ _ _ ha2 hc2, ?_⟩
    apply Prod.ext
    · simp only [inf_sup_right]; ac_rfl
    · simp only [inf_sup_right]; ac_rfl
  · rintro _ _ _ _ ⟨a₁, b₁, a₂, b₂, ha1, ha2, h1⟩ ⟨c₁, d₁, c₂, d₂, hc1, hc2, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨a₁ ⊓ c₁, b₁ ⊓ d₁, a₂ ⊓ c₂, b₂ ⊓ d₂,
      hG.2.2.2.2.1 _ _ _ _ ha1 hc1, hG.2.2.2.2.1 _ _ _ _ ha2 hc2, ?_⟩
    exact Prod.ext (bool_mix_inf a₁ a₂ c₁ c₂ x) (bool_mix_inf b₁ b₂ d₁ d₂ y)
  · rintro _ _ ⟨a₁, b₁, a₂, b₂, ha1, ha2, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    refine ⟨a₁ᶜ, b₁ᶜ, a₂ᶜ, b₂ᶜ, hG.2.2.2.2.2 _ _ ha1, hG.2.2.2.2.2 _ _ ha2, ?_⟩
    exact Prod.ext (bool_mix_compl a₁ a₂ x) (bool_mix_compl b₁ b₂ y)
  · refine ⟨⊤, ⊤, ⊥, ⊥, hG.2.2.1, hG.2.1, ?_⟩
    simp

private structure BoolHom where
  toFun : MeasAlg → MeasAlg
  map_bot : toFun ⊥ = ⊥
  map_top : toFun ⊤ = ⊤
  map_sup : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_inf : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_compl : ∀ a, toFun aᶜ = (toFun a)ᶜ

private lemma sikorski_extend {G₀ : Set (MeasAlg × MeasAlg)} (hG₀ : IsPartialHom G₀) :
    ∃ α : BoolHom, ∀ x y, (x, y) ∈ G₀ → α.toFun x = y := by
  have hchain : ∀ c ⊆ {G | IsPartialHom G}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {G | IsPartialHom G}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hcne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨G₁, hG₁c⟩ := hcne
    have hG₁ := hc hG₁c
    refine ⟨?_, ⟨G₁, hG₁c, hG₁.2.1⟩, ⟨G₁, hG₁c, hG₁.2.2.1⟩, ?_, ?_, ?_⟩
    · rintro x y₁ y₂ ⟨A, hAc, h1⟩ ⟨B, hBc, h2⟩
      rcases hch.total hAc hBc with hAB | hBA
      · exact (hc hBc).1 x y₁ y₂ (hAB h1) h2
      · exact (hc hAc).1 x y₁ y₂ h1 (hBA h2)
    · rintro x₁ y₁ x₂ y₂ ⟨A, hAc, h1⟩ ⟨B, hBc, h2⟩
      rcases hch.total hAc hBc with hAB | hBA
      · exact ⟨B, hBc, (hc hBc).2.2.2.1 _ _ _ _ (hAB h1) h2⟩
      · exact ⟨A, hAc, (hc hAc).2.2.2.1 _ _ _ _ h1 (hBA h2)⟩
    · rintro x₁ y₁ x₂ y₂ ⟨A, hAc, h1⟩ ⟨B, hBc, h2⟩
      rcases hch.total hAc hBc with hAB | hBA
      · exact ⟨B, hBc, (hc hBc).2.2.2.2.1 _ _ _ _ (hAB h1) h2⟩
      · exact ⟨A, hAc, (hc hAc).2.2.2.2.1 _ _ _ _ h1 (hBA h2)⟩
    · rintro x y ⟨A, hAc, h1⟩
      exact ⟨A, hAc, (hc hAc).2.2.2.2.2 _ _ h1⟩
  obtain ⟨M, hG₀M, hMmax⟩ := zorn_subset_nonempty {G | IsPartialHom G} hchain G₀ hG₀
  have hM : IsPartialHom M := hMmax.prop
  have htotal : ∀ x : MeasAlg, ∃ y : MeasAlg, (x, y) ∈ M := fun x => by
    obtain ⟨G', hG', hMG', y, hxy⟩ := partialHom_extend_one hM x
    have hEq : G' = M := (hMmax.eq_of_subset hG' hMG').symm
    exact ⟨y, hEq ▸ hxy⟩
  let f : MeasAlg → MeasAlg := fun x => Classical.choose (htotal x)
  have hf : ∀ x, (x, f x) ∈ M := fun x => Classical.choose_spec (htotal x)
  refine ⟨{
    toFun := f
    map_bot := hM.1 _ _ _ (hf ⊥) hM.2.1
    map_top := hM.1 _ _ _ (hf ⊤) hM.2.2.1
    map_sup := fun a b => hM.1 _ _ _ (hf (a ⊔ b)) (hM.2.2.2.1 _ _ _ _ (hf a) (hf b))
    map_inf := fun a b => hM.1 _ _ _ (hf (a ⊓ b)) (hM.2.2.2.2.1 _ _ _ _ (hf a) (hf b))
    map_compl := fun a => hM.1 _ _ _ (hf aᶜ) (hM.2.2.2.2.2 _ _ (hf a))
  }, fun x y hxy => hM.1 _ _ _ (hf x) (hG₀M hxy)⟩

/-! ### Section 4: Constructing the Boolean algebra homomorphism α -/

private lemma ae_mem_Ico_zero_one : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1 := by
  have hset : {a : ℝ | a ∉ Set.Ico (0 : ℝ) 1} = (Set.Ico (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset, μ, Measure.restrict_apply measurableSet_Ico.compl]
  refine measure_mono_null ?_ (Real.volume_singleton (a := (1 : ℝ)))
  intro x ⟨hx, hx0, hx1⟩
  simp only [Set.mem_compl_iff, Set.mem_Ico, not_and, not_lt] at hx
  exact Set.mem_singleton_iff.mpr (le_antisymm hx1 (hx hx0))

/-- The subalgebra of finite unions of half-open intervals `[a, b)` inside `[0, 1]`. -/
private def IsElem (b : MeasAlg) : Prop :=
  ∃ (F : Finset (ℝ × ℝ)),
    (∀ p ∈ F, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
    b = mkMA (⋃ p ∈ F, Set.Ico p.1 p.2)
      (Finset.measurableSet_biUnion F fun _ _ => measurableSet_Ico)

private lemma isElem_bot : IsElem ⊥ :=
  ⟨∅, by simp, by simp [mkMA_bot]⟩

private lemma isElem_top : IsElem ⊤ := by
  refine ⟨{(0, 1)}, by norm_num, ?_⟩
  change mkMA Set.univ .univ = mkMA (⋃ p ∈ ({(0, 1)} : Finset (ℝ × ℝ)), Set.Ico p.1 p.2) _
  rw [mkMA_eq_iff, ae_eq_iff_mem]
  filter_upwards [ae_mem_Ico_zero_one] with x hx
  simp [hx]

private lemma isElem_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsElem (mkMA (Set.Ico a b) measurableSet_Ico) := by
  refine ⟨{(a, b)}, by simp [ha, hab, hb], ?_⟩
  simp

private lemma isElem_sup {x y : MeasAlg} (hx : IsElem x) (hy : IsElem y) : IsElem (x ⊔ y) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  refine ⟨F ∪ G, fun p hp => (Finset.mem_union.mp hp).elim (hF p) (hG p), ?_⟩
  change mkMA ((⋃ p ∈ F, Set.Ico p.1 p.2) ∪ (⋃ p ∈ G, Set.Ico p.1 p.2)) _ =
    mkMA (⋃ p ∈ F ∪ G, Set.Ico p.1 p.2) _
  rw [mkMA_eq_iff]
  have hset : (⋃ p ∈ F ∪ G, Set.Ico p.1 p.2) =
      (⋃ p ∈ F, Set.Ico p.1 p.2) ∪ (⋃ p ∈ G, Set.Ico p.1 p.2) := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_union, Set.mem_union]
    constructor
    · rintro ⟨p, hp | hp, hz⟩
      · exact Or.inl ⟨p, hp, hz⟩
      · exact Or.inr ⟨p, hp, hz⟩
    · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
      · exact ⟨p, Or.inl hp, hz⟩
      · exact ⟨p, Or.inr hp, hz⟩
  rw [hset]
  exact EventuallyEq.rfl

private lemma isElem_inf {x y : MeasAlg} (hx : IsElem x) (hy : IsElem y) : IsElem (x ⊓ y) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  let H : Finset (ℝ × ℝ) :=
    (F ×ˢ G).image fun pq => (max pq.1.1 pq.2.1, max (max pq.1.1 pq.2.1) (min pq.1.2 pq.2.2))
  refine ⟨H, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have ⟨hp0, hp12, hp1⟩ := hF p hp
    have ⟨hq0, hq12, hq1⟩ := hG q hq
    refine ⟨le_max_of_le_left hp0, le_max_left _ _,
      max_le (max_le (hp12.trans hp1) (hq12.trans hq1)) (min_le_of_left_le hp1)⟩
  · change mkMA ((⋃ p ∈ F, Set.Ico p.1 p.2) ∩ (⋃ q ∈ G, Set.Ico q.1 q.2)) _ =
      mkMA (⋃ r ∈ H, Set.Ico r.1 r.2) _
    rw [mkMA_eq_iff]
    have hset : (⋃ p ∈ F, Set.Ico p.1 p.2) ∩ (⋃ q ∈ G, Set.Ico q.1 q.2) =
        ⋃ r ∈ H, Set.Ico r.1 r.2 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico]
      constructor
      · rintro ⟨⟨p, hp, hzp⟩, ⟨q, hq, hzq⟩⟩
        refine ⟨(max p.1 q.1, max (max p.1 q.1) (min p.2 q.2)), ?_,
          max_le hzp.1 hzq.1, lt_max_of_lt_right (lt_min hzp.2 hzq.2)⟩
        exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
      · rintro ⟨r, hr, hz1, hz2⟩
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        have hlt : z < min p.2 q.2 := by
          rcases lt_max_iff.mp hz2 with hbad | hgood
          · exact absurd hbad (not_lt.mpr hz1)
          · exact hgood
        exact ⟨⟨p, hp, (le_max_left p.1 q.1).trans hz1, hlt.trans_le (min_le_left p.2 q.2)⟩,
          ⟨q, hq, (le_max_right p.1 q.1).trans hz1, hlt.trans_le (min_le_right p.2 q.2)⟩⟩
    rw [hset]
    exact EventuallyEq.rfl

private lemma isElem_compl {x : MeasAlg} (hx : IsElem x) : IsElem xᶜ := by
  classical
  obtain ⟨F, hF, rfl⟩ := hx
  induction F using Finset.induction_on with
  | empty =>
    simpa [mkMA_bot] using isElem_top
  | insert p F hp ih =>
    have hF' : ∀ q ∈ F, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    have hp' := hF p (Finset.mem_insert_self p F)
    have hsplit : mkMA (⋃ q ∈ insert p F, Set.Ico q.1 q.2)
        (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico) =
        mkMA (Set.Ico p.1 p.2) measurableSet_Ico ⊔
        mkMA (⋃ q ∈ F, Set.Ico q.1 q.2)
          (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico) := by
      change _ = mkMA (Set.Ico p.1 p.2 ∪ ⋃ q ∈ F, Set.Ico q.1 q.2) _
      rw [mkMA_eq_iff]
      have hset : (⋃ q ∈ insert p F, Set.Ico q.1 q.2) = Set.Ico p.1 p.2 ∪ ⋃ q ∈ F, Set.Ico q.1 q.2 := by
        ext z; simp
      rw [hset]
      exact EventuallyEq.rfl
    rw [hsplit, compl_sup]
    have hp_compl : IsElem (mkMA (Set.Ico p.1 p.2) measurableSet_Ico)ᶜ := by
      have heq : (mkMA (Set.Ico p.1 p.2) measurableSet_Ico)ᶜ =
          mkMA (Set.Ico 0 p.1) measurableSet_Ico ⊔ mkMA (Set.Ico p.2 1) measurableSet_Ico := by
        change mkMA (Set.Ico p.1 p.2)ᶜ _ = mkMA (Set.Ico 0 p.1 ∪ Set.Ico p.2 1) _
        rw [mkMA_eq_iff, ae_eq_iff_mem]
        filter_upwards [ae_mem_Ico_zero_one] with x ⟨hx0, hx1⟩
        simp only [Set.mem_compl_iff, Set.mem_Ico, Set.mem_union]
        constructor
        · intro hnot
          by_cases h1 : x < p.1
          · exact Or.inl ⟨hx0, h1⟩
          · push Not at h1
            have h2 : p.2 ≤ x := by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
            exact Or.inr ⟨h2, hx1⟩
        · rintro (⟨_, h1⟩ | ⟨h2, _⟩) ⟨h3, h4⟩ <;> linarith
      rw [heq]
      exact isElem_sup (isElem_Ico le_rfl hp'.1 (hp'.2.1.trans hp'.2.2))
        (isElem_Ico (hp'.1.trans hp'.2.1) hp'.2.2 le_rfl)
    exact isElem_inf hp_compl (ih hF')

private noncomputable def uMA : MeasAlg := mkMA denseOpen denseOpen_measurable

private lemma isElem_inf_u_eq_bot {d : MeasAlg} (hd : IsElem d) (h : d ⊓ uMA = ⊥) : d = ⊥ := by
  obtain ⟨F, hF, rfl⟩ := hd
  rw [mkMA_eq_bot_iff]
  change mkMA ((⋃ p ∈ F, Set.Ico p.1 p.2) ∩ denseOpen) _ = ⊥ at h
  rw [mkMA_eq_bot_iff] at h
  refine (measure_biUnion_null_iff (Finset.countable_toSet F)).mpr fun p hp => ?_
  have ⟨hp0, hp12, hp1⟩ := hF p hp
  by_cases hlt : p.1 < p.2
  · exfalso
    have hpos := mu_Ioo_inter_denseOpen_pos hp0 hlt hp1
    have hsub : Set.Ioo p.1 p.2 ∩ denseOpen ⊆ (⋃ q ∈ F, Set.Ico q.1 q.2) ∩ denseOpen := by
      intro x ⟨hx1, hx2⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨p, hp, Set.Ioo_subset_Ico_self hx1⟩, hx2⟩
    exact ne_of_gt hpos (measure_mono_null hsub h)
  · have heq : p.1 = p.2 := le_antisymm hp12 (le_of_not_gt hlt)
    simp [heq]

private lemma exists_alpha :
    ∃ α : BoolHom,
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        α.toFun (mkMA (Set.Ico a b) measurableSet_Ico) = mkMA (Set.Ico a b) measurableSet_Ico) ∧
      α.toFun uMAᶜ = ⊥ := by
  let G₀ : Set (MeasAlg × MeasAlg) :=
    {p | ∃ d₁ d₂, IsElem d₁ ∧ IsElem d₂ ∧ p = ((d₁ ⊓ uMA) ⊔ (d₂ ⊓ uMAᶜ), d₁)}
  have hG₀ : IsPartialHom G₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro z w₁ w₂ ⟨d₁, d₂, hd1, _, h1⟩ ⟨e₁, e₂, he1, _, h2⟩
      have hz1 : z = (d₁ ⊓ uMA) ⊔ (d₂ ⊓ uMAᶜ) := (Prod.mk.inj h1).1
      have hw1 : w₁ = d₁ := (Prod.mk.inj h1).2
      have hz2 : z = (e₁ ⊓ uMA) ⊔ (e₂ ⊓ uMAᶜ) := (Prod.mk.inj h2).1
      have hw2 : w₂ = e₁ := (Prod.mk.inj h2).2
      have hu : d₁ ⊓ uMA = e₁ ⊓ uMA := by
        have h := congrArg (· ⊓ uMA) (hz1.symm.trans hz2)
        simpa [inf_sup_right, inf_assoc, inf_compl_eq_bot] using h
      have hdiff1 : (d₁ \ e₁) ⊓ uMA = ⊥ := by
        rw [sdiff_eq, inf_assoc, inf_comm e₁ᶜ uMA, ← inf_assoc, hu, inf_assoc, inf_comm uMA e₁ᶜ,
          ← inf_assoc, inf_compl_eq_bot, bot_inf_eq]
      have hdiff2 : (e₁ \ d₁) ⊓ uMA = ⊥ := by
        rw [sdiff_eq, inf_assoc, inf_comm d₁ᶜ uMA, ← inf_assoc, ← hu, inf_assoc, inf_comm uMA d₁ᶜ,
          ← inf_assoc, inf_compl_eq_bot, bot_inf_eq]
      have hle1 : d₁ ≤ e₁ := sdiff_eq_bot_iff.mp (isElem_inf_u_eq_bot (by rw [sdiff_eq]; exact isElem_inf hd1 (isElem_compl he1)) hdiff1)
      have hle2 : e₁ ≤ d₁ := sdiff_eq_bot_iff.mp (isElem_inf_u_eq_bot (by rw [sdiff_eq]; exact isElem_inf he1 (isElem_compl hd1)) hdiff2)
      rw [hw1, hw2]
      exact le_antisymm hle1 hle2
    · exact ⟨⊥, ⊥, isElem_bot, isElem_bot, by simp⟩
    · exact ⟨⊤, ⊤, isElem_top, isElem_top, by simp⟩
    · rintro _ _ _ _ ⟨d₁, d₂, hd1, hd2, h1⟩ ⟨e₁, e₂, he1, he2, h2⟩
      rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2.symm with ⟨rfl, rfl⟩
      refine ⟨d₁ ⊔ e₁, d₂ ⊔ e₂, isElem_sup hd1 he1, isElem_sup hd2 he2, ?_⟩
      apply Prod.ext
      · simp only [inf_sup_right]; ac_rfl
      · rfl
    · rintro _ _ _ _ ⟨d₁, d₂, hd1, hd2, h1⟩ ⟨e₁, e₂, he1, he2, h2⟩
      rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2.symm with ⟨rfl, rfl⟩
      refine ⟨d₁ ⊓ e₁, d₂ ⊓ e₂, isElem_inf hd1 he1, isElem_inf hd2 he2, ?_⟩
      exact Prod.ext (bool_mix_inf d₁ d₂ e₁ e₂ uMA) rfl
    · rintro _ _ ⟨d₁, d₂, hd1, hd2, h1⟩
      rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
      refine ⟨d₁ᶜ, d₂ᶜ, isElem_compl hd1, isElem_compl hd2, ?_⟩
      exact Prod.ext (bool_mix_compl d₁ d₂ uMA) rfl
  obtain ⟨α, hα⟩ := sikorski_extend hG₀
  refine ⟨α, ?_, ?_⟩
  · intro a b ha hab hb
    apply hα
    refine ⟨mkMA (Set.Ico a b) measurableSet_Ico, mkMA (Set.Ico a b) measurableSet_Ico,
      isElem_Ico ha hab hb, isElem_Ico ha hab hb, ?_⟩
    simp [← inf_sup_left, sup_compl_eq_top]
  · apply hα
    exact ⟨⊥, ⊤, isElem_bot, isElem_top, by simp⟩

/-! ### Section 5: Lifting α to a *-homomorphism on `Lp ℂ ⊤ μ` -/

private lemma lp_ae_norm_le (f : Lp ℂ ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNormEssSup f μ := ae_le_eLpNormEssSup
  have h2 : eLpNormEssSup f μ = eLpNorm f ⊤ μ := by simp [eLpNorm_exponent_top]
  have hne : eLpNorm f ⊤ μ ≠ ⊤ := ne_of_lt (Lp.memLp f).eLpNorm_lt_top
  filter_upwards [h1] with x hx
  rw [h2] at hx
  have hnorm : ‖f‖ = (eLpNorm f ⊤ μ).toReal := Lp.norm_def f
  rw [hnorm]
  exact ENNReal.toReal_mono hne hx

private lemma lp_norm_le_of_ae {f : Lp ℂ ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  have h1 := Lp.norm_le_of_ae_bound hC h
  simpa using h1

private lemma memLp_top_of_measurable_bounded {f : ℝ → ℂ} (hm : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : MemLp f ⊤ μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hle := eLpNorm_le_of_ae_bound (p := ⊤) (μ := μ) (Eventually.of_forall hb)
  refine lt_of_le_of_lt hle ?_
  simp

private lemma simpleFunc_memLp (s : SimpleFunc ℝ ℂ) : MemLp s ⊤ μ := by
  classical
  let C : ℝ := (s.range.image fun c => ‖c‖).sup' (by
    refine Finset.Nonempty.image ?_ _
    exact ⟨s 0, SimpleFunc.mem_range_self s 0⟩) id
  refine memLp_top_of_measurable_bounded s.measurable C fun x => ?_
  exact Finset.le_sup' id (Finset.mem_image_of_mem _ (SimpleFunc.mem_range_self s x))

/-- Given a Boolean homomorphism `α`, map a measurable set to a measurable representative of `α([A])`. -/
private noncomputable def mapSet (α : BoolHom) (A : Set ℝ) (hA : MeasurableSet A) : Set ℝ :=
  repMA (α.toFun (mkMA A hA))

private lemma mapSet_measurable (α : BoolHom) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (mapSet α A hA) :=
  repMA_measurable _

private lemma mapSet_ae_eq (α : BoolHom) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A =ᵐ[μ] B) : mapSet α A hA =ᵐ[μ] mapSet α B hB := by
  have heq : mkMA A hA = mkMA B hB := mkMA_eq_iff.mpr h
  unfold mapSet
  rw [heq]
  exact EventuallyEq.rfl

private lemma mapSet_empty (α : BoolHom) : mapSet α ∅ .empty =ᵐ[μ] (∅ : Set ℝ) := by
  unfold mapSet
  rw [mkMA_bot, α.map_bot]
  exact repMA_mkMA .empty

private lemma mapSet_univ (α : BoolHom) : mapSet α Set.univ .univ =ᵐ[μ] Set.univ := by
  unfold mapSet
  rw [mkMA_top, α.map_top]
  exact repMA_mkMA .univ

private lemma mapSet_inter (α : BoolHom) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mapSet α (A ∩ B) (hA.inter hB) =ᵐ[μ] ((mapSet α A hA ∩ mapSet α B hB : Set ℝ)) := by
  unfold mapSet
  rw [mkMA_inter hA hB, α.map_inf]
  have h1 : α.toFun (mkMA A hA) ⊓ α.toFun (mkMA B hB) =
      mkMA (repMA (α.toFun (mkMA A hA)) ∩ repMA (α.toFun (mkMA B hB)))
        ((repMA_measurable _).inter (repMA_measurable _)) := by
    rw [mkMA_inter (repMA_measurable _) (repMA_measurable _), mkMA_repMA, mkMA_repMA]
  rw [h1]
  exact repMA_mkMA ((repMA_measurable _).inter (repMA_measurable _))

private lemma mapSet_union (α : BoolHom) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mapSet α (A ∪ B) (hA.union hB) =ᵐ[μ] ((mapSet α A hA ∪ mapSet α B hB : Set ℝ)) := by
  unfold mapSet
  rw [mkMA_union hA hB, α.map_sup]
  have h1 : α.toFun (mkMA A hA) ⊔ α.toFun (mkMA B hB) =
      mkMA (repMA (α.toFun (mkMA A hA)) ∪ repMA (α.toFun (mkMA B hB)))
        ((repMA_measurable _).union (repMA_measurable _)) := by
    rw [mkMA_union (repMA_measurable _) (repMA_measurable _), mkMA_repMA, mkMA_repMA]
  rw [h1]
  exact repMA_mkMA ((repMA_measurable _).union (repMA_measurable _))

private lemma mapSet_biUnion (α : BoolHom) {ι : Type*} (I : Finset ι)
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    mapSet α (⋃ i ∈ I, A i) (Finset.measurableSet_biUnion I fun i _ => hA i) =ᵐ[μ]
      ((⋃ i ∈ I, mapSet α (A i) (hA i) : Set ℝ)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h1 : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by simp
    have h2 : (⋃ i ∈ (∅ : Finset ι), mapSet α (A i) (hA i)) = ∅ := by simp
    rw [h2]
    exact (mapSet_ae_eq α _ .empty (EventuallyEq.of_eq h1)).trans (mapSet_empty α)
  | insert j s hj ih =>
    have hAs : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s fun i _ => hA i
    have hEqSet : (⋃ i ∈ insert j s, A i) = A j ∪ ⋃ i ∈ s, A i := by ext x; simp
    have h1 : mapSet α (⋃ i ∈ insert j s, A i) (Finset.measurableSet_biUnion _ fun i _ => hA i) =ᵐ[μ]
        mapSet α (A j ∪ ⋃ i ∈ s, A i) ((hA j).union hAs) :=
      mapSet_ae_eq α _ _ (EventuallyEq.of_eq hEqSet)
    have h2 := mapSet_union α (hA j) hAs
    have h4 : ((mapSet α (A j) (hA j) ∪ mapSet α (⋃ i ∈ s, A i) hAs : Set ℝ)) =ᵐ[μ]
        ((mapSet α (A j) (hA j) ∪ ⋃ i ∈ s, mapSet α (A i) (hA i) : Set ℝ)) := by
      rw [ae_eq_iff_mem]
      filter_upwards [ae_eq_iff_mem.mp ih] with x hx
      simp [hx]
    have h5 : ((mapSet α (A j) (hA j) ∪ ⋃ i ∈ s, mapSet α (A i) (hA i) : Set ℝ)) =
        ⋃ i ∈ insert j s, mapSet α (A i) (hA i) := by
      ext x; simp
    exact (h1.trans (h2.trans h4)).trans (EventuallyEq.of_eq h5)

/-- A finite measurable partition of `ℝ` (up to `μ`-null sets). -/
private structure AePartition (ι : Type*) where
  I : Finset ι
  sets : ι → Set ℝ
  meas : ∀ i, MeasurableSet (sets i)
  disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → μ (sets i ∩ sets j) = 0
  cover : ∀ᵐ x ∂μ, ∃ i ∈ I, x ∈ sets i

private noncomputable def evalPart {ι : Type*} (P : AePartition ι) (c : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ P.I, (P.sets i).indicator (fun _ => c i) x

private noncomputable def mapPart (α : BoolHom) {ι : Type*} (P : AePartition ι) : AePartition ι where
  I := P.I
  sets := fun i => mapSet α (P.sets i) (P.meas i)
  meas := fun i => mapSet_measurable α (P.sets i) (P.meas i)
  disj := fun i hi j hj hne => by
    have h1 := mapSet_inter α (P.meas i) (P.meas j)
    have h0 : ((P.sets i ∩ P.sets j : Set ℝ)) =ᵐ[μ] (∅ : Set ℝ) := ae_eq_empty.mpr (P.disj i hi j hj hne)
    have h2 : mapSet α (P.sets i ∩ P.sets j) ((P.meas i).inter (P.meas j)) =ᵐ[μ] (∅ : Set ℝ) :=
      (mapSet_ae_eq α _ .empty h0).trans (mapSet_empty α)
    exact ae_eq_empty.mp (h1.symm.trans h2)
  cover := by
    have hcov : (⋃ i ∈ P.I, P.sets i) =ᵐ[μ] Set.univ := by
      rw [ae_eq_iff_mem]
      filter_upwards [P.cover] with x hx
      simpa using hx
    have h1 := mapSet_biUnion α P.I P.sets P.meas
    have h2 : mapSet α (⋃ i ∈ P.I, P.sets i) (Finset.measurableSet_biUnion P.I fun i _ => P.meas i) =ᵐ[μ]
        Set.univ :=
      (mapSet_ae_eq α _ .univ hcov).trans (mapSet_univ α)
    have h3 := ae_eq_iff_mem.mp (h1.symm.trans h2)
    filter_upwards [h3] with x hx
    simpa using hx.mpr trivial

private lemma aePartition_unique {ι : Type*} (P : AePartition ι) :
    ∀ᵐ x ∂μ, ∃! i, i ∈ P.I ∧ x ∈ P.sets i := by
  have hdisj : ∀ᵐ x ∂μ, ∀ i ∈ P.I, ∀ j ∈ P.I, i ≠ j → ¬ (x ∈ P.sets i ∧ x ∈ P.sets j) := by
    refine ae_finset_ball P.I fun i hi => ae_finset_ball P.I fun j hj => ?_
    by_cases hne : i ≠ j
    · have hz : ∀ᵐ x ∂μ, x ∉ P.sets i ∩ P.sets j :=
        (ae_eq_iff_mem.mp (ae_eq_empty.mpr (P.disj i hi j hj hne))).mono fun x hx => by
          simpa using hx
      filter_upwards [hz] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h => (hne h).elim
  filter_upwards [P.cover, hdisj] with x ⟨i, hi, hxi⟩ hd
  refine ⟨i, ⟨hi, hxi⟩, ?_⟩
  rintro j ⟨hj, hxj⟩
  by_contra hne
  exact hd j hj i hi hne ⟨hxj, hxi⟩

private lemma evalPart_eq_at {ι : Type*} (P : AePartition ι) (c : ι → ℂ) {x : ℝ} {i : ι}
    (hi : i ∈ P.I) (hxi : x ∈ P.sets i)
    (huniq : ∀ j ∈ P.I, x ∈ P.sets j → j = i) :
    evalPart P c x = c i := by
  unfold evalPart
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hxi]
  · intro j hj hne
    have hnot : x ∉ P.sets j := fun hxj => hne (huniq j hj hxj)
    simp [Set.indicator_of_notMem hnot]
  · intro hnot; exact (hnot hi).elim

/-- Master refinement lemma: if two partitions represent a.e. equal functions, their `α`-images are a.e. equal. -/
private lemma mapPart_congr (α : BoolHom) {ι κ : Type*}
    (P : AePartition ι) (c : ι → ℂ) (Q : AePartition κ) (d : κ → ℂ)
    (h : evalPart P c =ᵐ[μ] evalPart Q d) :
    evalPart (mapPart α P) c =ᵐ[μ] evalPart (mapPart α Q) d := by
  have hP := aePartition_unique P
  have hQ := aePartition_unique Q
  have hPair : ∀ i ∈ P.I, ∀ j ∈ Q.I, c i ≠ d j → μ (P.sets i ∩ Q.sets j) = 0 := by
    intro i hi j hj hne
    refine measure_eq_zero_of_ae_notMem ?_
    filter_upwards [h, hP, hQ] with x hx ⟨i', ⟨hi', hxi'⟩, hiu⟩ ⟨j', ⟨hj', hxj'⟩, hju⟩ ⟨hxi, hxj⟩
    have hi_eq : i = i' := hiu i ⟨hi, hxi⟩
    have hj_eq : j = j' := hju j ⟨hj, hxj⟩
    have hci : evalPart P c x = c i :=
      evalPart_eq_at P c hi hxi fun k hk hxk => (hiu k ⟨hk, hxk⟩).trans hi_eq.symm
    have hdj : evalPart Q d x = d j :=
      evalPart_eq_at Q d hj hxj fun k hk hxk => (hju k ⟨hk, hxk⟩).trans hj_eq.symm
    exact hne (hci.symm.trans (hx.trans hdj))
  have hBad : ∀ᵐ x ∂μ, ∀ i ∈ P.I, ∀ j ∈ Q.I, c i ≠ d j →
      x ∉ (mapPart α P).sets i ∩ (mapPart α Q).sets j := by
    refine ae_finset_ball P.I fun i hi => ae_finset_ball Q.I fun j hj => ?_
    by_cases hne : c i ≠ d j
    · have h0 : ((P.sets i ∩ Q.sets j : Set ℝ)) =ᵐ[μ] (∅ : Set ℝ) := ae_eq_empty.mpr (hPair i hi j hj hne)
      have hm1 := mapSet_inter α (P.meas i) (Q.meas j)
      have hm2 : mapSet α (P.sets i ∩ Q.sets j) ((P.meas i).inter (Q.meas j)) =ᵐ[μ] (∅ : Set ℝ) :=
        (mapSet_ae_eq α ((P.meas i).inter (Q.meas j)) .empty h0).trans (mapSet_empty α)
      have hnull := ae_eq_iff_mem.mp (hm1.symm.trans hm2)
      filter_upwards [hnull] with x hx _
      change x ∉ mapSet α (P.sets i) (P.meas i) ∩ mapSet α (Q.sets j) (Q.meas j)
      simpa using hx
    · exact Eventually.of_forall fun _ h => (hne h).elim
  filter_upwards [aePartition_unique (mapPart α P), aePartition_unique (mapPart α Q), hBad] with
    x ⟨i, ⟨hi, hxi⟩, hiu⟩ ⟨j, ⟨hj, hxj⟩, hju⟩ hb
  rw [evalPart_eq_at (mapPart α P) c hi hxi (fun k hk hxk => hiu k ⟨hk, hxk⟩),
      evalPart_eq_at (mapPart α Q) d hj hxj (fun k hk hxk => hju k ⟨hk, hxk⟩)]
  by_contra hne
  exact hb i hi j hj hne ⟨hxi, hxj⟩

private noncomputable def sfPartition (s : SimpleFunc ℝ ℂ) : AePartition ℂ where
  I := s.range
  sets := fun c => s ⁻¹' {c}
  meas := fun c => s.measurableSet_fiber c
  disj := fun c _ d _ hne => by
    have : (s ⁻¹' {c}) ∩ (s ⁻¹' {d}) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hc hd; exact hne (hc.symm.trans hd)
    rw [this, measure_empty]
  cover := Eventually.of_forall fun x => ⟨s x, SimpleFunc.mem_range_self s x, rfl⟩

private lemma evalPart_sfPartition (s : SimpleFunc ℝ ℂ) (x : ℝ) :
    evalPart (sfPartition s) id x = s x := by
  exact evalPart_eq_at (sfPartition s) id (SimpleFunc.mem_range_self s x) rfl
    (fun j _ hxj => hxj.symm)

private lemma evalPart_memLp {ι : Type*} (P : AePartition ι) (c : ι → ℂ) :
    MemLp (evalPart P c) ⊤ μ := by
  have hm : Measurable (evalPart P c) :=
    Finset.measurable_sum P.I fun i _ => measurable_const.indicator (P.meas i)
  refine memLp_top_of_measurable_bounded hm (∑ i ∈ P.I, ‖c i‖) fun x => ?_
  calc ‖∑ i ∈ P.I, (P.sets i).indicator (fun _ => c i) x‖
      ≤ ∑ i ∈ P.I, ‖(P.sets i).indicator (fun _ => c i) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ P.I, ‖c i‖ := Finset.sum_le_sum fun i _ => by
        by_cases hx : x ∈ P.sets i <;> simp [hx]

private noncomputable def mapSF (α : BoolHom) (s : SimpleFunc ℝ ℂ) : Lp ℂ ⊤ μ :=
  (evalPart_memLp (mapPart α (sfPartition s)) id).toLp (evalPart (mapPart α (sfPartition s)) id)

private lemma mapSF_coeFn (α : BoolHom) (s : SimpleFunc ℝ ℂ) :
    (mapSF α s : ℝ → ℂ) =ᵐ[μ] evalPart (mapPart α (sfPartition s)) id :=
  MemLp.coeFn_toLp (evalPart_memLp (mapPart α (sfPartition s)) id)

private lemma mapSF_congr (α : BoolHom) (s t : SimpleFunc ℝ ℂ) (h : (s : ℝ → ℂ) =ᵐ[μ] t) :
    mapSF α s = mapSF α t := by
  apply Lp.ext
  refine (mapSF_coeFn α s).trans ((mapPart_congr α (sfPartition s) id (sfPartition t) id ?_).trans (mapSF_coeFn α t).symm)
  filter_upwards [h] with x hx
  rwa [evalPart_sfPartition, evalPart_sfPartition]

private def prodPartition {ι κ : Type*} (P : AePartition ι) (Q : AePartition κ) :
    AePartition (ι × κ) where
  I := P.I ×ˢ Q.I
  sets := fun p => P.sets p.1 ∩ Q.sets p.2
  meas := fun p => (P.meas p.1).inter (Q.meas p.2)
  disj := fun p hp q hq hne => by
    rw [Finset.mem_product] at hp hq
    by_cases h1 : p.1 ≠ q.1
    · refine measure_mono_null ?_ (P.disj p.1 hp.1 q.1 hq.1 h1)
      intro x hx; exact ⟨hx.1.1, hx.2.1⟩
    · push Not at h1
      have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      refine measure_mono_null ?_ (Q.disj p.2 hp.2 q.2 hq.2 h2)
      intro x hx; exact ⟨hx.1.2, hx.2.2⟩
  cover := by
    filter_upwards [P.cover, Q.cover] with x ⟨i, hi, hxi⟩ ⟨j, hj, hxj⟩
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, hxi, hxj⟩

private lemma mapSF_map_op (α : BoolHom) (s t : SimpleFunc ℝ ℂ) (op : ℂ → ℂ → ℂ)
    (u : SimpleFunc ℝ ℂ) (hu : ∀ x, u x = op (s x) (t x)) :
    (mapSF α u : ℝ → ℂ) =ᵐ[μ] fun x => op (mapSF α s x) (mapSF α t x) := by
  let P := sfPartition s
  let Q := sfPartition t
  let R := prodPartition P Q
  have h_u : evalPart (sfPartition u) id =ᵐ[μ] evalPart R (fun p => op p.1 p.2) := by
    filter_upwards [aePartition_unique R] with x ⟨⟨i, j⟩, ⟨hij, hxi, hxj⟩, huniq⟩
    rw [evalPart_sfPartition, hu]
    rw [evalPart_eq_at R (fun p => op p.1 p.2) hij ⟨hxi, hxj⟩ (fun q hq hxq => huniq q ⟨hq, hxq⟩)]
    have hsi : s x = i := hxi
    have htj : t x = j := hxj
    rw [hsi, htj]
  have h1 := mapSF_coeFn α u
  have h2 := mapPart_congr α (sfPartition u) id R (fun p => op p.1 p.2) h_u
  have hs := mapSF_coeFn α s
  have ht := mapSF_coeFn α t
  have hR_inter : ∀ᵐ x ∂μ, ∀ p ∈ R.I, x ∈ (mapPart α R).sets p ↔
      x ∈ (mapPart α P).sets p.1 ∩ (mapPart α Q).sets p.2 :=
    ae_finset_ball R.I fun p _ => ae_eq_iff_mem.mp (mapSet_inter α (P.meas p.1) (Q.meas p.2))
  filter_upwards [h1, h2, hs, ht, aePartition_unique (mapPart α P),
    aePartition_unique (mapPart α Q), aePartition_unique (mapPart α R), hR_inter] with
    x hx1 hx2 hxs hxt ⟨i, ⟨hi, hxi⟩, hiu⟩ ⟨j, ⟨hj, hxj⟩, hju⟩ ⟨⟨i', j'⟩, ⟨hij', hxij'⟩, hru⟩ hri
  rw [hx1, hx2, hxs, hxt]
  rw [evalPart_eq_at (mapPart α P) id hi hxi (fun k hk hxk => hiu k ⟨hk, hxk⟩),
      evalPart_eq_at (mapPart α Q) id hj hxj (fun k hk hxk => hju k ⟨hk, hxk⟩)]
  have hij : (i, j) ∈ R.I := Finset.mem_product.mpr ⟨hi, hj⟩
  have hxij : x ∈ (mapPart α R).sets (i, j) := (hri (i, j) hij).mpr ⟨hxi, hxj⟩
  have heq : (i, j) = (i', j') := hru (i, j) ⟨hij, hxij⟩
  rw [← heq] at hij' hxij'
  rw [evalPart_eq_at (mapPart α R) (fun p => op p.1 p.2) hij' hxij'
    (fun q hq hxq => (hru q ⟨hq, hxq⟩).trans heq.symm)]
  rfl

private lemma mapSF_map_unary (α : BoolHom) (s : SimpleFunc ℝ ℂ) (op : ℂ → ℂ)
    (u : SimpleFunc ℝ ℂ) (hu : ∀ x, u x = op (s x)) :
    (mapSF α u : ℝ → ℂ) =ᵐ[μ] fun x => op (mapSF α s x) :=
  mapSF_map_op α s s (fun a _ => op a) u hu

private lemma mapSF_norm_le (α : BoolHom) (s : SimpleFunc ℝ ℂ) :
    ‖mapSF α s‖ ≤ ‖(simpleFunc_memLp s).toLp s‖ := by
  let f := (simpleFunc_memLp s).toLp s
  refine lp_norm_le_of_ae (norm_nonneg f) ?_
  have hf_ae : (f : ℝ → ℂ) =ᵐ[μ] s := MemLp.coeFn_toLp (simpleFunc_memLp s)
  have hf_bd : ∀ᵐ x ∂μ, ‖s x‖ ≤ ‖f‖ := by
    filter_upwards [lp_ae_norm_le f, hf_ae] with x h1 h2
    rwa [← h2]
  have hnull_big : ∀ c ∈ s.range, ‖f‖ < ‖c‖ → μ (s ⁻¹' {c}) = 0 := by
    intro c _ hlt
    refine measure_eq_zero_of_ae_notMem ?_
    filter_upwards [hf_bd] with x hx hxc
    have hsc : s x = c := hxc
    rw [hsc] at hx
    linarith
  have hbad : ∀ᵐ x ∂μ, ∀ c ∈ s.range, ‖f‖ < ‖c‖ → x ∉ (mapPart α (sfPartition s)).sets c := by
    refine ae_finset_ball s.range fun c hc => ?_
    by_cases hlt : ‖f‖ < ‖c‖
    · have h0 : s ⁻¹' {c} =ᵐ[μ] (∅ : Set ℝ) := ae_eq_empty.mpr (hnull_big c hc hlt)
      have hm := ae_eq_iff_mem.mp ((mapSet_ae_eq α (s.measurableSet_fiber c) .empty h0).trans (mapSet_empty α))
      filter_upwards [hm] with x hx _
      change x ∉ mapSet α (s ⁻¹' {c}) (s.measurableSet_fiber c)
      simpa using hx
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  filter_upwards [mapSF_coeFn α s, aePartition_unique (mapPart α (sfPartition s)), hbad] with
    x hx ⟨c, ⟨hc, hxc⟩, hcu⟩ hb
  rw [hx, evalPart_eq_at (mapPart α (sfPartition s)) id hc hxc (fun k hk hxk => hcu k ⟨hk, hxk⟩)]
  by_contra hgt
  push Not at hgt
  exact hb c hc hgt hxc

/-- Submodule of `Lp ℂ ⊤ μ` consisting of classes represented by simple functions. -/
private def SimpleSub : Submodule ℂ (Lp ℂ ⊤ μ) where
  carrier := {f | ∃ s : SimpleFunc ℝ ℂ, f = (simpleFunc_memLp s).toLp s}
  zero_mem' := ⟨SimpleFunc.const ℝ (0 : ℂ), by
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ ⊤ μ, MemLp.coeFn_toLp (simpleFunc_memLp (SimpleFunc.const ℝ (0 : ℂ)))] with x h1 h2
    rw [h1, h2]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨s + t, ?_⟩
    apply Lp.ext
    have h1 := Lp.coeFn_add ((simpleFunc_memLp s).toLp s) ((simpleFunc_memLp t).toLp t)
    have h2 := MemLp.coeFn_toLp (simpleFunc_memLp s)
    have h3 := MemLp.coeFn_toLp (simpleFunc_memLp t)
    have h4 := MemLp.coeFn_toLp (simpleFunc_memLp (s + t))
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.add_apply, hx2, hx3, hx4]; rfl
  smul_mem' := by
    rintro a _ ⟨s, rfl⟩
    refine ⟨a • s, ?_⟩
    apply Lp.ext
    have h1 := Lp.coeFn_smul a ((simpleFunc_memLp s).toLp s)
    have h2 := MemLp.coeFn_toLp (simpleFunc_memLp s)
    have h3 := MemLp.coeFn_toLp (simpleFunc_memLp (a • s))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, hx2, hx3]; rfl

/-- Density of `SimpleSub` in `Lp ℂ ⊤ μ` via grid snapping. -/
private lemma dense_simpleSub : Dense (SimpleSub : Set (Lp ℂ ⊤ μ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let M : ℝ := ‖f‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < 4 * M / ε := by positivity
    exact Nat.cast_pos.mp (this.trans hN)
  let h : ℝ := 2 * M / (N : ℝ)
  have hhpos : 0 < h := by positivity
  have hhlt : 2 * h < ε := by
    have h1 : 4 * M < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : 2 * h = 4 * M / (N : ℝ) := by unfold h; ring
    rw [h2, div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    linarith
  let snapR : ℝ → ℝ := fun t => if |t| ≤ M then -M + (⌊(t + M) / h⌋₊ : ℝ) * h else 0
  let snap : ℂ → ℂ := fun z => (snapR z.re : ℂ) + (snapR z.im : ℂ) * Complex.I
  have hsnapR_meas : Measurable snapR := by
    refine Measurable.ite (measurableSet_le measurable_abs measurable_const) ?_ measurable_const
    have hfl : Measurable (fun t : ℝ => (⌊(t + M) / h⌋₊ : ℝ)) :=
      (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (Nat.measurable_floor.comp ((measurable_id.add measurable_const).div_const h))
    exact measurable_const.add (hfl.mul_const h)
  have hsnap_meas : Measurable snap :=
    (Complex.continuous_ofReal.measurable.comp (hsnapR_meas.comp Complex.measurable_re)).add
      ((Complex.continuous_ofReal.measurable.comp (hsnapR_meas.comp Complex.measurable_im)).mul_const Complex.I)
  have hsnapR_fin : (Set.range snapR).Finite := by
    have hsub : Set.range snapR ⊆ {0} ∪ (fun k : Fin (N + 1) => -M + (k : ℝ) * h) '' Set.univ := by
      rintro _ ⟨t, rfl⟩
      by_cases ht : |t| ≤ M
      · right
        have hle_M : t ≤ M := (le_abs_self t).trans ht
        have hdiv_le : (t + M) / h ≤ (N : ℝ) := by
          rw [div_le_iff₀ hhpos]
          have : (N : ℝ) * h = 2 * M := by unfold h; field_simp
          linarith
        have hfl : ⌊(t + M) / h⌋₊ ≤ N := Nat.floor_le_of_le hdiv_le
        refine ⟨⟨⌊(t + M) / h⌋₊, Nat.lt_succ_of_le hfl⟩, Set.mem_univ _, ?_⟩
        simp [snapR, ht]
      · left; simp [snapR, ht]
    exact ((Set.finite_singleton 0).union (Set.toFinite _)).subset hsub
  have hsnap_fin : (Set.range snap).Finite := by
    have hsub : Set.range snap ⊆
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Set.range snapR ×ˢ Set.range snapR) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨(snapR z.re, snapR z.im), ⟨⟨z.re, rfl⟩, ⟨z.im, rfl⟩⟩, rfl⟩
    exact ((hsnapR_fin.prod hsnapR_fin).image _).subset hsub
  let g : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hg_ae : (f : ℝ → ℂ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  let s : SimpleFunc ℝ ℂ := {
    toFun := snap ∘ g
    measurableSet_fiber' := fun z => (hsnap_meas.comp hg_meas) (measurableSet_singleton z)
    finite_range' := hsnap_fin.subset (Set.range_comp_subset_range g snap)
  }
  refine ⟨(simpleFunc_memLp s).toLp s, ?_, ⟨s, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hbd : ∀ᵐ x ∂μ, ‖((simpleFunc_memLp s).toLp s - f) x‖ ≤ 2 * h := by
    have hsub := Lp.coeFn_sub ((simpleFunc_memLp s).toLp s) f
    have hs_ae := MemLp.coeFn_toLp (simpleFunc_memLp s)
    filter_upwards [hsub, hs_ae, hg_ae, lp_ae_norm_le f] with x hxsub hxs hxg hnorm
    rw [hxsub, Pi.sub_apply, hxs, hxg]
    have hgn : ‖g x‖ ≤ M := by
      rw [← hxg]
      linarith
    have hsnap_err : ∀ t : ℝ, |t| ≤ M → |snapR t - t| ≤ h := fun t ht => by
      have ht_lo : -M ≤ t := neg_le_of_abs_le ht
      have hnn : 0 ≤ (t + M) / h := div_nonneg (by linarith) hhpos.le
      have hfl1 : (⌊(t + M) / h⌋₊ : ℝ) ≤ (t + M) / h := Nat.floor_le hnn
      have hfl2 : (t + M) / h < (⌊(t + M) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (⌊(t + M) / h⌋₊ : ℝ) * h ≤ t + M := (le_div_iff₀ hhpos).mp hfl1
      have h2 : t + M < ((⌊(t + M) / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hhpos).mp hfl2
      simp only [snapR, ht, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith
    have hre : |(g x).re| ≤ M := (Complex.abs_re_le_norm (g x)).trans hgn
    have him : |(g x).im| ≤ M := (Complex.abs_im_le_norm (g x)).trans hgn
    have hdiff_re : (s x - g x).re = snapR (g x).re - (g x).re := by
      simp [s, snap]
    have hdiff_im : (s x - g x).im = snapR (g x).im - (g x).im := by
      simp [s, snap]
    calc ‖s x - g x‖ ≤ |(s x - g x).re| + |(s x - g x).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |snapR (g x).re - (g x).re| + |snapR (g x).im - (g x).im| := by rw [hdiff_re, hdiff_im]
      _ ≤ h + h := add_le_add (hsnap_err _ hre) (hsnap_err _ him)
      _ = 2 * h := by ring
  exact (lp_norm_le_of_ae (by positivity) hbd).trans_lt hhlt

private noncomputable def chooseSF (x : SimpleSub) : SimpleFunc ℝ ℂ :=
  Classical.choose (show ∃ s : SimpleFunc ℝ ℂ, (x : Lp ℂ ⊤ μ) = (simpleFunc_memLp s).toLp s from x.2)

private lemma chooseSF_spec (x : SimpleSub) :
    (x : Lp ℂ ⊤ μ) = (simpleFunc_memLp (chooseSF x)).toLp (chooseSF x) :=
  Classical.choose_spec (show ∃ s : SimpleFunc ℝ ℂ, (x : Lp ℂ ⊤ μ) = (simpleFunc_memLp s).toLp s from x.2)

private noncomputable def buildPi (α : BoolHom) : Lp ℂ ⊤ μ →L[ℂ] Lp ℂ ⊤ μ := by
  let f₀ : SimpleSub →ₗ[ℂ] Lp ℂ ⊤ μ := {
    toFun := fun x => mapSF α (chooseSF x)
    map_add' := fun x y => by
      let s := chooseSF x
      let t := chooseSF y
      let u := chooseSF (x + y)
      have hs : (x : Lp ℂ ⊤ μ) = (simpleFunc_memLp s).toLp s := chooseSF_spec x
      have ht : (y : Lp ℂ ⊤ μ) = (simpleFunc_memLp t).toLp t := chooseSF_spec y
      have hu : ((x + y : SimpleSub) : Lp ℂ ⊤ μ) = (simpleFunc_memLp u).toLp u := chooseSF_spec (x + y)
      have h_eq : (u : ℝ → ℂ) =ᵐ[μ] (s + t : SimpleFunc ℝ ℂ) := by
        have h1 : (simpleFunc_memLp u).toLp u = (simpleFunc_memLp s).toLp s + (simpleFunc_memLp t).toLp t := by
          rw [← hu, ← hs, ← ht]; rfl
        have h2 := Lp.coeFn_add ((simpleFunc_memLp s).toLp s) ((simpleFunc_memLp t).toLp t)
        filter_upwards [MemLp.coeFn_toLp (simpleFunc_memLp u), h1 ▸ h2,
          MemLp.coeFn_toLp (simpleFunc_memLp s), MemLp.coeFn_toLp (simpleFunc_memLp t)] with z hz1 hz2 hz3 hz4
        rw [← hz1, hz2, Pi.add_apply, hz3, hz4]; rfl
      rw [mapSF_congr α u (s + t) h_eq]
      apply Lp.ext
      exact (mapSF_map_op α s t (· + ·) (s + t) fun _ => rfl).trans (Lp.coeFn_add _ _).symm
    map_smul' := fun a x => by
      let s := chooseSF x
      let u := chooseSF (a • x)
      have hs : (x : Lp ℂ ⊤ μ) = (simpleFunc_memLp s).toLp s := chooseSF_spec x
      have hu : ((a • x : SimpleSub) : Lp ℂ ⊤ μ) = (simpleFunc_memLp u).toLp u := chooseSF_spec (a • x)
      have h_eq : (u : ℝ → ℂ) =ᵐ[μ] (a • s : SimpleFunc ℝ ℂ) := by
        have h1 : (simpleFunc_memLp u).toLp u = a • (simpleFunc_memLp s).toLp s := by
          rw [← hu, ← hs]; rfl
        have h2 := Lp.coeFn_smul a ((simpleFunc_memLp s).toLp s)
        filter_upwards [MemLp.coeFn_toLp (simpleFunc_memLp u), h1 ▸ h2,
          MemLp.coeFn_toLp (simpleFunc_memLp s)] with z hz1 hz2 hz3
        rw [← hz1, hz2, Pi.smul_apply, hz3]; rfl
      rw [mapSF_congr α u (a • s) h_eq]
      apply Lp.ext
      exact (mapSF_map_unary α s (a * ·) (a • s) fun _ => rfl).trans (Lp.coeFn_smul a _).symm
  }
  let g₀ : SimpleSub →L[ℂ] Lp ℂ ⊤ μ := f₀.mkContinuous 1 fun x => by
    rw [one_mul]
    have hx := chooseSF_spec x
    have hle := mapSF_norm_le α (chooseSF x)
    rw [← hx] at hle
    exact hle
  exact g₀.extend SimpleSub.subtypeL

private lemma buildPi_apply_sf (α : BoolHom) (s : SimpleFunc ℝ ℂ) :
    buildPi α ((simpleFunc_memLp s).toLp s) = mapSF α s := by
  let x : SimpleSub := ⟨(simpleFunc_memLp s).toLp s, ⟨s, rfl⟩⟩
  have hdense : DenseRange SimpleSub.subtypeL := by
    change Dense (Set.range (Subtype.val : SimpleSub → Lp ℂ ⊤ μ))
    rw [Subtype.range_coe_subtype]
    exact dense_simpleSub
  have hunif : IsUniformInducing SimpleSub.subtypeL := ⟨rfl⟩
  change buildPi α (SimpleSub.subtypeL x) = mapSF α s
  unfold buildPi
  rw [ContinuousLinearMap.extend_eq _ hdense hunif x]
  change mapSF α (chooseSF x) = mapSF α s
  apply mapSF_congr α
  have hEq : (simpleFunc_memLp (chooseSF x)).toLp (chooseSF x) =
      (simpleFunc_memLp s).toLp s := (chooseSF_spec x).symm
  have h1 := MemLp.coeFn_toLp (simpleFunc_memLp (chooseSF x))
  have h2 := MemLp.coeFn_toLp (simpleFunc_memLp s)
  filter_upwards [h1, hEq ▸ h2] with z hz1 hz2
  exact hz1.symm.trans hz2

private lemma buildPi_norm_le (α : BoolHom) (f : Lp ℂ ⊤ μ) : ‖buildPi α f‖ ≤ ‖f‖ := by
  have hle : ∀ x ∈ (SimpleSub : Set (Lp ℂ ⊤ μ)), ‖buildPi α x‖ ≤ ‖x‖ := by
    rintro _ ⟨s, rfl⟩
    rw [buildPi_apply_sf]
    exact mapSF_norm_le α s
  have hclosed : IsClosed {y : Lp ℂ ⊤ μ | ‖buildPi α y‖ ≤ ‖y‖} :=
    isClosed_le (continuous_norm.comp (buildPi α).continuous) continuous_norm
  exact (dense_simpleSub.closure_eq ▸ hclosed.closure_subset_iff.mpr hle) (Set.mem_univ f)

private lemma lp_norm_star_sub_star (f g : Lp ℂ ⊤ μ) : ‖star f - star g‖ ≤ ‖f - g‖ := by
  refine lp_norm_le_of_ae (norm_nonneg (f - g)) ?_
  filter_upwards [Lp.coeFn_sub (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g,
    Lp.coeFn_sub f g, lp_ae_norm_le (f - g)] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, Pi.star_apply, Pi.star_apply, ← star_sub, norm_star]
  rwa [h4, Pi.sub_apply] at h5

private lemma buildPi_star (α : BoolHom) (f : Lp ℂ ⊤ μ) :
    buildPi α (star f) = star (buildPi α f) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm]
  obtain ⟨f', hf'ball, ⟨s, rfl⟩⟩ := Metric.dense_iff.mp dense_simpleSub f (ε / 2) (by linarith)
  let sf := (simpleFunc_memLp s).toLp s
  have hds : ‖sf - f‖ < ε / 2 := by simpa [dist_eq_norm] using hf'ball
  let sStar : SimpleFunc ℝ ℂ := s.map star
  have hstar_eq : star sf = (simpleFunc_memLp sStar).toLp sStar := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star sf, MemLp.coeFn_toLp (simpleFunc_memLp s),
      MemLp.coeFn_toLp (simpleFunc_memLp sStar)] with x hx1 hx2 hx3
    rw [hx1, Pi.star_apply, hx2, hx3]; rfl
  have hpi_sf : buildPi α (star sf) = star (buildPi α sf) := by
    rw [hstar_eq, buildPi_apply_sf, buildPi_apply_sf]
    apply Lp.ext
    exact (mapSF_map_unary α s star sStar fun _ => rfl).trans (Lp.coeFn_star (mapSF α s)).symm
  calc ‖buildPi α (star f) - star (buildPi α f)‖
      = ‖(buildPi α (star f) - buildPi α (star sf)) +
          (star (buildPi α sf) - star (buildPi α f))‖ := by rw [← hpi_sf]; abel_nf
    _ ≤ ‖buildPi α (star f - star sf)‖ + ‖star (buildPi α sf) - star (buildPi α f)‖ := by
        rw [map_sub]; exact norm_add_le _ _
    _ ≤ ‖star f - star sf‖ + ‖buildPi α sf - buildPi α f‖ :=
        add_le_add (buildPi_norm_le α _) (lp_norm_star_sub_star _ _)
    _ ≤ ‖f - sf‖ + ‖sf - f‖ := by
        rw [← map_sub]
        exact add_le_add (lp_norm_star_sub_star f sf) (buildPi_norm_le α _)
    _ = ‖sf - f‖ + ‖sf - f‖ := by rw [norm_sub_rev]
    _ ≤ ε / 2 + ε / 2 := add_le_add hds.le hds.le
    _ = ε := by ring

private lemma buildPi_mul (α : BoolHom) (f g h : Lp ℂ ⊤ μ)
    (hmul : (h : ℝ →ₘ[μ] ℂ) = (f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ)) :
    (buildPi α h : ℝ →ₘ[μ] ℂ) = (buildPi α f : ℝ →ₘ[μ] ℂ) * (buildPi α g : ℝ →ₘ[μ] ℂ) := by
  have hprod_mem : MemLp (fun x => buildPi α f x * buildPi α g x) ⊤ μ := by
    refine ⟨((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)), ?_⟩
    have hbd : ∀ᵐ x ∂μ, ‖buildPi α f x * buildPi α g x‖ ≤ ‖buildPi α f‖ * ‖buildPi α g‖ := by
      filter_upwards [lp_ae_norm_le (buildPi α f), lp_ae_norm_le (buildPi α g)] with x hx1 hx2
      rw [norm_mul]
      exact mul_le_mul hx1 hx2 (norm_nonneg _) (norm_nonneg _)
    exact lt_of_le_of_lt (eLpNorm_le_of_ae_bound hbd) (by simp [ENNReal.mul_lt_top])
  let rhs : Lp ℂ ⊤ μ := hprod_mem.toLp (fun x => buildPi α f x * buildPi α g x)
  suffices heq : buildPi α h = rhs by
    apply AEEqFun.ext
    have h1 : (buildPi α h : ℝ → ℂ) =ᵐ[μ] fun x => buildPi α f x * buildPi α g x :=
      heq ▸ MemLp.coeFn_toLp hprod_mem
    exact h1.trans (AEEqFun.coeFn_mul _ _).symm
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm]
  let M : ℝ := max (‖f‖ + 1) (‖g‖ + 1)
  have hMpos : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (4 * M))
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨f', hf'ball, ⟨sf, rfl⟩⟩ := Metric.dense_iff.mp dense_simpleSub f δ hδpos
  obtain ⟨g', hg'ball, ⟨sg, rfl⟩⟩ := Metric.dense_iff.mp dense_simpleSub g δ hδpos
  let f₀ := (simpleFunc_memLp sf).toLp sf
  let g₀ := (simpleFunc_memLp sg).toLp sg
  have hdf : ‖f₀ - f‖ < δ := by simpa [dist_eq_norm] using hf'ball
  have hdg : ‖g₀ - g‖ < δ := by simpa [dist_eq_norm] using hg'ball
  have hf0_le : ‖f₀‖ ≤ M := by
    have h1 : ‖f₀‖ ≤ ‖f‖ + ‖f₀ - f‖ := norm_le_insert' f₀ f
    have h2 : δ ≤ 1 := min_le_left _ _
    have h3 : ‖f‖ + 1 ≤ M := le_max_left _ _
    linarith
  have hg_le : ‖g‖ ≤ M := by
    have : ‖g‖ + 1 ≤ M := le_max_right _ _
    linarith
  let prodSF : SimpleFunc ℝ ℂ := sf * sg
  let h₀ := (simpleFunc_memLp prodSF).toLp prodSF
  have h_diff1 : ‖h₀ - h‖ ≤ 2 * M * δ := by
    refine lp_norm_le_of_ae (by positivity) ?_
    have hmul_ae : (h : ℝ → ℂ) =ᵐ[μ] fun x => f x * g x := by
      have h1 : (h : ℝ → ℂ) =ᵐ[μ] ((f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ) : ℝ →ₘ[μ] ℂ) := by
        rw [hmul]
      exact h1.trans (AEEqFun.coeFn_mul _ _)
    filter_upwards [Lp.coeFn_sub h₀ h, MemLp.coeFn_toLp (simpleFunc_memLp prodSF), hmul_ae,
      Lp.coeFn_sub f₀ f, Lp.coeFn_sub g₀ g, MemLp.coeFn_toLp (simpleFunc_memLp sf),
      MemLp.coeFn_toLp (simpleFunc_memLp sg), lp_ae_norm_le (f₀ - f), lp_ae_norm_le (g₀ - g),
      lp_ae_norm_le f₀, lp_ae_norm_le g] with
      x hxsub hxp hxh hxdf hxdg hxsf hxsg hndf hndg hnf0 hng
    rw [hxsub, Pi.sub_apply, hxp, hxh]
    have hprod_val : prodSF x = f₀ x * g₀ x := by
      show sf x * sg x = f₀ x * g₀ x
      rw [hxsf, hxsg]
    rw [hprod_val]
    have hsplit : f₀ x * g₀ x - f x * g x = f₀ x * (g₀ x - g x) + (f₀ x - f x) * g x := by ring
    rw [hsplit]
    calc ‖f₀ x * (g₀ x - g x) + (f₀ x - f x) * g x‖
        ≤ ‖f₀ x * (g₀ x - g x)‖ + ‖(f₀ x - f x) * g x‖ := norm_add_le _ _
      _ = ‖f₀ x‖ * ‖(g₀ - g) x‖ + ‖(f₀ - f) x‖ * ‖g x‖ := by
          rw [norm_mul, norm_mul, hxdg, hxdf, Pi.sub_apply, Pi.sub_apply]
      _ ≤ M * δ + δ * M := add_le_add
          (mul_le_mul (hnf0.trans hf0_le) (hndg.trans hdg.le) (norm_nonneg _) hMpos.le)
          (mul_le_mul (hndf.trans hdf.le) (hng.trans hg_le) (norm_nonneg _) hδpos.le)
      _ = 2 * M * δ := by ring
  have h_diff2 : ‖buildPi α h₀ - rhs‖ ≤ 2 * M * δ := by
    refine lp_norm_le_of_ae (by positivity) ?_
    have hpi_h0 : (buildPi α h₀ : ℝ → ℂ) =ᵐ[μ] fun x => buildPi α f₀ x * buildPi α g₀ x := by
      rw [buildPi_apply_sf α prodSF, buildPi_apply_sf α sf, buildPi_apply_sf α sg]
      exact mapSF_map_op α sf sg (· * ·) prodSF fun _ => rfl
    have hnf0' : ‖buildPi α f₀‖ ≤ M := (buildPi_norm_le α f₀).trans hf0_le
    have hng' : ‖buildPi α g‖ ≤ M := (buildPi_norm_le α g).trans hg_le
    have hndf' : ‖buildPi α f₀ - buildPi α f‖ ≤ δ := by
      rw [← map_sub]; exact (buildPi_norm_le α _).trans hdf.le
    have hndg' : ‖buildPi α g₀ - buildPi α g‖ ≤ δ := by
      rw [← map_sub]; exact (buildPi_norm_le α _).trans hdg.le
    filter_upwards [Lp.coeFn_sub (buildPi α h₀) rhs, hpi_h0, MemLp.coeFn_toLp hprod_mem,
      Lp.coeFn_sub (buildPi α f₀) (buildPi α f), Lp.coeFn_sub (buildPi α g₀) (buildPi α g),
      lp_ae_norm_le (buildPi α f₀), lp_ae_norm_le (buildPi α g),
      lp_ae_norm_le (buildPi α f₀ - buildPi α f), lp_ae_norm_le (buildPi α g₀ - buildPi α g)] with
      x hxsub hxh0 hxr hxdf hxdg hnf0_x hng_x hndf_x hndg_x
    rw [hxsub, Pi.sub_apply, hxh0, hxr]
    have hsplit : buildPi α f₀ x * buildPi α g₀ x - buildPi α f x * buildPi α g x =
        buildPi α f₀ x * (buildPi α g₀ x - buildPi α g x) +
        (buildPi α f₀ x - buildPi α f x) * buildPi α g x := by ring
    rw [hsplit]
    calc ‖buildPi α f₀ x * (buildPi α g₀ x - buildPi α g x) +
          (buildPi α f₀ x - buildPi α f x) * buildPi α g x‖
        ≤ ‖buildPi α f₀ x * (buildPi α g₀ x - buildPi α g x)‖ +
          ‖(buildPi α f₀ x - buildPi α f x) * buildPi α g x‖ := norm_add_le _ _
      _ = ‖buildPi α f₀ x‖ * ‖(buildPi α g₀ - buildPi α g) x‖ +
          ‖(buildPi α f₀ - buildPi α f) x‖ * ‖buildPi α g x‖ := by
          rw [norm_mul, norm_mul, hxdg, hxdf, Pi.sub_apply, Pi.sub_apply]
      _ ≤ M * δ + δ * M := add_le_add
          (mul_le_mul (hnf0_x.trans hnf0') (hndg_x.trans hndg') (norm_nonneg _) hMpos.le)
          (mul_le_mul (hndf_x.trans hndf') (hng_x.trans hng') (norm_nonneg _) hδpos.le)
      _ = 2 * M * δ := by ring
  have hδle : δ ≤ ε / (4 * M) := min_le_right _ _
  have h4M : 4 * M * δ ≤ ε := by
    calc 4 * M * δ ≤ 4 * M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hδle (by positivity)
      _ = ε := by field_simp
  calc ‖buildPi α h - rhs‖
      = ‖(buildPi α h - buildPi α h₀) + (buildPi α h₀ - rhs)‖ := by abel_nf
    _ ≤ ‖buildPi α h - buildPi α h₀‖ + ‖buildPi α h₀ - rhs‖ := norm_add_le _ _
    _ = ‖buildPi α (h₀ - h)‖ + ‖buildPi α h₀ - rhs‖ := by
        rw [← map_sub, ← neg_sub h₀ h, map_neg, norm_neg]
    _ ≤ ‖h₀ - h‖ + ‖buildPi α h₀ - rhs‖ := add_le_add (buildPi_norm_le α _) le_rfl
    _ ≤ 2 * M * δ + 2 * M * δ := add_le_add h_diff1 h_diff2
    _ = 4 * M * δ := by ring
    _ ≤ ε := h4M

/-! ### Section 6: Fixing continuous functions and non-identity -/

private lemma buildPi_fixes_Ico_step (α : BoolHom)
    (hIco : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      α.toFun (mkMA (Set.Ico a b) measurableSet_Ico) = mkMA (Set.Ico a b) measurableSet_Ico)
    (N : ℕ) (hN : 0 < N) (φ : ℝ → ℂ) :
    let stepFun : ℝ → ℂ := fun x =>
      ∑ k ∈ Finset.range N,
        (Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)).indicator (fun _ => φ ((k : ℝ) / N)) x
    ∃ s : SimpleFunc ℝ ℂ, (∀ x, s x = stepFun x) ∧
      buildPi α ((simpleFunc_memLp s).toLp s) = (simpleFunc_memLp s).toLp s := by
  intro stepFun
  have hmeas : Measurable stepFun :=
    Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ico
  have hfin : (Set.range stepFun).Finite := by
    have hsub : Set.range stepFun ⊆ {0} ∪ (fun k : Fin N => φ ((k : ℝ) / N)) '' Set.univ := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : ∃ k ∈ Finset.range N, x ∈ Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)
      · obtain ⟨k, hk, hxk⟩ := hx
        right
        refine ⟨⟨k, Finset.mem_range.mp hk⟩, Set.mem_univ _, ?_⟩
        show φ ((k : ℝ) / N) = stepFun x
        symm
        unfold stepFun
        rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j hj hne
          have hnot : x ∉ Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
            rintro ⟨hj1, hj2⟩
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
              have : ((j : ℝ) + 1) / N ≤ (k : ℝ) / N := div_le_div_of_nonneg_right hle hNpos.le
              linarith [hxk.1]
            · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
              have : ((k : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hle hNpos.le
              linarith [hxk.2]
          simp [hnot]
        · intro hnot; exact (hnot hk).elim
      · left
        push Not at hx
        simp only [Set.mem_singleton_iff]
        unfold stepFun
        exact Finset.sum_eq_zero fun k hk => by simp [hx k hk]
    exact ((Set.finite_singleton 0).union (Set.toFinite _)).subset hsub
  let s : SimpleFunc ℝ ℂ := {
    toFun := stepFun
    measurableSet_fiber' := fun z => hmeas (measurableSet_singleton z)
    finite_range' := hfin
  }
  refine ⟨s, fun _ => rfl, ?_⟩
  rw [buildPi_apply_sf]
  let P : AePartition (Fin N) := {
    I := Finset.univ
    sets := fun k => Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)
    meas := fun _ => measurableSet_Ico
    disj := fun i _ j _ hne => by
      have hempty : Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩
          Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hi1, hi2⟩ hj1 hj2
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          have := div_le_div_of_nonneg_right hle hNpos.le
          linarith
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          have := div_le_div_of_nonneg_right hle hNpos.le
          linarith
      rw [hempty, measure_empty]
    cover := by
      filter_upwards [ae_mem_Ico_zero_one] with x ⟨hx0, hx1⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hfl_lt : ⌊x * N⌋₊ < N := by
        have h1 : x * N < N := by nlinarith
        exact (Nat.floor_lt (mul_nonneg hx0 hNpos.le)).mpr h1
      refine ⟨⟨⌊x * N⌋₊, hfl_lt⟩, Finset.mem_univ _, ?_, ?_⟩
      · rw [div_le_iff₀ hNpos]
        exact Nat.floor_le (mul_nonneg hx0 hNpos.le)
      · rw [lt_div_iff₀ hNpos]
        exact Nat.lt_floor_add_one (x * N)
  }
  let c : Fin N → ℂ := fun k => φ ((k : ℝ) / N)
  have hs_eq : evalPart (sfPartition s) id =ᵐ[μ] evalPart P c := by
    refine Eventually.of_forall fun x => ?_
    rw [evalPart_sfPartition]
    show stepFun x = ∑ k : Fin N, (P.sets k).indicator (fun _ => c k) x
    unfold stepFun
    rw [Fin.sum_univ_eq_sum_range (fun k => (Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)).indicator (fun _ => φ ((k : ℝ) / N)) x)]
  have hmap_eq : ∀ k : Fin N, (mapPart α P).sets k =ᵐ[μ] P.sets k := fun k => by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have ha : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hab : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hb : ((k : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    change repMA (α.toFun (mkMA (Set.Ico _ _) measurableSet_Ico)) =ᵐ[μ] Set.Ico _ _
    rw [hIco _ _ ha hab hb]
    exact repMA_mkMA measurableSet_Ico
  apply Lp.ext
  have h1 := mapSF_coeFn α s
  have h2 := mapPart_congr α (sfPartition s) id P c hs_eq
  have h3 : evalPart (mapPart α P) c =ᵐ[μ] evalPart P c := by
    have hall : ∀ᵐ x ∂μ, ∀ k : Fin N, x ∈ (mapPart α P).sets k ↔ x ∈ P.sets k := by
      rw [ae_all_iff]
      exact fun k => ae_eq_iff_mem.mp (hmap_eq k)
    filter_upwards [hall] with x hx
    unfold evalPart
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hxk : x ∈ P.sets k
    · simp [hxk, (hx k).mpr hxk]
    · simp [hxk, mt (hx k).mp hxk]
  have h4 := MemLp.coeFn_toLp (simpleFunc_memLp s)
  have h5 : evalPart (sfPartition s) id =ᵐ[μ] (s : ℝ → ℂ) :=
    Eventually.of_forall (evalPart_sfPartition s)
  exact h1.trans (h2.trans (h3.trans (hs_eq.symm.trans (h5.trans h4.symm))))

private lemma buildPi_fixes_continuous (α : BoolHom)
    (hIco : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      α.toFun (mkMA (Set.Ico a b) measurableSet_Ico) = mkMA (Set.Ico a b) measurableSet_Ico)
    (f : Lp ℂ ⊤ μ) (φ : ℝ → ℂ) (hφ : Continuous φ) (hf : (f : ℝ → ℂ) =ᵐ[μ] φ) :
    buildPi α f = f := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm]
  have huc : UniformContinuousOn φ (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1 / δ).trans hN)
  have h1N_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  obtain ⟨s, hs_eq, hpi_s⟩ := buildPi_fixes_Ico_step α hIco N hNpos φ
  let sf := (simpleFunc_memLp s).toLp s
  have hdiff : ‖f - sf‖ ≤ ε / 2 := by
    refine lp_norm_le_of_ae (by linarith) ?_
    filter_upwards [Lp.coeFn_sub f sf, hf, MemLp.coeFn_toLp (simpleFunc_memLp s), ae_mem_Ico_zero_one] with
      x hxsub hxf hxs ⟨hx0, hx1⟩
    rw [hxsub, Pi.sub_apply, hxf, hxs, hs_eq]
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let k : ℕ := ⌊x * N⌋₊
    have hk_lt : k < N := (Nat.floor_lt (mul_nonneg hx0 hNposR.le)).mpr (by nlinarith)
    have hxk : x ∈ Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
      ⟨(div_le_iff₀ hNposR).mpr (Nat.floor_le (mul_nonneg hx0 hNposR.le)),
       (lt_div_iff₀ hNposR).mpr (Nat.lt_floor_add_one (x * N))⟩
    have hstep_val : (∑ j ∈ Finset.range N,
        (Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ => φ ((j : ℝ) / N)) x) =
        φ ((k : ℝ) / N) := by
      rw [Finset.sum_eq_single k]
      · simp [hxk]
      · intro j hj hne
        have hnot : x ∉ Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
          rintro ⟨hj1, hj2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
            have := div_le_div_of_nonneg_right hle hNposR.le
            linarith [hxk.1]
          · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
            have := div_le_div_of_nonneg_right hle hNposR.le
            linarith [hxk.2]
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk_lt)).elim
    dsimp only
    rw [hstep_val]
    have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNposR).mpr (by exact_mod_cast hk_lt.le)⟩
    have hdist : dist x ((k : ℝ) / N) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.1)]
      have h1 : x - (k : ℝ) / N < ((k : ℝ) + 1) / N - (k : ℝ) / N := sub_lt_sub_right hxk.2 _
      have h2 : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
      linarith
    have := hδ x ⟨hx0, hx1.le⟩ ((k : ℝ) / N) hk_mem hdist
    rw [dist_eq_norm] at this
    exact this.le
  have hpi_sf : buildPi α sf = sf := hpi_s
  calc ‖buildPi α f - f‖
      = ‖(buildPi α f - buildPi α sf) + (sf - f)‖ := by rw [hpi_sf]; abel_nf
    _ ≤ ‖buildPi α f - buildPi α sf‖ + ‖sf - f‖ := norm_add_le _ _
    _ = ‖buildPi α (f - sf)‖ + ‖f - sf‖ := by rw [← map_sub, norm_sub_rev]
    _ ≤ ‖f - sf‖ + ‖f - sf‖ := add_le_add (buildPi_norm_le α _) le_rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff hdiff
    _ = ε := by ring

private lemma buildPi_ne_id (α : BoolHom) (hzero : α.toFun uMAᶜ = ⊥) :
    (buildPi α).toLinearMap ≠ LinearMap.id := by
  intro heq
  let s : SimpleFunc ℝ ℂ :=
    SimpleFunc.piecewise denseOpenᶜ denseOpen_measurable.compl
      (SimpleFunc.const ℝ (1 : ℂ)) (SimpleFunc.const ℝ (0 : ℂ))
  let f : Lp ℂ ⊤ μ := (simpleFunc_memLp s).toLp s
  have hfix : buildPi α f = f := by
    have := congrArg (fun L : Lp ℂ ⊤ μ →ₗ[ℂ] Lp ℂ ⊤ μ => L f) heq
    exact this
  have hpi_zero : buildPi α f = 0 := by
    rw [buildPi_apply_sf]
    apply Lp.ext
    have h1 := mapSF_coeFn α s
    let P : AePartition Bool := {
      I := Finset.univ
      sets := fun b => if b then denseOpenᶜ else denseOpen
      meas := fun b => by cases b <;> [exact denseOpen_measurable; exact denseOpen_measurable.compl]
      disj := fun i _ j _ hne => by
        cases i <;> cases j
        · exact (hne rfl).elim
        · simp [Set.inter_compl_self]
        · simp [Set.compl_inter_self]
        · exact (hne rfl).elim
      cover := Eventually.of_forall fun x => by
        by_cases hx : x ∈ denseOpen
        · exact ⟨false, Finset.mem_univ _, hx⟩
        · exact ⟨true, Finset.mem_univ _, hx⟩
    }
    let c : Bool → ℂ := fun b => if b then 1 else 0
    have hs_eq : evalPart (sfPartition s) id =ᵐ[μ] evalPart P c := by
      refine Eventually.of_forall fun x => ?_
      rw [evalPart_sfPartition]
      unfold evalPart
      rw [Fintype.sum_bool]
      by_cases hx : x ∈ denseOpen
      · have hnot : x ∉ denseOpenᶜ := not_not.mpr hx
        simp [s, P, c, SimpleFunc.piecewise_apply, hnot, hx]
      · simp [s, P, c, SimpleFunc.piecewise_apply, hx]
    have h2 := mapPart_congr α (sfPartition s) id P c hs_eq
    have htrue_null : (mapPart α P).sets true =ᵐ[μ] (∅ : Set ℝ) := by
      change repMA (α.toFun (mkMA denseOpenᶜ denseOpen_measurable.compl)) =ᵐ[μ] (∅ : Set ℝ)
      have hmk : mkMA denseOpenᶜ denseOpen_measurable.compl = uMAᶜ := rfl
      rw [hmk, hzero]
      exact repMA_mkMA .empty
    filter_upwards [h1, h2, ae_eq_iff_mem.mp htrue_null, Lp.coeFn_zero ℂ ⊤ μ] with x hx1 hx2 hxt hxz
    rw [hx1, hx2, hxz]
    change ∑ b : Bool, ((mapPart α P).sets b).indicator (fun _ => c b) x = 0
    rw [Fintype.sum_bool]
    have hnot : x ∉ (mapPart α P).sets true := by simpa using hxt
    simp [c, hnot]
  rw [hpi_zero] at hfix
  have hfnz : f ≠ 0 := by
    intro hf0
    have hae : (s : ℝ → ℂ) =ᵐ[μ] 0 := by
      have h1 := MemLp.coeFn_toLp (simpleFunc_memLp s)
      have h2 : (f : ℝ → ℂ) =ᵐ[μ] 0 := by rw [hf0]; exact Lp.coeFn_zero ℂ ⊤ μ
      exact h1.symm.trans h2
    have hnull : μ denseOpenᶜ = 0 := by
      refine measure_eq_zero_of_ae_notMem ?_
      filter_upwards [hae] with x hx hmem
      have h1 : s x = 1 := by simp [s, SimpleFunc.piecewise_apply]; exact hmem
      have h0 : s x = 0 := hx
      exact one_ne_zero (h1.symm.trans h0)
    exact ne_of_gt mu_compl_denseOpen_pos hnull
  exact hfnz hfix.symm

end OMA_mo_447910

theorem OMA.solution : type_of% @OMA.S_mo_447910.main := by
  obtain ⟨α, hIco, hzero⟩ := OMA_mo_447910.exists_alpha
  refine ⟨(OMA_mo_447910.buildPi α).toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact OMA_mo_447910.buildPi_star α
  · exact OMA_mo_447910.buildPi_mul α
  · intro f ⟨φ, hφ, hf⟩
    exact OMA_mo_447910.buildPi_fixes_continuous α hIco f φ hφ hf
  · exact OMA_mo_447910.buildPi_ne_id α hzero
