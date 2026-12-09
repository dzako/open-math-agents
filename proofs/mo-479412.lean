import OMAStatements.S_mo_479412
import Mathlib

-- Outline.
-- Part 1: condition on the number of jumps up to time t and change variables from gaps to arrival times.
-- Part 2, alpha <= 1/2: the strong law bounds the arrival times, then the central limit theorem on dyadic
--   blocks of steps and the independence of the blocks give escape with probability one.
-- Part 2, alpha > 1/2: a Chernoff bound keeps all gaps large with positive probability and Hoeffding's
--   inequality keeps the walk inside the cage.
-- Remark on sources: the MathOverflow question 479412 has no answer and asks for literature on the lattice,
-- continuous-time case; it cites Redner's book (A Guide to First-Passage Processes) for the continuum case.
-- Part 2 is a routine consequence of standard limit theorems. I did not find a published proof of this
-- exact lattice statement.

namespace OMA.S_mo_479412.P1

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- arrival times computed from the gap sequence only -/
def arr (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, x i

lemma sum_filter_le_eq_range {M : Type*} [AddCommMonoid M] {k : ℕ} (F : ℕ → M) (i : Fin k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), F j =
      ∑ m ∈ Finset.range (i + 1), F m := by
  rw [Finset.sum_filter]
  simp_rw [Fin.le_iff_val_le_val]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ (i : ℕ) then F m else 0) k, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  have := i.isLt
  omega

/-- running sums of a finite gap vector -/
def ps {k : ℕ} (h : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), h j

/-- extension by zero -/
noncomputable def ext0 {k : ℕ} (h : Fin k → ℝ) : ℕ → ℝ :=
  fun m => if hm : m < k then h ⟨m, hm⟩ else 0

lemma ps_eq_arr {k : ℕ} (x : ℕ → ℝ) (i : Fin k) :
    ps (fun j : Fin k => x j) i = arr x (i + 1) :=
  sum_filter_le_eq_range x i

lemma restrict_ext0 {k : ℕ} (h : Fin k → ℝ) : (fun j : Fin k => ext0 h j) = h := by
  funext j
  simp [ext0, j.isLt]

lemma ps_apply_ext0 {k : ℕ} (h : Fin k → ℝ) (i : Fin k) : ps h i = arr (ext0 h) (i + 1) := by
  have := ps_eq_arr (ext0 h) i
  rwa [restrict_ext0] at this

lemma sum_eq_arr_ext0 {k : ℕ} (h : Fin k → ℝ) : ∑ i, h i = arr (ext0 h) k := by
  rw [arr, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ext0, i.isLt]

lemma pos_of_ps_mem {k : ℕ} {t : ℝ} (h : Fin k → ℝ) (hh : ps h ∈ orderedArrivals k t)
    (i : Fin k) : 0 < h i := by
  obtain ⟨hmono, hpos⟩ := hh
  obtain ⟨m, hm⟩ := i
  have hx : h ⟨m, hm⟩ = ext0 h m := by simp [ext0, hm]
  cases m with
  | zero =>
    have := (hpos ⟨0, hm⟩).1
    rw [ps_apply_ext0] at this
    simp only [arr, zero_add, Finset.sum_range_one] at this
    rw [hx]; exact this
  | succ m =>
    have h1 := hmono (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ from by simp [Fin.lt_def])
    rw [ps_apply_ext0, ps_apply_ext0] at h1
    simp only [arr, Finset.sum_range_succ] at h1
    rw [hx]; linarith

lemma probExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma probStep : IsProbabilityMeasure stepLaw :=
  ⟨by simp [stepLaw, ENNReal.inv_two_add_inv_two]⟩

lemma stepLaw_singleton (c : Bool) : stepLaw {c} = 2⁻¹ := by
  cases c <;> simp [stepLaw]

/-- the exponential density with rate one -/
noncomputable def ed (x : ℝ) : ℝ := if 0 ≤ x then Real.exp (-x) else 0

lemma measurable_ed : Measurable ed := by
  unfold ed
  exact Measurable.ite measurableSet_Ici (Real.measurable_exp.comp measurable_neg) measurable_const

lemma expMeasure_one_eq :
    expMeasure 1 = volume.withDensity (fun x => ENNReal.ofReal (ed x)) := by
  have : (gammaPDF 1 1) = fun x => ENNReal.ofReal (ed x) := by
    funext x
    have := exponentialPDF_eq 1 x
    simp only [one_mul] at this
    exact this
  rw [expMeasure, gammaMeasure, this]

lemma expMeasure_Ioi {c : ℝ} (hc : 0 ≤ c) :
    expMeasure 1 (Set.Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [expMeasure_one_eq, withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x => ENNReal.ofReal (Real.exp (-x)))]
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi c)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), integral_exp_neg_Ioi]
  · intro x hx
    simp only [Set.mem_Ioi] at hx
    simp [ed, show (0 : ℝ) ≤ x by linarith]

theorem lintegral_fin_prod : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
      ∏ i, ∫⁻ y, f i y
  | 0, f, _ => by
    simp
  | n + 1, f, hf => by
    calc ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))
        = ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
            ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
          rw [← ((measurePreserving_piFinSuccAbove
            (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          have he : ∀ p : ℝ × (Fin n → ℝ),
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p =
                Fin.cons p.1 p.2 := fun p => by
            rw [← Fin.insertNth_zero']; rfl
          simp only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      _ = (∫⁻ y, f 0 y) * ∏ i : Fin n, ∫⁻ y, f (Fin.succ i) y := by
          rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ i, f i.succ (y i))
              (hf 0).aemeasurable ?_,
            lintegral_fin_prod n (fun i => f (Fin.succ i)) (fun i => hf _)]
          exact (Finset.measurable_prod _
            (fun i _ => (hf _).comp (measurable_pi_apply i))).aemeasurable
      _ = ∏ i, ∫⁻ y, f i y := by rw [Fin.prod_univ_succ]

theorem pi_withDensity_fin (n : ℕ) (D : ℝ → ℝ) (hD : Measurable D) :
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (D y))) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, ENNReal.ofReal (D (x i))) := by
  refine (Measure.pi_eq (μ := fun _ : Fin n =>
    (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (D y))) (fun s hs => ?_))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i, ENNReal.ofReal (D (x i))) =
      fun x => ∏ i, (s i).indicator (fun y => ENNReal.ofReal (D y)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind]
  beta_reduce
  rw [lintegral_fin_prod n (fun i => (s i).indicator (fun y => ENNReal.ofReal (D y)))
    (fun i => (ENNReal.measurable_ofReal.comp hD).indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- the lower triangular all-ones matrix -/
def psMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := fun i j => if j ≤ i then 1 else 0

lemma ps_eq_toLin (k : ℕ) :
    (ps : (Fin k → ℝ) → (Fin k → ℝ)) = Matrix.toLin' (psMat k) := by
  funext h i
  rw [Matrix.toLin'_apply, ps, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct, psMat, ite_mul, one_mul, zero_mul]

lemma psMat_det (k : ℕ) : (psMat k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [psMat]
  · intro i j hij
    simp only [psMat]
    rw [if_neg]
    exact not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)

lemma ps_mp (k : ℕ) :
    MeasurePreserving (ps : (Fin k → ℝ) → (Fin k → ℝ)) volume volume := by
  rw [ps_eq_toLin]
  refine ⟨(Matrix.toLin' (psMat k)).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [psMat_det]; norm_num)]
  simp [psMat_det]

lemma map_fin {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun x (i : Fin n) => x i) =
      Measure.pi (fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun (x : ℕ → X) (i : Fin n) => x i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s' : ℕ → Set X := fun m => if hm : m < n then s ⟨m, hm⟩ else Set.univ
  have hpre : (fun (x : ℕ → X) (i : Fin n) => x i) ⁻¹' (Set.univ.pi s) =
      Set.pi (↑(Finset.range n)) s' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio, s']
    constructor
    · intro h m hm
      rw [dif_pos hm]; exact h ⟨m, hm⟩
    · intro h i
      have := h i i.isLt
      rwa [dif_pos i.isLt] at this
  have hms : ∀ m ∈ Finset.range n, MeasurableSet (s' m) := by
    intro m _
    by_cases hm : m < n
    · simp only [s', dif_pos hm]; exact hs _
    · simp only [s', dif_neg hm]; exact MeasurableSet.univ
  rw [hpre, Measure.infinitePi_pi _ hms, Finset.prod_range (fun m => μ (s' m))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [s', i.isLt]

end OMA.S_mo_479412.P1

namespace OMA.S_mo_479412.P1

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- the legality predicate of `legalCount` -/
def Legal (lower upper : ℝ → ℝ) (z : ℤ) {k : ℕ} (a : Fin k → ℝ) (b : Fin k → Bool) : Prop :=
  lower 0 < (z : ℝ) ∧ (z : ℝ) < upper 0 ∧
    ∀ i, lower (a i) < (wordSite z b i : ℝ) ∧ (wordSite z b i : ℝ) < upper (a i)

/-- the set of arrival vectors for which the word `b` is legal -/
def Lset (lower upper : ℝ → ℝ) (z : ℤ) {k : ℕ} (b : Fin k → Bool) : Set (Fin k → ℝ) :=
  {a | Legal lower upper z a b}

lemma legalCount_cast (lower upper : ℝ → ℝ) (z : ℤ) {k : ℕ} (a : Fin k → ℝ) :
    (legalCount lower upper z a : ℝ≥0∞) =
      ∑ b : Fin k → Bool, (Lset lower upper z b).indicator 1 a := by
  classical
  unfold legalCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : Legal lower upper z a b
  · have hb' : a ∈ Lset lower upper z b := hb
    simp only [Legal] at hb
    rw [Set.indicator_of_mem hb', if_pos hb]
    rfl
  · have hb' : a ∉ Lset lower upper z b := hb
    simp only [Legal] at hb
    rw [Set.indicator_of_notMem hb', if_neg hb]

lemma measurableSet_Lset (lower upper : ℝ → ℝ) (z : ℤ) (hl : Antitone lower)
    (hu : Monotone upper) {k : ℕ} (b : Fin k → Bool) :
    MeasurableSet (Lset lower upper z b) := by
  have h1 : ∀ i : Fin k, MeasurableSet {a : Fin k → ℝ | lower (a i) < (wordSite z b i : ℝ)} :=
    fun i => measurableSet_lt (hl.measurable.comp (measurable_pi_apply i)) measurable_const
  have h2 : ∀ i : Fin k, MeasurableSet {a : Fin k → ℝ | (wordSite z b i : ℝ) < upper (a i)} :=
    fun i => measurableSet_lt measurable_const (hu.measurable.comp (measurable_pi_apply i))
  have : Lset lower upper z b =
      {_a : Fin k → ℝ | lower 0 < (z : ℝ) ∧ (z : ℝ) < upper 0} ∩
        ⋂ i, ({a : Fin k → ℝ | lower (a i) < (wordSite z b i : ℝ)} ∩
          {a : Fin k → ℝ | (wordSite z b i : ℝ) < upper (a i)}) := by
    ext a
    simp only [Lset, Legal, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter (fun i => (h1 i).inter (h2 i)))

lemma measurableSet_OA (k : ℕ) (t : ℝ) : MeasurableSet (orderedArrivals k t) := by
  have : orderedArrivals k t =
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j), {a : Fin k → ℝ | a i < a j}) ∩
        ⋂ i : Fin k, ({a : Fin k → ℝ | 0 < a i} ∩ {a : Fin k → ℝ | a i ≤ t}) := by
    ext a
    simp only [orderedArrivals, StrictMono, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const))

lemma sum_le_of_ps_mem {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : Fin k → ℝ)
    (hh : ps h ∈ orderedArrivals k t) : ∑ i, h i ≤ t := by
  cases k with
  | zero => simpa using ht
  | succ k =>
    have h1 := ((hh.2) (Fin.last k)).2
    rw [ps_apply_ext0, Fin.val_last] at h1
    rw [sum_eq_arr_ext0]
    exact h1

lemma measurable_ps (k : ℕ) : Measurable (ps : (Fin k → ℝ) → (Fin k → ℝ)) := (ps_mp k).measurable

lemma pi_exp_eq (k : ℕ) :
    Measure.pi (fun _ : Fin k => expMeasure 1) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun x => ∏ i, ENNReal.ofReal (ed (x i))) := by
  rw [expMeasure_one_eq, pi_withDensity_fin k ed measurable_ed, volume_pi]

/-- the key one-block computation -/
theorem keyK (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin (k + 1) => expMeasure 1)
      {g | ps (fun i : Fin k => g (Fin.castSucc i)) ∈ A ∩ orderedArrivals k t ∧
        t < ∑ i : Fin k, g (Fin.castSucc i) + g (Fin.last k)} =
      ENNReal.ofReal (Real.exp (-t)) * volume (A ∩ orderedArrivals k t) := by
  have := probExp
  set S := A ∩ orderedArrivals k t with hSdef
  have hS : MeasurableSet S := hA.inter (measurableSet_OA k t)
  let Z : Set (ℝ × (Fin k → ℝ)) := {p | ps p.2 ∈ S ∧ t < ∑ i, p.2 i + p.1}
  have hpre : {g : Fin (k + 1) → ℝ | ps (fun i : Fin k => g (Fin.castSucc i)) ∈ S ∧
      t < ∑ i : Fin k, g (Fin.castSucc i) + g (Fin.last k)} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)) ⁻¹' Z := by
    have he : ∀ g : Fin (k + 1) → ℝ,
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k) g =
          (g (Fin.last k), fun i => g (Fin.castSucc i)) := by
      intro g
      refine Prod.ext rfl (funext fun j => ?_)
      show g ((Fin.last k).succAbove j) = g (Fin.castSucc j)
      rw [Fin.succAbove_last]
    ext g
    rw [Set.mem_preimage, he]
    rfl
  rw [hpre, (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => expMeasure 1)
    (Fin.last k)).measure_preimage_equiv]
  have hZ : MeasurableSet Z := by
    refine ((measurable_ps k).comp measurable_snd hS).inter ?_
    exact measurableSet_lt (f := fun _ => t) (g := fun p : ℝ × (Fin k → ℝ) => ∑ i, p.2 i + p.1)
      measurable_const (by fun_prop)
  rw [Measure.prod_apply_symm hZ]
  have hslice : ∀ y : Fin k → ℝ, expMeasure 1 ((fun x => (x, y)) ⁻¹' Z) =
      (ps ⁻¹' S).indicator (fun y => ENNReal.ofReal (Real.exp (-(t - ∑ i, y i)))) y := by
    intro y
    by_cases hy : ps y ∈ S
    · rw [Set.indicator_of_mem (show y ∈ ps ⁻¹' S from hy)]
      have : (fun x => (x, y)) ⁻¹' Z = Set.Ioi (t - ∑ i, y i) := by
        ext x
        simp only [Z, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioi]
        constructor
        · rintro ⟨_, h⟩; linarith
        · intro h; exact ⟨hy, by linarith⟩
      rw [this, expMeasure_Ioi (by linarith [sum_le_of_ps_mem ht y hy.2])]
    · rw [Set.indicator_of_notMem (show y ∉ ps ⁻¹' S from hy)]
      have : (fun x => (x, y)) ⁻¹' Z = ∅ := by
        ext x
        simp only [Z, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩; exact hy h
      rw [this, measure_empty]
  simp_rw [hslice]
  have hpS : MeasurableSet (ps ⁻¹' S) := measurable_ps k hS
  rw [lintegral_indicator hpS, pi_exp_eq,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (f := fun x : Fin k → ℝ => ∏ i, ENNReal.ofReal (ed (x i)))
      (g := fun y : Fin k → ℝ => ENNReal.ofReal (Real.exp (-(t - ∑ i, y i))))
      (Finset.measurable_prod _ (fun i _ =>
        ENNReal.measurable_ofReal.comp (measurable_ed.comp (measurable_pi_apply i))))
      (by fun_prop) hpS]
  rw [setLIntegral_congr_fun hpS (g := fun _ => ENNReal.ofReal (Real.exp (-t)))]
  · rw [setLIntegral_const, (ps_mp k).measure_preimage hS.nullMeasurableSet]
  · intro y hy
    have hpos : ∀ i, 0 < y i := pos_of_ps_mem y hy.2
    simp only [Pi.mul_apply]
    have hprod : ∏ i, ENNReal.ofReal (ed (y i)) = ENNReal.ofReal (Real.exp (-∑ i, y i)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
        simp only [ed, if_pos (hpos i).le]; exact (Real.exp_pos _).le)]
      congr 1
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [ed, (hpos i).le]
    rw [hprod, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring

end OMA.S_mo_479412.P1

namespace OMA.S_mo_479412.P1

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- first `k` arrival times (arrivals `1, ..., k`) -/
def aK (k : ℕ) (x : ℕ → ℝ) : Fin k → ℝ := fun i => arr x (i + 1)

/-- first `k` steps -/
def bK (k : ℕ) (y : ℕ → Bool) : Fin k → Bool := fun i => y i

/-- the gap part of block `(k, b)` -/
def Xs (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (k : ℕ) (b : Fin k → Bool) : Set (ℕ → ℝ) :=
  {x | aK k x ∈ Lset lower upper z b ∩ orderedArrivals k t ∧ t < arr x (k + 1)}

/-- the step part of block `(k, b)` -/
def Ys (k : ℕ) (b : Fin k → Bool) : Set (ℕ → Bool) := {y | bK k y = b}

/-- block `k`: exactly `k` arrivals up to time `t`, and the walk is legal -/
def Bk (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (k : ℕ) : Set Trajectory :=
  ⋃ b : Fin k → Bool, Xs lower upper z t k b ×ˢ Ys k b

/-- the finite-dimensional set of `keyK` -/
def KS (k : ℕ) (t : ℝ) (A : Set (Fin k → ℝ)) : Set (Fin (k + 1) → ℝ) :=
  {g | ps (fun i : Fin k => g (Fin.castSucc i)) ∈ A ∩ orderedArrivals k t ∧
        t < ∑ i : Fin k, g (Fin.castSucc i) + g (Fin.last k)}

lemma measurableSet_KS (k : ℕ) (t : ℝ) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet (KS k t A) := by
  refine ((measurable_ps k).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (hA.inter (measurableSet_OA k t))).inter ?_
  exact measurableSet_lt (f := fun _ => t)
    (g := fun g : Fin (k + 1) → ℝ => ∑ i : Fin k, g (Fin.castSucc i) + g (Fin.last k))
    measurable_const (by fun_prop)

lemma aK_eq_ps (k : ℕ) (x : ℕ → ℝ) : aK k x = ps (fun i : Fin k => x i) := by
  funext i
  rw [ps_eq_arr]
  rfl

lemma arr_succ_eq (k : ℕ) (x : ℕ → ℝ) : arr x (k + 1) = ∑ i : Fin k, x i + x k := by
  rw [arr, Finset.sum_range_succ, Fin.sum_univ_eq_sum_range]

lemma Xs_eq_preimage (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (k : ℕ) (b : Fin k → Bool) :
    Xs lower upper z t k b =
      (fun (x : ℕ → ℝ) (i : Fin (k + 1)) => x i) ⁻¹' KS k t (Lset lower upper z b) := by
  ext x
  simp only [Xs, KS, Set.mem_preimage, Set.mem_setOf_eq, Fin.coe_castSucc, Fin.val_last,
    aK_eq_ps, arr_succ_eq]

lemma measure_Xs (lower upper : ℝ → ℝ) (z : ℤ) {t : ℝ} (ht : 0 ≤ t) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) (b : Fin k → Bool) :
    Measure.infinitePi (fun _ : ℕ => expMeasure 1) (Xs lower upper z t k b) =
      ENNReal.ofReal (Real.exp (-t)) *
        volume (Lset lower upper z b ∩ orderedArrivals k t) := by
  have := probExp
  have hL := measurableSet_Lset lower upper z hl hu b
  rw [Xs_eq_preimage, ← Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (measurableSet_KS k t _ hL), map_fin, KS, keyK k ht _ hL]

lemma measure_Ys (k : ℕ) (b : Fin k → Bool) :
    Measure.infinitePi (fun _ : ℕ => stepLaw) (Ys k b) = (2⁻¹ : ℝ≥0∞) ^ k := by
  have := probStep
  have hYs : Ys k b = (fun (y : ℕ → Bool) (i : Fin k) => y i) ⁻¹' {b} := by
    ext y
    exact Iff.rfl
  rw [hYs, ← Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (measurableSet_singleton b), map_fin, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [stepLaw_singleton]

lemma measurableSet_Xs (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) (b : Fin k → Bool) :
    MeasurableSet (Xs lower upper z t k b) := by
  rw [Xs_eq_preimage]
  exact (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (measurableSet_KS k t _ (measurableSet_Lset lower upper z hl hu b))

lemma measurableSet_Ys (k : ℕ) (b : Fin k → Bool) : MeasurableSet (Ys k b) := by
  have hYs : Ys k b = (fun (y : ℕ → Bool) (i : Fin k) => y i) ⁻¹' {b} := by
    ext y
    exact Iff.rfl
  rw [hYs]
  exact (measurable_pi_lambda _ (fun i => measurable_pi_apply _)) (measurableSet_singleton b)

lemma measurableSet_Bk (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) : MeasurableSet (Bk lower upper z t k) :=
  MeasurableSet.iUnion (fun b => (measurableSet_Xs lower upper z t hl hu k b).prod
    (measurableSet_Ys k b))

lemma lintegral_legalCount (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) :
    ∫⁻ a in orderedArrivals k t, (legalCount lower upper z a : ℝ≥0∞) =
      ∑ b : Fin k → Bool, volume (Lset lower upper z b ∩ orderedArrivals k t) := by
  simp_rw [legalCount_cast]
  rw [lintegral_finset_sum _ (fun b _ =>
    measurable_one.indicator (measurableSet_Lset lower upper z hl hu b))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [lintegral_indicator_one (measurableSet_Lset lower upper z hl hu b),
    Measure.restrict_apply (measurableSet_Lset lower upper z hl hu b)]

theorem measure_Bk (lower upper : ℝ → ℝ) (z : ℤ) {t : ℝ} (ht : 0 ≤ t) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) :
    walkLaw (Bk lower upper z t k) =
      ENNReal.ofReal (Real.exp (-t)) * (2⁻¹ : ℝ≥0∞) ^ k *
        ∫⁻ a in orderedArrivals k t, (legalCount lower upper z a : ℝ≥0∞) := by
  have := probExp
  have := probStep
  have hdisj : Pairwise (Function.onFun Disjoint fun b : Fin k → Bool =>
      Xs lower upper z t k b ×ˢ Ys k b) := by
    intro b b' hbb'
    refine Set.disjoint_prod.mpr (Or.inr ?_)
    exact Set.disjoint_left.mpr (fun y h1 h2 => hbb' (h1.symm.trans h2))
  rw [Bk, walkLaw, measure_iUnion hdisj (fun b => (measurableSet_Xs lower upper z t hl hu k b).prod
    (measurableSet_Ys k b)), tsum_fintype, lintegral_legalCount lower upper z t hl hu k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Measure.prod_prod, measure_Xs lower upper z ht hl hu, measure_Ys]
  ring

end OMA.S_mo_479412.P1

namespace OMA.S_mo_479412.P1

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

lemma arr_zero (x : ℕ → ℝ) : arr x 0 = 0 := by simp [arr]

lemma arr_strictMono {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) : StrictMono (arr x) :=
  strictMono_nat_of_lt_succ (fun n => by rw [arr, arr, Finset.sum_range_succ]; linarith [hx n])

lemma le_arr_succ {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (i : ℕ) : x i ≤ arr x (i + 1) :=
  Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_range.mpr (Nat.lt_succ_self i))

lemma site_succ_eq_wordSite (z : ℤ) (ω : Trajectory) (k : ℕ) (i : Fin k) :
    site z ω (i + 1) = wordSite z (bK k ω.2) i := by
  rw [site, wordSite]
  congr 1
  exact (sum_filter_le_eq_range (fun m => if ω.2 m then (1 : ℤ) else -1) i).symm

/-- the almost sure set: all gaps positive and some gap exceeds `t` -/
def Good (t : ℝ) : Set Trajectory := {ω | (∀ i, 0 < ω.1 i) ∧ ∃ i, t < ω.1 i}

lemma mem_Bk_iff (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (k : ℕ) (ω : Trajectory) :
    ω ∈ Bk lower upper z t k ↔
      aK k ω.1 ∈ Lset lower upper z (bK k ω.2) ∩ orderedArrivals k t ∧
        t < arr ω.1 (k + 1) := by
  simp only [Bk, Set.mem_iUnion, Set.mem_prod, Xs, Ys, Set.mem_setOf_eq]
  constructor
  · rintro ⟨b, h1, h2⟩
    subst h2
    exact h1
  · intro h
    exact ⟨bK k ω.2, h, rfl⟩

lemma arr_le_of_OA {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : ℕ → ℝ)
    (h : aK k x ∈ orderedArrivals k t) : arr x k ≤ t := by
  cases k with
  | zero => simpa [arr] using ht
  | succ k => exact (h.2 (Fin.last k)).2

lemma surv_iff (lower upper : ℝ → ℝ) (z : ℤ) {t : ℝ} (ht : 0 ≤ t) (ω : Trajectory)
    (hω : ω ∈ Good t) :
    Survives lower upper z t ω ↔ ∃ k, ω ∈ Bk lower upper z t k := by
  obtain ⟨hpos, hbig⟩ := hω
  have hmono := arr_strictMono hpos
  simp_rw [mem_Bk_iff]
  constructor
  · intro hS
    have hex : ∃ k, t < arr ω.1 (k + 1) := by
      obtain ⟨i, hi⟩ := hbig
      exact ⟨i, lt_of_lt_of_le hi (le_arr_succ hpos i)⟩
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    have hle : ∀ m < Nat.find hex, arr ω.1 (m + 1) ≤ t :=
      fun m hm => not_lt.mp (Nat.find_min hex hm)
    have hOA : aK (Nat.find hex) ω.1 ∈ orderedArrivals (Nat.find hex) t := by
      refine ⟨fun i j hij => hmono (by have := Fin.lt_def.mp hij; omega),
        fun i => ⟨?_, hle i i.isLt⟩⟩
      have := hmono (show 0 < (i : ℕ) + 1 by omega)
      rw [arr_zero] at this
      exact this
    have h0 := hS 0 (by simpa [arrival] using ht)
    simp only [arrival, site, Finset.range_zero, Finset.sum_empty, add_zero] at h0
    refine ⟨⟨h0.1, h0.2, fun i => ?_⟩, hOA⟩
    have := hS (i + 1) (hle i i.isLt)
    rw [site_succ_eq_wordSite z ω (Nat.find hex) i] at this
    exact this
  · rintro ⟨k, ⟨⟨hL1, hL2, hL3⟩, hOA⟩, hk⟩
    intro m hm
    cases m with
    | zero =>
      simp only [arrival, site, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨hL1, hL2⟩
    | succ n =>
      have hn : n < k := by
        by_contra hcon
        have h2 : arr ω.1 (k + 1) ≤ arr ω.1 (n + 1) := hmono.monotone (by omega)
        have h3 : arr ω.1 (n + 1) ≤ t := hm
        linarith
      have := hL3 ⟨n, hn⟩
      rw [← site_succ_eq_wordSite z ω k ⟨n, hn⟩] at this
      exact this

lemma Bk_disjoint (lower upper : ℝ → ℝ) (z : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Pairwise (Function.onFun Disjoint fun k => Bk lower upper z t k ∩ Good t) := by
  intro k k' hkk'
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨h1, hG⟩ ⟨h2, -⟩
  rw [mem_Bk_iff] at h1 h2
  have hmono := arr_strictMono hG.1
  rcases Nat.lt_or_gt_of_ne hkk' with h | h
  · have h3 := arr_le_of_OA ht ω.1 h2.1.2
    have h4 := hmono.monotone (show k + 1 ≤ k' by omega)
    linarith [h1.2]
  · have h3 := arr_le_of_OA ht ω.1 h1.1.2
    have h4 := hmono.monotone (show k' + 1 ≤ k by omega)
    linarith [h2.2]

lemma measurableSet_Good (t : ℝ) : MeasurableSet (Good t) := by
  have : Good t = (⋂ i, {ω : Trajectory | 0 < ω.1 i}) ∩ ⋃ i, {ω : Trajectory | t < ω.1 i} := by
    ext ω
    simp [Good]
  have hm : ∀ i, Measurable (fun ω : Trajectory => ω.1 i) :=
    fun i => (measurable_pi_apply i).comp measurable_fst
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)).inter
    (MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hm i))

lemma expMeasure_Iic_zero : expMeasure 1 (Set.Iic 0) = 0 := by
  have := probExp
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_Ioi le_rfl]
  simp

lemma expMeasure_Iic_lt_one {t : ℝ} (ht : 0 ≤ t) : expMeasure 1 (Set.Iic t) < 1 := by
  have := probExp
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_Ioi ht]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

lemma gaps_coord (i : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    Measure.infinitePi (fun _ : ℕ => expMeasure 1) {x | x i ∈ E} = expMeasure 1 E := by
  have := probExp
  have h : {x : ℕ → ℝ | x i ∈ E} = Set.pi (↑({i} : Finset ℕ)) (fun _ => E) := by
    ext x
    simp
  rw [h, Measure.infinitePi_pi _ (fun _ _ => hE), Finset.prod_singleton]

lemma gaps_bounded_null {t : ℝ} (ht : 0 ≤ t) :
    Measure.infinitePi (fun _ : ℕ => expMeasure 1) {x | ∀ i, x i ≤ t} = 0 := by
  have := probExp
  have hp : expMeasure 1 (Set.Iic t) < 1 := expMeasure_Iic_lt_one ht
  have hb : ∀ n, Measure.infinitePi (fun _ : ℕ => expMeasure 1) {x | ∀ i, x i ≤ t} ≤
      (expMeasure 1 (Set.Iic t)) ^ n := by
    intro n
    calc _ ≤ Measure.infinitePi (fun _ : ℕ => expMeasure 1)
          (Set.pi (↑(Finset.range n)) (fun _ => Set.Iic t)) := by
          refine measure_mono (fun x hx => ?_)
          simp only [Set.mem_pi, Finset.mem_coe, Set.mem_Iic]
          exact fun i _ => hx i
      _ = (expMeasure 1 (Set.Iic t)) ^ n := by
          rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic), Finset.prod_const,
            Finset.card_range]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) hb)
    zero_le

lemma walkLaw_fst (E : Set (ℕ → ℝ)) :
    walkLaw (Prod.fst ⁻¹' E) = Measure.infinitePi (fun _ : ℕ => expMeasure 1) E := by
  have := probStep
  rw [walkLaw, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

lemma walkLaw_Good_compl {t : ℝ} (ht : 0 ≤ t) : walkLaw (Good t)ᶜ = 0 := by
  have hsub : (Good t)ᶜ ⊆
      Prod.fst ⁻¹' ((⋃ i, {x : ℕ → ℝ | x i ∈ Set.Iic 0}) ∪ {x | ∀ i, x i ≤ t}) := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_forall, not_exists,
      not_lt] at hω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Iic]
    exact hω
  refine measure_mono_null hsub ?_
  rw [walkLaw_fst]
  refine measure_union_null (measure_iUnion_null (fun i => ?_)) (gaps_bounded_null ht)
  rw [gaps_coord i _ measurableSet_Iic, expMeasure_Iic_zero]

theorem part1_aux (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ)
    (hl : Antitone lower) (hu : Monotone upper) (ht : 0 ≤ t) :
    walkLaw {ω | Survives lower upper z t ω} = ∑' k, walkLaw (Bk lower upper z t k) := by
  have hG := walkLaw_Good_compl (t := t) ht
  have hset : {ω | Survives lower upper z t ω} ∩ Good t =
      ⋃ k, (Bk lower upper z t k ∩ Good t) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hS, hω⟩
      obtain ⟨k, hk⟩ := (surv_iff lower upper z ht ω hω).mp hS
      exact ⟨k, hk, hω⟩
    · rintro ⟨k, hk, hω⟩
      exact ⟨(surv_iff lower upper z ht ω hω).mpr ⟨k, hk⟩, hω⟩
  rw [← measure_inter_conull hG, hset, measure_iUnion (Bk_disjoint lower upper z ht)
    (fun k => (measurableSet_Bk lower upper z t hl hu k).inter (measurableSet_Good t))]
  congr 1
  funext k
  exact measure_inter_conull hG

lemma measurable_legalCount (lower upper : ℝ → ℝ) (z : ℤ) (hl : Antitone lower)
    (hu : Monotone upper) (k : ℕ) :
    Measurable (fun a : Fin k → ℝ => (legalCount lower upper z a : ℝ)) := by
  have h1 : Measurable (fun a : Fin k → ℝ => (legalCount lower upper z a : ℝ≥0∞)) := by
    simp_rw [legalCount_cast]
    exact Finset.measurable_sum _
      (fun b _ => measurable_one.indicator (measurableSet_Lset lower upper z hl hu b))
  have h2 : (fun a : Fin k → ℝ => (legalCount lower upper z a : ℝ)) =
      fun a => ((legalCount lower upper z a : ℝ≥0∞)).toReal := by
    funext a
    simp
  rw [h2]
  exact ENNReal.measurable_toReal.comp h1

end OMA.S_mo_479412.P1

namespace OMA.S_mo_479412

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem part1 (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ)
    (hl : Antitone lower) (hu : Monotone upper) (ht : 0 ≤ t) :
    (walkLaw {ω | Survives lower upper z t ω}).toReal =
      Real.exp (-t) * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k *
        ∫ a in orderedArrivals k t, (legalCount lower upper z a : ℝ) := by
  have := P1.probExp
  have := P1.probStep
  have hw : IsProbabilityMeasure walkLaw := by
    unfold walkLaw
    infer_instance
  rw [P1.part1_aux lower upper z t hl hu ht, ENNReal.tsum_toReal_eq (fun k => measure_ne_top _ _),
    ← tsum_mul_left]
  congr 1
  funext k
  rw [P1.measure_Bk lower upper z ht hl hu k, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun a => (legalCount lower upper z a : ℝ))
    (μ := volume.restrict (orderedArrivals k t))]
  · simp_rw [ENNReal.ofReal_natCast]
    ring
  · exact Filter.Eventually.of_forall (fun a => by simp)
  · exact (P1.measurable_legalCount lower upper z hl hu k).aestronglyMeasurable

end OMA.S_mo_479412



namespace OMA.S_mo_479412

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Zero

open MeasureTheory ProbabilityTheory Filter Topology

instance isProb_stepLaw : IsProbabilityMeasure stepLaw :=
  ⟨by simp [stepLaw, ENNReal.inv_two_add_inv_two]⟩

instance isProb_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

def g (b : Bool) : ℝ := if b then 1 else -1

lemma measurable_g : Measurable g := measurable_of_countable g

noncomputable abbrev Pst : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => stepLaw

noncomputable abbrev Qgp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure 1

def Xs (i : ℕ) (x : ℕ → Bool) : ℝ := g (x i)

def S (x : ℕ → Bool) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, g (x i)

def D (x : ℕ → Bool) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, g (x (n + i))

lemma measurable_Xs (i : ℕ) : Measurable (Xs i) := measurable_g.comp (measurable_pi_apply i)

lemma measurable_S (k : ℕ) : Measurable fun x : ℕ → Bool => S x k :=
  Finset.measurable_fun_sum _ fun i _ => measurable_g.comp (measurable_pi_apply i)

lemma measurable_D (n : ℕ) : Measurable fun x : ℕ → Bool => D x n :=
  Finset.measurable_fun_sum _ fun i _ => measurable_g.comp (measurable_pi_apply (n + i))

lemma site_eq (ω : Trajectory) (k : ℕ) : ((site 0 ω k : ℤ) : ℝ) = S ω.2 k := by
  simp [site, S, g]

lemma S_add (x : ℕ → Bool) (n : ℕ) : S x (n + n) = S x n + D x n := by
  unfold S D
  rw [Finset.sum_range_add]

lemma stepLaw_apply (b : Bool) : stepLaw {b} = 2⁻¹ := by
  cases b <;> simp [stepLaw]

lemma integral_g : ∫ b, g b ∂stepLaw = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, stepLaw_apply, g]

lemma integrable_exp : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  unfold expMeasure gammaMeasure
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [integrable_withDensity_iff hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 2) two_pos
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    norm_num
  rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Ioi 0)]
  · refine hconv.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0 : ℝ) < x := hx
    simp [gammaPDF, gammaPDFReal, hx'.le]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring
  · intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    simp only [Set.mem_Ioi, not_lt] at h
    rcases h.lt_or_eq with h | h
    · exact hx (by simp [gammaPDF, gammaPDFReal, not_le.mpr h])
    · exact hx (by simp [h])

def Xg (i : ℕ) (x : ℕ → ℝ) : ℝ := x i

lemma arrival_linear : ∃ L : ℝ, 0 < L ∧
    ∀ᵐ x ∂Qgp, ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, x i) < L * n := by
  have hind : iIndepFun Xg Qgp :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ (r : ℝ) => r)
      (fun _ => measurable_id)
  have hmap : ∀ i, Qgp.map (Xg i) = expMeasure 1 := fun i => Measure.infinitePi_map_eval _ i
  have hint : Integrable (Xg 0) Qgp := by
    have h := integrable_exp
    rw [← hmap 0] at h
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp h
  have hident : ∀ i, IdentDistrib (Xg i) (Xg 0) Qgp Qgp := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap, hmap]⟩
  have hsl := strong_law_ae_real Xg hint (fun i j hij => hind.indepFun hij) hident
  refine ⟨|∫ x, Xg 0 x ∂Qgp| + 1, by positivity, ?_⟩
  filter_upwards [hsl] with x hx
  have h1 := hx.eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hnpos] at hn
  exact hn

lemma radius_le {c α L t : ℝ} {k : ℕ} (hc : 0 < c) (hα : α ≤ 1 / 2) (hL : 0 < L)
    (hk : 1 ≤ k) (ht : t < L * k) :
    radius c α t ≤ c * √(1 + L) * √(k : ℝ) := by
  unfold radius
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : max t 0 ≤ L * k := max_le ht.le (by positivity)
  have h1 : (1 + max t 0) ^ α ≤ (1 + max t 0) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right t 0]) hα
  have h2 : (1 + max t 0) ^ (1 / 2 : ℝ) ≤ √(1 + L) * √(k : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    nlinarith
  calc c * (1 + max t 0) ^ α ≤ c * (√(1 + L) * √(k : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
    _ = c * √(1 + L) * √(k : ℝ) := by ring

lemma clt_lower (C : ℝ) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ m0 : ℕ, ∀ m ≥ m0,
    δ ≤ Pst {x | C * √(m : ℝ) < S x m} := by
  have hind : iIndepFun Xs Pst :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stepLaw) (X := fun _ => g) (fun _ => measurable_g)
  have hmap : ∀ i, Pst.map (Xs i) = stepLaw.map g := by
    intro i
    have : Xs i = g ∘ (fun x : ℕ → Bool => x i) := rfl
    rw [this, ← Measure.map_map measurable_g (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hident : ∀ i, IdentDistrib (Xs i) (Xs 0) Pst Pst := fun i =>
    ⟨(measurable_Xs i).aemeasurable, (measurable_Xs 0).aemeasurable, by rw [hmap, hmap]⟩
  have h0 : ∫ x, Xs 0 x ∂Pst = 0 := by
    have h := integral_map (μ := Pst) (measurable_pi_apply 0).aemeasurable
      (measurable_g.aestronglyMeasurable (μ := Pst.map (fun x : ℕ → Bool => x 0)))
    rw [Measure.infinitePi_map_eval] at h
    rw [← integral_g, h]
    rfl
  have h1 : ∫ x, (Xs 0 ^ 2) x ∂Pst = 1 := by
    have : (Xs 0 ^ 2) = fun _ => (1 : ℝ) := by
      funext x
      simp only [Pi.pow_apply, Xs, g]
      split_ifs <;> norm_num
    rw [this]
    simp
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hind hident
  have hlim : (gaussianReal 0 1).map id (Set.Ioi C) ≤ liminf (fun n : ℕ =>
      (Pst.map (fun x => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Xs k x)) (Set.Ioi C)) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto isOpen_Ioi
  rw [Measure.map_id] at hlim
  have hpos : 0 < gaussianReal 0 1 (Set.Ioi C) := by
    rw [pos_iff_ne_zero]
    intro h
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  refine ⟨gaussianReal 0 1 (Set.Ioi C) / 2, ENNReal.half_pos hpos.ne', ?_⟩
  have hev := Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (ENNReal.half_lt_self hpos.ne' (measure_ne_top _ _)) hlim)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨m0, fun m hm => ?_⟩
  obtain ⟨hlt, hm1⟩ := hm0 m hm
  have hmeas : Measurable fun x : ℕ → Bool => (√(m : ℝ))⁻¹ * ∑ k ∈ Finset.range m, Xs k x :=
    (Finset.measurable_fun_sum _ fun k _ => measurable_Xs k).const_mul _
  rw [Measure.map_apply hmeas measurableSet_Ioi] at hlt
  refine hlt.le.trans (le_of_eq (congrArg Pst ?_))
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
  rw [lt_inv_mul_iff₀ hsq, mul_comm]
  rfl

lemma shift_eq (n : ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    Pst ((fun x i => x (n + i)) ⁻¹' A) = Pst A := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw)
    (f := fun i => n + i) (add_right_injective n)
  rw [← Measure.map_apply (measurable_pi_lambda _ fun i => measurable_pi_apply (n + i)) hA, h]

lemma indep_dep (Sf T : Finset ℕ) (hST : Disjoint Sf T) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAd : ∀ x y : ℕ → Bool, (∀ i ∈ Sf, x i = y i) → x ∈ A → y ∈ A)
    (hBd : ∀ x y : ℕ → Bool, (∀ i ∈ T, x i = y i) → x ∈ B → y ∈ B) :
    Pst (A ∩ B) = Pst A * Pst B := by
  have hind : iIndepFun (fun i (x : ℕ → Bool) => x i) Pst :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stepLaw) (X := fun _ (b : Bool) => b)
      (fun _ => measurable_id)
  have h2 : IndepFun (fun a (i : Sf) => a i) (fun a (i : T) => a i) Pst :=
    hind.indepFun_finset Sf T hST (fun i => measurable_pi_apply i)
  let ext : (R : Finset ℕ) → (R → Bool) → (ℕ → Bool) :=
    fun R y i => if h : i ∈ R then y ⟨i, h⟩ else false
  have hext : ∀ R : Finset ℕ, Measurable (ext R) := by
    intro R
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ R
    · simp only [ext, dif_pos h]
      exact measurable_pi_apply _
    · simp only [ext, dif_neg h]
      exact measurable_const
  have h3 := h2.comp (hext Sf) (hext T)
  have hagree : ∀ (R : Finset ℕ) (x : ℕ → Bool), ∀ i ∈ R,
      (ext R ∘ fun a (j : R) => a j) x i = x i := by
    intro R x i hi
    simp [ext, hi]
  have hA' : (ext Sf ∘ fun a (j : Sf) => a j) ⁻¹' A = A := by
    ext x
    constructor
    · intro hx
      exact hAd _ x (fun i hi => hagree Sf x i hi) hx
    · intro hx
      exact hAd x _ (fun i hi => (hagree Sf x i hi).symm) hx
  have hB' : (ext T ∘ fun a (j : T) => a j) ⁻¹' B = B := by
    ext x
    constructor
    · intro hx
      exact hBd _ x (fun i hi => hagree T x i hi) hx
    · intro hx
      exact hBd x _ (fun i hi => (hagree T x i hi).symm) hx
  have := h3.measure_inter_preimage_eq_mul A B hA hB
  rwa [hA', hB'] at this

def Bk (a : ℕ → ℝ) (n : ℕ → ℕ) (j : ℕ) : Set (ℕ → Bool) := {x | |D x (n j)| ≤ a j}

def G (a : ℕ → ℝ) (n : ℕ → ℕ) : ℕ → Set (ℕ → Bool)
  | 0 => Set.univ
  | J + 1 => G a n J ∩ Bk a n J

lemma measurableSet_Bk (a : ℕ → ℝ) (n : ℕ → ℕ) (j : ℕ) : MeasurableSet (Bk a n j) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_D (n j))) measurable_const

lemma measurableSet_G (a : ℕ → ℝ) (n : ℕ → ℕ) : ∀ J, MeasurableSet (G a n J)
  | 0 => MeasurableSet.univ
  | J + 1 => (measurableSet_G a n J).inter (measurableSet_Bk a n J)

lemma D_congr {x y : ℕ → Bool} {m : ℕ} (h : ∀ i, m ≤ i → i < m + m → x i = y i) :
    D x m = D y m := by
  unfold D
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h (m + i) (by omega) (by omega)]

lemma G_dep (a : ℕ → ℝ) (n : ℕ → ℕ) (hn : ∀ j, n (j + 1) = n j + n j) :
    ∀ J, ∀ x y : ℕ → Bool, (∀ i < n J, x i = y i) → x ∈ G a n J → y ∈ G a n J
  | 0 => fun _ _ _ _ => trivial
  | J + 1 => by
    intro x y hxy hx
    simp only [G, Set.mem_inter_iff] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨G_dep a n hn J x y (fun i hi => hxy i (by rw [hn]; omega)) hx1, ?_⟩
    simp only [Bk, Set.mem_ofPred_eq] at hx2 ⊢
    rwa [← D_congr (m := n J) (fun i _ h2 => hxy i (by rw [hn]; omega))]

lemma G_bound (a : ℕ → ℝ) (n : ℕ → ℕ) (hn : ∀ j, n (j + 1) = n j + n j) (δ : ℝ≥0∞)
    (hδ : ∀ j, δ ≤ Pst (Bk a n j)ᶜ) : ∀ J, Pst (G a n J) ≤ (1 - δ) ^ J
  | 0 => by simp [G]
  | J + 1 => by
    have hBk : Pst (Bk a n J) ≤ 1 - δ := by
      have h := prob_compl_eq_one_sub (μ := Pst) (measurableSet_Bk a n J).compl
      rw [compl_compl] at h
      rw [h]
      exact tsub_le_tsub_left (hδ J) 1
    simp only [G]
    rw [indep_dep (Finset.range (n J)) (Finset.Ico (n J) (n J + n J)) ?_ (measurableSet_G a n J)
      (measurableSet_Bk a n J) ?_ ?_, pow_succ]
    · exact mul_le_mul' (G_bound a n hn δ hδ J) hBk
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    · intro x y hxy hx
      exact G_dep a n hn J x y (fun i hi => hxy i (Finset.mem_range.mpr hi)) hx
    · intro x y hxy hx
      simp only [Bk, Set.mem_ofPred_eq] at hx ⊢
      rwa [← D_congr (m := n J) (fun i h1 h2 => hxy i (Finset.mem_Ico.mpr ⟨h1, h2⟩))]

lemma sqrt_add_self_le (t : ℝ) (ht : 0 ≤ t) : √(t + t) ≤ 2 * √t := by
  calc √(t + t) ≤ √((2 * √t) * (2 * √t)) := by
        apply Real.sqrt_le_sqrt
        have := Real.mul_self_sqrt ht
        nlinarith
    _ = 2 * √t := Real.sqrt_mul_self (by positivity)

lemma F_null (C : ℝ) (hC : 0 ≤ C) (K : ℕ) :
    Pst {x | ∀ k ≥ K, |S x k| ≤ C * √(k : ℝ)} = 0 := by
  obtain ⟨δ, hδ, m0, hm0⟩ := clt_lower (3 * C)
  set N0 := max (max K 1) m0 with hN0
  set n : ℕ → ℕ := fun j => N0 * 2 ^ j with hn_def
  have hn : ∀ j, n (j + 1) = n j + n j := fun j => by
    show N0 * 2 ^ (j + 1) = N0 * 2 ^ j + N0 * 2 ^ j
    ring
  have hnge : ∀ j, N0 ≤ n j := fun j => Nat.le_mul_of_pos_right N0 (by positivity)
  set a : ℕ → ℝ := fun j => C * √((n j : ℝ) + n j) + C * √(n j : ℝ) with ha_def
  have ha : ∀ j, a j ≤ 3 * C * √(n j : ℝ) := by
    intro j
    have := sqrt_add_self_le (n j : ℝ) (Nat.cast_nonneg _)
    simp only [ha_def]
    nlinarith
  have hδj : ∀ j, δ ≤ Pst (Bk a n j)ᶜ := by
    intro j
    have hmeas : MeasurableSet {y : ℕ → Bool | 3 * C * √(n j : ℝ) < S y (n j)} :=
      measurableSet_lt measurable_const (measurable_S _)
    refine (hm0 (n j) (le_trans (le_max_right _ _) (hnge j))).trans ?_
    rw [← shift_eq (n j) hmeas]
    apply measure_mono
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
    simp only [Bk, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hD : S (fun i => x (n j + i)) (n j) = D x (n j) := rfl
    rw [hD] at hx
    exact lt_of_le_of_lt (ha j) (lt_of_lt_of_le hx (le_abs_self _))
  have hsub : ∀ J, {x | ∀ k ≥ K, |S x k| ≤ C * √(k : ℝ)} ⊆ G a n J := by
    intro J
    induction J with
    | zero => exact Set.subset_univ _
    | succ J ih =>
      intro x hx
      simp only [G, Set.mem_inter_iff]
      refine ⟨ih hx, ?_⟩
      simp only [Bk, Set.mem_ofPred_eq]
      have hK : K ≤ n J := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hnge J)
      have h1 := hx (n J + n J) (by omega)
      have h2 := hx (n J) hK
      have hS := S_add x (n J)
      have hD : D x (n J) = S x (n J + n J) - S x (n J) := by linarith
      rw [hD]
      push_cast at h1
      simp only [ha_def]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbound := G_bound a n hn δ hδj
  have hlt : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    fun J => (measure_mono (hsub J)).trans (hbound J)) zero_le

end Zero

theorem part2_zero (c α : ℝ) (hc : 0 < c) (hα0 : 0 < α) (hα : α ≤ (1 / 2 : ℝ)) :
    walkLaw {ω | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} = 0 := by
  obtain ⟨L, hL, hae⟩ := Zero.arrival_linear
  set C := c * √(1 + L) with hCdef
  have hC : 0 ≤ C := by positivity
  set N1 : Set (ℕ → ℝ) := {x | ¬ ∀ᶠ n : ℕ in Filter.atTop, (∑ i ∈ Finset.range n, x i) < L * n}
    with hN1def
  have hN1 : (Measure.infinitePi fun _ : ℕ => expMeasure 1) N1 = 0 := ae_iff.mp hae
  set F : Set (ℕ → Bool) := ⋃ K : ℕ, {x | ∀ k ≥ K, |Zero.S x k| ≤ C * √(k : ℝ)} with hFdef
  have hF : (Measure.infinitePi fun _ : ℕ => stepLaw) F = 0 :=
    measure_iUnion_null fun K => Zero.F_null C hC K
  have hsub : {ω : Trajectory | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} ⊆
      (N1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ F) := by
    intro ω hω
    by_cases h1 : ω.1 ∈ N1
    · left
      exact ⟨h1, trivial⟩
    · right
      refine ⟨trivial, ?_⟩
      simp only [hN1def, Set.mem_ofPred_eq, not_not] at h1
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h1
      refine Set.mem_iUnion.mpr ⟨max K 1, fun k hk => ?_⟩
      have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
      have hkK : K ≤ k := le_trans (le_max_left _ _) hk
      have h2 := hω k
      rw [Zero.site_eq] at h2
      have h3 : arrival ω k < L * k := hK k hkK
      exact h2.le.trans (Zero.radius_le hc hα hL hk1 h3)
  apply measure_mono_null hsub
  apply measure_union_null
  · rw [walkLaw, Measure.prod_prod, hN1, zero_mul]
  · rw [walkLaw, Measure.prod_prod, hF, mul_zero]

end OMA.S_mo_479412


namespace OMA.S_mo_479412

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

instance instProbStepLaw : IsProbabilityMeasure stepLaw := by
  refine ⟨?_⟩
  simp only [stepLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.inv_two_add_inv_two]

instance instProbExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

namespace Pos

/-- Gap product measure. -/
noncomputable abbrev μg : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure 1
/-- Step product measure. -/
noncomputable abbrev μs : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => stepLaw

/-- The ±1 step sequence. -/
def Xstep (b : ℕ → Bool) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, if b i then (1:ℝ) else -1

/-- Deterministic threshold radius argument: r 0 = 0, r k = M + (k-1)/8 for k≥1. -/
noncomputable def rthr (M : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else M + (k - 1 : ℝ) / 8

/-- Gap good event. -/
def Ggap (M : ℝ) : Set (ℕ → ℝ) :=
  {g | M ≤ g 0 ∧ ∀ j : ℕ, (j : ℝ) / 8 ≤ ∑ i ∈ Finset.range j, g (i + 1)}

/-- Step good event: the walk stays below the deterministic radius θ k = c(1+r k)^α. -/
def Gstep (c α M : ℝ) : Set (ℕ → Bool) :=
  {b | ∀ k : ℕ, |Xstep b k| < c * (1 + rthr M k) ^ α}

/-- Site (ℤ) cast to ℝ equals the ±1 running sum `Xstep`. -/
theorem site_cast (b : ℕ → Bool) (g : ℕ → ℝ) (k : ℕ) :
    ((site 0 (g, b) k : ℤ) : ℝ) = Xstep b k := by
  simp only [site, Xstep, Int.cast_add, Int.cast_zero, zero_add]
  push_cast
  rfl

/-- On `Ggap M` the arrival after `k` jumps dominates the deterministic threshold `rthr M k`. -/
theorem rthr_le_arrival {M : ℝ} {g : ℕ → ℝ} (hg : g ∈ Ggap M) (k : ℕ) :
    rthr M k ≤ ∑ i ∈ Finset.range k, g i := by
  obtain ⟨h0, hj⟩ := hg
  cases k with
  | zero => simp [rthr]
  | succ n =>
      have hre : ∑ i ∈ Finset.range (n + 1), g i
          = (∑ i ∈ Finset.range n, g (i + 1)) + g 0 := Finset.sum_range_succ' g n
      have hcast : ((n : ℝ) : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      simp only [rthr, Nat.succ_ne_zero, if_false]
      have hb := hj n
      push_cast
      rw [hre]
      push_cast at hb ⊢
      linarith [hb, h0]

/-- L1: the product sub-event sits inside the survival event. -/
theorem prod_subset (c α M : ℝ) (hc : 0 < c) (hα : 0 < α) (hM : 0 ≤ M) :
    (Ggap M) ×ˢ (Gstep c α M) ⊆
      {ω : Trajectory | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} := by
  rintro ⟨g, b⟩ ⟨hg, hb⟩ k
  have hsite : ((site 0 (g, b) k : ℤ) : ℝ) = Xstep b k := site_cast b g k
  have harr : arrival (g, b) k = ∑ i ∈ Finset.range k, g i := rfl
  have hrthr0 : 0 ≤ rthr M k := by
    unfold rthr
    split
    · exact le_refl 0
    · rename_i h
      have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  have hb' : |Xstep b k| < c * (1 + rthr M k) ^ α := hb k
  have hle : rthr M k ≤ ∑ i ∈ Finset.range k, g i := rthr_le_arrival hg k
  have hbasele : (1 : ℝ) + rthr M k ≤ 1 + max (∑ i ∈ Finset.range k, g i) 0 := by
    have := le_max_left (∑ i ∈ Finset.range k, g i) (0:ℝ)
    linarith
  have hbasepos : (0 : ℝ) ≤ 1 + rthr M k := by linarith
  have hrpow : (1 + rthr M k) ^ α ≤ (1 + max (∑ i ∈ Finset.range k, g i) 0) ^ α :=
    Real.rpow_le_rpow hbasepos hbasele hα.le
  have hfin : c * (1 + rthr M k) ^ α ≤ radius c α (arrival (g, b) k) := by
    rw [radius, harr]
    exact mul_le_mul_of_nonneg_left hrpow hc.le
  calc |((site 0 (g, b) k : ℤ) : ℝ)| = |Xstep b k| := by rw [hsite]
    _ < c * (1 + rthr M k) ^ α := hb'
    _ ≤ radius c α (arrival (g, b) k) := hfin

/-- Tail event of the gaps: every sum of the first j gaps is at least j/8. -/
def Gtail : Set (ℕ → ℝ) :=
  {g | ∀ j : ℕ, (j : ℝ) / 8 ≤ ∑ i ∈ Finset.range j, g i}

end Pos

end OMA.S_mo_479412

namespace OMA.S_mo_479412.Pos.Hd

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- the exponential density with rate one -/
noncomputable def ed (x : ℝ) : ℝ := if 0 ≤ x then Real.exp (-x) else 0

lemma expMeasure_one_eq :
    expMeasure 1 = volume.withDensity (fun x => ENNReal.ofReal (ed x)) := by
  have : (gammaPDF 1 1) = fun x => ENNReal.ofReal (ed x) := by
    funext x
    have := exponentialPDF_eq 1 x
    simp only [one_mul] at this
    exact this
  rw [expMeasure, gammaMeasure, this]

lemma expMeasure_Ioi {c : ℝ} (hc : 0 ≤ c) :
    expMeasure 1 (Set.Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [expMeasure_one_eq, withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x => ENNReal.ofReal (Real.exp (-x)))]
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi c)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), integral_exp_neg_Ioi]
  · intro x hx
    simp only [Set.mem_Ioi] at hx
    simp [ed, show (0 : ℝ) ≤ x by linarith]

/-- prepend a head to a sequence -/
def hcons (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | n + 1 => p.2 n

lemma measurable_hcons : Measurable hcons := by
  refine measurable_pi_iff.mpr (fun n => ?_)
  cases n with
  | zero => exact measurable_fst
  | succ m => exact (measurable_pi_apply m).comp measurable_snd

/-- the index set shifted down by one -/
noncomputable def shiftSet (s : Finset ℕ) : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn

lemma mem_shiftSet (s : Finset ℕ) (m : ℕ) : m ∈ shiftSet s ↔ m + 1 ∈ s := by
  simp [shiftSet]

lemma prod_split (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ s, f i = (if 0 ∈ s then f 0 else 1) * ∏ m ∈ shiftSet s, f (m + 1) := by
  classical
  have hmap : s.erase 0 = (shiftSet s).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    cases x with
    | zero => simp
    | succ m => simp [mem_shiftSet]
  have h1 : ∏ m ∈ shiftSet s, f (m + 1) = ∏ x ∈ s.erase 0, f x := by
    rw [hmap, Finset.prod_map]
    rfl
  rw [h1]
  by_cases h0 : 0 ∈ s
  · rw [if_pos h0, Finset.mul_prod_erase s f h0]
  · rw [if_neg h0, one_mul, Finset.erase_eq_of_notMem h0]

lemma hcons_preimage_pi (s : Finset ℕ) (t : ℕ → Set ℝ) :
    hcons ⁻¹' (Set.pi (↑s) t) =
      {x | 0 ∈ s → x ∈ t 0} ×ˢ Set.pi (↑(shiftSet s)) (fun m => t (m + 1)) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_setOf_eq,
    mem_shiftSet]
  constructor
  · intro h
    exact ⟨fun h0 => h 0 h0, fun m hm => h (m + 1) hm⟩
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => exact h0 hi
    | succ m => exact h1 m hi

lemma head_measure (s : Finset ℕ) (t : ℕ → Set ℝ) :
    expMeasure 1 {x | 0 ∈ s → x ∈ t 0} = if 0 ∈ s then expMeasure 1 (t 0) else 1 := by
  by_cases h0 : 0 ∈ s
  · simp [h0]
  · simp [h0]

/-- a head with law `expMeasure 1` and an independent tail with law `μg` glue to law `μg` -/
theorem map_hcons : ((expMeasure 1).prod μg).map hcons = μg := by
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply measurable_hcons (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),
    hcons_preimage_pi, Measure.prod_prod, head_measure,
    Measure.infinitePi_pi _ (fun i _ => ht (i + 1)), prod_split s (fun i => expMeasure 1 (t i))]

lemma hcons_preimage_Ggap (M : ℝ) : hcons ⁻¹' (Ggap M) = Set.Ici M ×ˢ Gtail := by
  ext p
  exact Iff.rfl

end OMA.S_mo_479412.Pos.Hd

namespace OMA.S_mo_479412.Pos

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem head_pos (M : ℝ) : 0 < expMeasure 1 (Set.Ici M) := by
  have hsub : Set.Ioi (max M 0) ⊆ Set.Ici M :=
    fun x hx => le_trans (le_max_left M 0) (le_of_lt hx)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Hd.expMeasure_Ioi (le_max_right M 0)]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem gap_split_le (M : ℝ) : expMeasure 1 (Set.Ici M) * μg Gtail ≤ μg (Ggap M) := by
  calc expMeasure 1 (Set.Ici M) * μg Gtail
      = ((expMeasure 1).prod μg) (Set.Ici M ×ˢ Gtail) := (Measure.prod_prod _ _).symm
    _ = ((expMeasure 1).prod μg) (Hd.hcons ⁻¹' (Ggap M)) := by rw [Hd.hcons_preimage_Ggap]
    _ ≤ (((expMeasure 1).prod μg).map Hd.hcons) (Ggap M) :=
        Measure.le_map_apply Hd.measurable_hcons.aemeasurable _
    _ = μg (Ggap M) := by rw [Hd.map_hcons]

end OMA.S_mo_479412.Pos


namespace OMA.S_mo_479412

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Pos

namespace Tl

/-- The Chernoff weight with parameter 7. -/
noncomputable def W (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (7 / 8 - 7 * x))

theorem W_meas : Measurable W := by
  have h : Measurable (fun x : ℝ => Real.exp (7 / 8 - 7 * x)) := by fun_prop
  exact h.ennreal_ofReal

/-- One-gap moment: the integral of exp(7/8 - 7x) against Exp(1) is exp(7/8)/8, at most 3/8. -/
theorem lint_one : ∫⁻ x, W x ∂(expMeasure 1) ≤ ENNReal.ofReal (3 / 8) := by
  have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have h1 : ∫⁻ x, W x ∂(expMeasure 1) = ∫⁻ x, gammaPDF 1 1 x * W x :=
    lintegral_withDensity_eq_lintegral_mul _ hpdf W_meas
  have h2 : ∀ x : ℝ, gammaPDF 1 1 x * W x = (Set.Ici (0:ℝ)).indicator
      (fun y => ENNReal.ofReal (Real.exp (7 / 8) * Real.exp (-8 * y))) x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0:ℝ) from hx)]
      have hg : gammaPDF 1 1 x = ENNReal.ofReal (Real.exp (-x)) := by
        show exponentialPDF 1 x = _
        rw [exponentialPDF_of_nonneg hx]
        simp only [one_mul]
      rw [hg, W, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0:ℝ) from hx),
        gammaPDF_of_neg (lt_of_not_ge hx), zero_mul]
  have hint : IntegrableOn (fun y : ℝ => Real.exp (7 / 8) * Real.exp (-8 * y)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by norm_num : (-8:ℝ) < 0) 0).const_mul _)
  have h3 : ∫⁻ x in Set.Ici (0:ℝ), ENNReal.ofReal (Real.exp (7 / 8) * Real.exp (-8 * x))
      = ENNReal.ofReal (Real.exp (7 / 8) / 8) := by
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ici 0)]
        (fun y : ℝ => Real.exp (7 / 8) * Real.exp (-8 * y)) :=
      ae_of_all _ (fun y => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-8:ℝ) < 0) 0]
    congr 1
    rw [mul_zero, Real.exp_zero]
    ring
  rw [h1, lintegral_congr h2, lintegral_indicator measurableSet_Ici, h3]
  apply ENNReal.ofReal_le_ofReal
  have : Real.exp (7 / 8) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  linarith [Real.exp_one_lt_three]

/-- Bad event for a fixed horizon j. -/
def Bad (j : ℕ) : Set (ℕ → ℝ) := {g | ∑ i ∈ Finset.range j, g i < (j : ℝ) / 8}

theorem bad_sub (j : ℕ) :
    Bad j ⊆ {g | 1 ≤ ∏ i ∈ Finset.range j, W (g i)} := by
  intro g hg
  have hg' : ∑ i ∈ Finset.range j, g i < (j : ℝ) / 8 := hg
  have hprod : ∏ i ∈ Finset.range j, W (g i)
      = ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range j, (7 / 8 - 7 * g i))) := by
    simp only [W]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      (f := fun i => Real.exp (7 / 8 - 7 * g i)) (fun i _ => (Real.exp_pos _).le)]
  show 1 ≤ ∏ i ∈ Finset.range j, W (g i)
  rw [hprod, ENNReal.one_le_ofReal]
  apply Real.one_le_exp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  linarith

theorem lint_prod (j : ℕ) :
    ∫⁻ g, ∏ i ∈ Finset.range j, W (g i) ∂μg = (∫⁻ x, W x ∂(expMeasure 1)) ^ j := by
  have hind : iIndepFun (fun (i : ℕ) (g : ℕ → ℝ) => W (g i)) μg :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ : ℕ => W)
      (fun _ => W_meas)
  have key : ∫⁻ g, ∏ i ∈ Finset.range j, W (g i) ∂μg
      = ∏ i ∈ Finset.range j, ∫⁻ g, W (g i) ∂μg :=
    lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range j)
      (fun (i : ℕ) (g : ℕ → ℝ) => W (g i)) hind (fun i => W_meas.comp (measurable_pi_apply i))
  have hmarg : ∀ i : ℕ, ∫⁻ g, W (g i) ∂μg = ∫⁻ x, W x ∂(expMeasure 1) := by
    intro i
    rw [← lintegral_map W_meas (measurable_pi_apply i), Measure.infinitePi_map_eval]
  simp only [key, hmarg, Finset.prod_const, Finset.card_range]

theorem bad_le (j : ℕ) : μg (Bad j) ≤ ENNReal.ofReal (3 / 8) ^ j := by
  have hmeas : Measurable (fun g : ℕ → ℝ => ∏ i ∈ Finset.range j, W (g i)) :=
    Finset.measurable_prod _ (fun i _ => W_meas.comp (measurable_pi_apply i))
  calc μg (Bad j) ≤ μg {g | 1 ≤ ∏ i ∈ Finset.range j, W (g i)} := measure_mono (bad_sub j)
    _ = 1 * μg {g | 1 ≤ ∏ i ∈ Finset.range j, W (g i)} := (one_mul _).symm
    _ ≤ ∫⁻ g, ∏ i ∈ Finset.range j, W (g i) ∂μg := mul_meas_ge_le_lintegral hmeas 1
    _ = (∫⁻ x, W x ∂(expMeasure 1)) ^ j := lint_prod j
    _ ≤ ENNReal.ofReal (3 / 8) ^ j := pow_le_pow_left' lint_one j

theorem compl_sub : Gtailᶜ ⊆ ⋃ n : ℕ, Bad (n + 1) := by
  intro g hg
  have h : ¬ ∀ j : ℕ, (j : ℝ) / 8 ≤ ∑ i ∈ Finset.range j, g i := hg
  push Not at h
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => simp at hj
  | succ n => exact Set.mem_iUnion.mpr ⟨n, hj⟩

theorem compl_lt : μg Gtailᶜ < 1 := by
  have h1 : μg Gtailᶜ ≤ ∑' n : ℕ, ENNReal.ofReal (3 / 8) ^ (n + 1) :=
    (measure_mono compl_sub).trans
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => bad_le (n + 1)))
  rw [ENNReal.tsum_geometric_add_one] at h1
  have h2 : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 8) = ENNReal.ofReal (5 / 8) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0:ℝ) ≤ 3 / 8)]
    norm_num
  rw [h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 5 / 8),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3 / 8)] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [ENNReal.ofReal_lt_one]
  norm_num

end Tl

/-- All later gaps stay large with positive probability: a Chernoff bound and a union bound. -/
theorem tail_pos : 0 < μg Gtail := by
  have h := measure_univ_le_add_compl (μ := μg) Gtail
  rw [measure_univ] at h
  rcases eq_or_ne (μg Gtail) 0 with h0 | h0
  · rw [h0, zero_add] at h
    exact absurd Tl.compl_lt (not_lt.mpr h)
  · exact pos_iff_ne_zero.mpr h0


/-- L2: the gap factor is positive for every M. -/
theorem gap_pos (M : ℝ) : 0 < μg (Ggap M) :=
  lt_of_lt_of_le (ENNReal.mul_pos (head_pos M).ne' tail_pos.ne') (gap_split_le M)


namespace Stp

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators ENNReal NNReal

/-- The sign of one step bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma measurable_sgn : Measurable sgn := measurable_of_countable sgn

lemma stepLaw_apply (b : Bool) : stepLaw {b} = 2⁻¹ := by
  cases b <;> simp [stepLaw]

lemma integral_sgn : ∫ b, sgn b ∂stepLaw = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, stepLaw_apply, sgn]

/-- The i-th sign as a random variable on the step space. -/
def Y (i : ℕ) (b : ℕ → Bool) : ℝ := sgn (b i)

lemma measurable_Y (i : ℕ) : Measurable (Y i) := measurable_sgn.comp (measurable_pi_apply i)

lemma indep_Y : iIndepFun Y μs :=
  iIndepFun_infinitePi (P := fun _ : ℕ => stepLaw) (X := fun _ => sgn) (fun _ => measurable_sgn)

lemma integral_Y (i : ℕ) : ∫ b, Y i b ∂μs = 0 := by
  have h := integral_map (μ := μs) (measurable_pi_apply i).aemeasurable
    (measurable_sgn.aestronglyMeasurable (μ := μs.map (fun x : ℕ → Bool => x i)))
  rw [Measure.infinitePi_map_eval] at h
  rw [← integral_sgn, h]
  rfl

lemma Y_mem_Icc (i : ℕ) (b : ℕ → Bool) : Y i b ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold Y sgn
  split_ifs <;> constructor <;> norm_num

lemma subG_Y (i : ℕ) : HasSubgaussianMGF (Y i) 1 μs := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μs) (X := Y i)
    (a := -1) (b := 1) (measurable_Y i).aemeasurable (ae_of_all _ (Y_mem_Icc i)) (integral_Y i)
  have hc : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
    rw [h2]
    have h3 : ‖(2 : ℝ)‖₊ = 2 := by
      ext
      simp
    rw [h3]
    norm_num
  rwa [hc] at h

lemma Xstep_eq (b : ℕ → Bool) (k : ℕ) : Xstep b k = ∑ i ∈ Finset.range k, Y i b := rfl

lemma subG_sum (k : ℕ) :
    HasSubgaussianMGF (fun b => ∑ i ∈ Finset.range k, Y i b) (k : ℝ≥0) μs := by
  have h := HasSubgaussianMGF.sum_of_iIndepFun indep_Y (c := fun _ => (1 : ℝ≥0))
    (s := Finset.range k) (fun i _ => subG_Y i)
  simpa using h

lemma tail_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    μs.real {b | x ≤ |Xstep b k|} ≤ 2 * Real.exp (-x ^ 2 / (2 * k)) := by
  have hS := subG_sum k
  have h1 : μs.real {b | x ≤ ∑ i ∈ Finset.range k, Y i b} ≤ Real.exp (-x ^ 2 / (2 * k)) := by
    simpa using hS.measure_ge_le hx
  have h2 : μs.real {b | x ≤ -∑ i ∈ Finset.range k, Y i b} ≤ Real.exp (-x ^ 2 / (2 * k)) := by
    simpa using hS.neg.measure_ge_le hx
  have hsub : {b : ℕ → Bool | x ≤ |Xstep b k|} ⊆
      {b | x ≤ ∑ i ∈ Finset.range k, Y i b} ∪ {b | x ≤ -∑ i ∈ Finset.range k, Y i b} := by
    intro b hb
    have hb' : x ≤ |∑ i ∈ Finset.range k, Y i b| := hb
    rcases le_abs.mp hb' with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μs.real {b | x ≤ |Xstep b k|}
      ≤ μs.real ({b | x ≤ ∑ i ∈ Finset.range k, Y i b} ∪
          {b | x ≤ -∑ i ∈ Finset.range k, Y i b}) := measureReal_mono hsub
    _ ≤ μs.real {b | x ≤ ∑ i ∈ Finset.range k, Y i b} +
          μs.real {b | x ≤ -∑ i ∈ Finset.range k, Y i b} := measureReal_union_le _ _
    _ ≤ Real.exp (-x ^ 2 / (2 * k)) + Real.exp (-x ^ 2 / (2 * k)) := add_le_add h1 h2
    _ = 2 * Real.exp (-x ^ 2 / (2 * k)) := by ring

/-- The threshold at M = 0. -/
noncomputable def thr (c α : ℝ) (k : ℕ) : ℝ := c * (1 + ((k : ℝ) - 1) / 8) ^ α

lemma thr_nonneg (c α : ℝ) (hc : 0 < c) (k : ℕ) : 0 ≤ thr c α k := by
  unfold thr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_nonneg hc.le (Real.rpow_nonneg (by linarith) α)

/-- The exceedance event at index k. -/
def Exc (c α : ℝ) (k : ℕ) : Set (ℕ → Bool) := {b | thr c α k ≤ |Xstep b k|}

lemma measure_Exc_le (c α : ℝ) (hc : 0 < c) (k : ℕ) :
    μs (Exc c α k) ≤ ENNReal.ofReal (2 * Real.exp (-(thr c α k) ^ 2 / (2 * k))) := by
  have h := ofReal_measureReal (μ := μs) (s := Exc c α k)
  rw [← h]
  exact ENNReal.ofReal_le_ofReal (tail_bound k (thr_nonneg c α hc k))

lemma summable_exp_rpow {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Summable fun k : ℕ => Real.exp (-a * (k : ℝ) ^ ε) := by
  have h1 := isLittleO_exp_neg_mul_rpow_atTop ha (-2 / ε)
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have h3 := h1.comp_tendsto h2
  have h4 : Summable fun k : ℕ => ((k : ℝ) ^ ε) ^ (-2 / ε) := by
    have h5 : (fun k : ℕ => ((k : ℝ) ^ ε) ^ (-2 / ε)) = fun k : ℕ => (k : ℝ) ^ (-2 : ℝ) := by
      funext k
      rw [← Real.rpow_mul (Nat.cast_nonneg k)]
      congr 1
      field_simp
    rw [h5]
    exact Real.summable_nat_rpow.mpr (by norm_num)
  exact summable_of_isBigO_nat h4 h3.isBigO

lemma summable_bound (c α : ℝ) (hc : 0 < c) (hα : (1 / 2 : ℝ) < α) :
    Summable fun k : ℕ => 2 * Real.exp (-(thr c α k) ^ 2 / (2 * k)) := by
  have hd : 0 < c / (8 : ℝ) ^ α := div_pos hc (Real.rpow_pos_of_pos (by norm_num) α)
  set d : ℝ := c / (8 : ℝ) ^ α with hd_def
  have ha : 0 < d ^ 2 / 2 := by positivity
  have hε : 0 < 2 * α - 1 := by linarith
  have hsum := (summable_exp_rpow ha hε).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow hε.ne']
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkey : d ^ 2 / 2 * (k : ℝ) ^ (2 * α - 1) ≤ (thr c α k) ^ 2 / (2 * k) := by
      rw [le_div_iff₀ (mul_pos two_pos hk')]
      have hB : (k : ℝ) / 8 ≤ 1 + ((k : ℝ) - 1) / 8 := by linarith
      have h5 : ((k : ℝ) / 8) ^ α ≤ (1 + ((k : ℝ) - 1) / 8) ^ α :=
        Real.rpow_le_rpow (by positivity) hB (by linarith)
      rw [Real.div_rpow hk'.le (by norm_num)] at h5
      have h6 : d * (k : ℝ) ^ α ≤ thr c α k := by
        unfold thr
        calc d * (k : ℝ) ^ α = c * ((k : ℝ) ^ α / (8 : ℝ) ^ α) := by rw [hd_def]; ring
          _ ≤ c * (1 + ((k : ℝ) - 1) / 8) ^ α := mul_le_mul_of_nonneg_left h5 hc.le
      have h7 : (d * (k : ℝ) ^ α) ^ 2 ≤ (thr c α k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h6 2
      have hu : ((k : ℝ) ^ α) ^ 2 = (k : ℝ) ^ (2 * α - 1) * k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk'.le, ← Real.rpow_add_one hk'.ne']
        congr 1
        push_cast
        ring
      calc d ^ 2 / 2 * (k : ℝ) ^ (2 * α - 1) * (2 * k) = (d * (k : ℝ) ^ α) ^ 2 := by
            rw [mul_pow, hu]; ring
        _ ≤ (thr c α k) ^ 2 := h7
    have hexp : -(thr c α k) ^ 2 / (2 * k) ≤ -(d ^ 2 / 2) * (k : ℝ) ^ (2 * α - 1) := by
      rw [neg_div, neg_mul]
      exact neg_le_neg hkey
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

lemma abs_Xstep_le (b : ℕ → Bool) (k : ℕ) : |Xstep b k| ≤ k := by
  unfold Xstep
  calc |∑ i ∈ Finset.range k, if b i then (1 : ℝ) else -1|
      ≤ ∑ i ∈ Finset.range k, |if b i then (1 : ℝ) else -1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range k, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = k := by simp

lemma exists_nat_ge (c α : ℝ) (hc : 0 < c) (hα : 0 < α) (K : ℝ) :
    ∃ n : ℕ, K ≤ c * (1 + (n : ℝ)) ^ α := by
  have h : Tendsto (fun n : ℕ => c * (1 + (n : ℝ)) ^ α) atTop atTop := by
    apply Tendsto.const_mul_atTop hc
    apply (tendsto_rpow_atTop hα).comp
    exact tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact (h.eventually_ge_atTop K).exists

lemma mem_Gstep_of_eventually (c α : ℝ) (hc : 0 < c) (hα : 0 < α) (b : ℕ → Bool) (K n : ℕ)
    (hK : ∀ k, K ≤ k → b ∉ Exc c α k) (hn : (K : ℝ) ≤ c * (1 + (n : ℝ)) ^ α) :
    b ∈ Gstep c α n := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Xstep, rthr, hc]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hr : rthr n k = n + ((k : ℝ) - 1) / 8 := by
      simp [rthr, hk.ne']
    rw [hr]
    by_cases hkK : K ≤ k
    · have h0 : ¬ (thr c α k ≤ |Xstep b k|) := hK k hkK
      have h1 : |Xstep b k| < thr c α k := not_le.mp h0
      refine lt_of_lt_of_le h1 ?_
      unfold thr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) hα.le) hc.le
    · have h1 : |Xstep b k| ≤ k := abs_Xstep_le b k
      have h2 : (k : ℝ) < K := by exact_mod_cast not_le.mp hkK
      have h3 : c * (1 + (n : ℝ)) ^ α ≤ c * (1 + (n + ((k : ℝ) - 1) / 8)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by linarith) hα.le) hc.le
      linarith

/-- The step factor is positive for some nonnegative M (first Borel-Cantelli). -/
theorem step_pos_aux (c α : ℝ) (hc : 0 < c) (hα : (1 / 2 : ℝ) < α) :
    ∃ M : ℝ, 0 ≤ M ∧ 0 < μs (Gstep c α M) := by
  have hα0 : 0 < α := by linarith
  have hsum : ∑' k, μs (Exc c α k) ≠ ∞ :=
    ne_top_of_le_ne_top (summable_bound c α hc hα).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun k => measure_Exc_le c α hc k)
  have hae : ∀ᵐ b ∂μs, ∀ᶠ k in Filter.atTop, b ∉ Exc c α k := ae_eventually_notMem hsum
  by_contra hcon
  have hnull : ∀ n : ℕ, μs (Gstep c α n) = 0 := by
    intro n
    by_contra hne
    exact hcon ⟨n, Nat.cast_nonneg n, pos_iff_ne_zero.mpr hne⟩
  have hU : μs (⋃ n : ℕ, Gstep c α n) = 0 := measure_iUnion_null hnull
  have h0 : ∀ᵐ b ∂μs, b ∉ ⋃ n : ℕ, Gstep c α n := measure_eq_zero_iff_ae_notMem.mp hU
  have hF : ∀ᵐ b ∂μs, False := by
    filter_upwards [hae, h0] with b hb hb0
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hb
    obtain ⟨n, hn⟩ := exists_nat_ge c α hc hα0 K
    exact hb0 (Set.mem_iUnion.mpr ⟨n, mem_Gstep_of_eventually c α hc hα0 b K n hK hn⟩)
  obtain ⟨_, hfalse⟩ := hF.exists
  exact hfalse

end Stp

/-- L3: the step factor is positive for some (nonnegative) M. -/
theorem step_pos (c α : ℝ) (hc : 0 < c) (hα : (1 / 2 : ℝ) < α) :
    ∃ M : ℝ, 0 ≤ M ∧ 0 < μs (Gstep c α M) :=
  Stp.step_pos_aux c α hc hα


end Pos

/-- Part 2, direction alpha > 1/2: the walk stays in the cage forever with positive probability. -/
theorem part2_pos (c α : ℝ) (hc : 0 < c) (hα : (1 / 2 : ℝ) < α) :
    0 < walkLaw {ω | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} := by
  obtain ⟨M, hM0, hM⟩ := Pos.step_pos c α hc hα
  have hg : 0 < Pos.μg (Pos.Ggap M) := Pos.gap_pos M
  have hsub := Pos.prod_subset c α M hc (by linarith) hM0
  have hge :
      Pos.μg (Pos.Ggap M) * Pos.μs (Pos.Gstep c α M) ≤
        walkLaw {ω | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} := by
    calc Pos.μg (Pos.Ggap M) * Pos.μs (Pos.Gstep c α M)
        = walkLaw ((Pos.Ggap M) ×ˢ (Pos.Gstep c α M)) := by
          rw [walkLaw, Measure.prod_prod]
      _ ≤ _ := measure_mono hsub
  exact lt_of_lt_of_le (ENNReal.mul_pos hg.ne' hM.ne') hge

end OMA.S_mo_479412


theorem OMA.solution : type_of% @OMA.S_mo_479412.main := by
  refine ⟨fun l u z t hl hu ht => OMA.S_mo_479412.part1 l u z t hl hu ht, fun c α hc hα0 => ⟨fun h => ?_, fun h => OMA.S_mo_479412.part2_pos c α hc h⟩⟩
  by_contra hle
  have := OMA.S_mo_479412.part2_zero c α hc hα0 (not_lt.mp hle)
  rw [this] at h
  exact lt_irrefl _ h
