import OMAStatements.S_mo_425228
import Mathlib

/-!
Disproof of the general Schauder-basis assertion for the semimartingale
Hardy space, already on the one-point probability space. Deterministic
Heaviside paths with jump times in (0,1) have norm one and pairwise distance
two in the actual total-variation norm. This uncountable separated family
makes the space nonseparable; a countable Schauder basis would make it
separable. A separate local-martingale lemma verifies the deterministic
specialization, allowing stopping times to take the value infinity.
-/

/-! Elementary norm estimates for the total variation of real paths. -/

namespace BVNormBasics

open Set
open scoped ENNReal NNReal

lemma eVariation_add_le (f g : ℝ → ℝ) :
    eVariationOn (fun x => f x + g x) univ ≤ eVariationOn f univ + eVariationOn g univ := by
  unfold eVariationOn
  apply iSup_le
  intro p
  calc
    ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1)))
        (f (p.2.1 i) + g (p.2.1 i)) ≤
        ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact edist_add_add_le _ _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (le_iSup_of_le p le_rfl) (le_iSup_of_le p le_rfl)

lemma eVariation_neg (f : ℝ → ℝ) :
    eVariationOn (fun x => -f x) univ = eVariationOn f univ := by
  simp only [eVariationOn, edist_neg_neg]

lemma eVariation_sub_le (f g : ℝ → ℝ) :
    eVariationOn (fun x => f x - g x) univ ≤ eVariationOn f univ + eVariationOn g univ := by
  simpa only [sub_eq_add_neg, eVariation_neg] using eVariation_add_le f (fun x => -g x)

lemma eVariation_smul_le (c : ℝ) (f : ℝ → ℝ) :
    eVariationOn (fun x => c * f x) univ ≤ (‖c‖₊ : ℝ≥0∞) * eVariationOn f univ := by
  unfold eVariationOn
  apply iSup_le
  intro p
  calc
    ∑ i ∈ Finset.range p.1, edist (c * f (p.2.1 (i + 1))) (c * f (p.2.1 i)) =
        ∑ i ∈ Finset.range p.1, (‖c‖₊ : ℝ≥0∞) *
          edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [smul_eq_mul, ENNReal.smul_def] using
        edist_smul₀ c (f (p.2.1 (i + 1))) (f (p.2.1 i))
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      gcongr
      exact le_iSup_of_le p le_rfl

lemma bv_add {f g : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) : BoundedVariationOn (fun x => f x + g x) univ := by
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eVariation_add_le f g)

lemma bv_smul {f : ℝ → ℝ} (c : ℝ) (hf : BoundedVariationOn f univ) :
    BoundedVariationOn (fun x => c * f x) univ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) (eVariation_smul_le c f)

end BVNormBasics

/-! The deterministic one-point Hardy space, with its total variation norm. -/

namespace OnePointHardy

open Set Filter
open scoped Topology ENNReal NNReal

/-- Real càdlàg paths of finite total variation, extended by zero before time zero.
The jump at zero is included in the global variation. -/
def pathSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | (∀ x < 0, f x = 0) ∧ BoundedVariationOn f univ ∧
    (∀ x, ContinuousWithinAt f (Ici x) x) ∧
    ∀ x, ∃ l, Tendsto f (𝓝[Iio x] x) (𝓝 l)}
  zero_mem' := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [BoundedVariationOn, eVariationOn]
    · exact fun x => continuousWithinAt_const
    · exact fun x => ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨hf0, hfv, hfr, hfl⟩ ⟨hg0, hgv, hgr, hgl⟩
    refine ⟨?_, BVNormBasics.bv_add hfv hgv, ?_, ?_⟩
    · intro x hx
      simp [hf0 x hx, hg0 x hx]
    · exact fun x => (hfr x).add (hgr x)
    · intro x
      obtain ⟨l, hl⟩ := hfl x
      obtain ⟨k, hk⟩ := hgl x
      exact ⟨l + k, hl.add hk⟩
  smul_mem' := by
    rintro c f ⟨hf0, hfv, hfr, hfl⟩
    refine ⟨?_, BVNormBasics.bv_smul c hfv, ?_, ?_⟩
    · intro x hx
      simp [hf0 x hx]
    · exact fun x => continuousWithinAt_const.mul (hfr x)
    · intro x
      obtain ⟨l, hl⟩ := hfl x
      exact ⟨c * l, tendsto_const_nhds.mul hl⟩

/-- A finite-variation càdlàg path on the half-line, canonically extended by zero. -/
abbrev Path : Type := ↥pathSubmodule

instance : CoeFun Path (fun _ => ℝ → ℝ) := ⟨fun f => f.val⟩

lemma Path.zero_before (f : Path) (x : ℝ) (hx : x < 0) : f x = 0 :=
  f.property.1 x hx

lemma Path.boundedVariation (f : Path) : BoundedVariationOn (f : ℝ → ℝ) univ :=
  f.property.2.1

lemma Path.right_continuous (f : Path) (x : ℝ) :
    ContinuousWithinAt (f : ℝ → ℝ) (Ici x) x := f.property.2.2.1 x

lemma Path.left_limit (f : Path) (x : ℝ) :
    ∃ l, Tendsto (f : ℝ → ℝ) (𝓝[Iio x] x) (𝓝 l) := f.property.2.2.2 x

noncomputable def variationNorm : AddGroupNorm Path where
  toFun := fun f => (eVariationOn (f : ℝ → ℝ) univ).toReal
  map_zero' := by simp [eVariationOn]
  add_le' := by
    intro f g
    calc
      (eVariationOn (↑(f + g) : ℝ → ℝ) univ).toReal ≤
          (eVariationOn (f : ℝ → ℝ) univ + eVariationOn (g : ℝ → ℝ) univ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨Path.boundedVariation f, Path.boundedVariation g⟩) (BVNormBasics.eVariation_add_le f g)
      _ = _ := ENNReal.toReal_add (Path.boundedVariation f) (Path.boundedVariation g)
  neg' := by
    intro f
    exact congrArg ENNReal.toReal (BVNormBasics.eVariation_neg f)
  eq_zero_of_map_eq_zero' := by
    intro f hf
    have hv : eVariationOn (f : ℝ → ℝ) univ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hf).resolve_right (Path.boundedVariation f)
    apply Subtype.ext
    funext x
    have he := (eVariationOn.eq_zero_iff _).mp hv x (mem_univ x) (-1) (mem_univ (-1))
    have hx : f x = f (-1) := edist_eq_zero.mp he
    simpa [Path.zero_before f (-1) (by norm_num)] using hx

noncomputable instance : NormedAddCommGroup Path :=
  AddGroupNormClass.toNormedAddCommGroup variationNorm

lemma Path.norm_eq (f : Path) : ‖f‖ = (eVariationOn (f : ℝ → ℝ) univ).toReal := rfl

noncomputable instance : NormedSpace ℝ Path where
  norm_smul_le c f := by
    change (eVariationOn (fun x => c * f x) univ).toReal ≤
      ‖c‖ * (eVariationOn (f : ℝ → ℝ) univ).toReal
    calc
      _ ≤ ((‖c‖₊ : ℝ≥0∞) * eVariationOn (f : ℝ → ℝ) univ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Path.boundedVariation f))
          (BVNormBasics.eVariation_smul_le c f)
      _ = _ := by simp [ENNReal.toReal_mul]

lemma Path.dist_eq (f g : Path) :
    dist f g = (eVariationOn (fun x => f x - g x) univ).toReal := by
  rw [dist_eq_norm]
  rfl

end OnePointHardy

namespace OnePointMartingale

open MeasureTheory
open scoped NNReal

theorem constant_of_martingale (f : ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (hf : Martingale (fun t (_ : Unit) => f t) F (Measure.dirac ()))
    (t : ℝ≥0) : f t = f 0 := by
  have h := hf.condExp_ae_eq (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [condExp_const (F.le 0)] at h
  simpa using h

/-- On the one-point probability space, localization consists of deterministic
stopping levels. An unbounded family of stopped martingales is constant. -/
theorem zero_of_localized (f : ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (levels : ℕ → ℝ≥0) (hunbounded : ∀ t, ∃ n, t ≤ levels n)
    (hf : ∀ n, Martingale (fun t (_ : Unit) => f (min t (levels n)))
      F (Measure.dirac ())) (hzero : f 0 = 0) : f = 0 := by
  funext t
  obtain ⟨n, hn⟩ := hunbounded t
  have h := constant_of_martingale (fun t => f (min t (levels n))) F (hf n) t
  simpa [min_eq_left hn, hzero] using h

theorem finiteVariationPart_unique (X M A : ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (levels : ℕ → ℝ≥0) (hunbounded : ∀ t, ∃ n, t ≤ levels n)
    (hM : ∀ n, Martingale (fun t (_ : Unit) => M (min t (levels n)))
      F (Measure.dirac ())) (hzero : M 0 = 0)
    (hdecomp : X = M + A) : A = X := by
  have hMzero := zero_of_localized M F levels hunbounded hM hzero
  simpa [hMzero] using hdecomp.symm

/-- This version permits an infinite stopping level, as in the usual definition
of a local martingale. At an infinite level the stopped process is unchanged. -/
theorem zero_of_localized_withTop (f : ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (levels : ℕ → WithTop ℝ≥0)
    (hunbounded : ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ levels n)
    (hf : ∀ n, Martingale (fun t (_ : Unit) => f (min t ((levels n).untopD t)))
      F (Measure.dirac ())) (hzero : f 0 = 0) : f = 0 := by
  funext t
  obtain ⟨n, hn⟩ := hunbounded t
  have h := constant_of_martingale (fun t => f (min t ((levels n).untopD t))) F (hf n) t
  have hstop : min t ((levels n).untopD t) = t := by
    cases hlevel : levels n with
    | top => simp [hlevel]
    | coe s =>
      have hts : t ≤ s := WithTop.coe_le_coe.mp (hlevel ▸ hn)
      change min t s = t
      exact min_eq_left hts
  simpa [hstop, hzero] using h

theorem finiteVariationPart_unique_withTop (X M A : ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (levels : ℕ → WithTop ℝ≥0)
    (hunbounded : ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ levels n)
    (hM : ∀ n, Martingale (fun t (_ : Unit) => M (min t ((levels n).untopD t)))
      F (Measure.dirac ())) (hzero : M 0 = 0)
    (hdecomp : X = M + A) : A = X := by
  have hMzero := zero_of_localized_withTop M F levels hunbounded hM hzero
  simpa [hMzero] using hdecomp.symm

end OnePointMartingale

namespace HeavisideBV
open Set Filter Finset
open scoped Topology ENNReal

noncomputable def step (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

theorem step_nonneg (t x : ℝ) : 0 ≤ step t x := by unfold step; split_ifs <;> norm_num
theorem step_le_one (t x : ℝ) : step t x ≤ 1 := by unfold step; split_ifs <;> norm_num

theorem monotone_step (t : ℝ) : Monotone (step t) := by
  intro x y hxy
  unfold step
  split_ifs <;> try norm_num
  linarith

theorem zero_on_nonpos {t : ℝ} (ht : 0 < t) (x : ℝ) (hx : x ≤ 0) : step t x = 0 := by
  exact if_neg (by linarith)

theorem variation_eq_one (t : ℝ) : eVariationOn (step t) univ = 1 := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    have hinc (i : ℕ) : 0 ≤ step t (u (i + 1)) - step t (u i) :=
      sub_nonneg.mpr (monotone_step t (hu (Nat.le_succ i)))
    calc
      (∑ i ∈ range n, edist (step t (u (i + 1))) (step t (u i))) =
          ENNReal.ofReal (∑ i ∈ range n, (step t (u (i + 1)) - step t (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hinc i)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (hinc i)]
      _ = ENNReal.ofReal (step t (u n) - step t (u 0)) := by
        rw [sum_range_sub (fun i => step t (u i))]
      _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        linarith [step_nonneg t (u 0), step_le_one t (u n)]
  · have h := eVariationOn.edist_le (step t)
      (s := (univ : Set ℝ)) (x := t) (y := t - 1) (mem_univ _) (mem_univ _)
    norm_num [step, edist_dist, Real.dist_eq, show ¬ t ≤ t - 1 by linarith] at h
    exact h

theorem boundedVariation (t : ℝ) : BoundedVariationOn (step t) univ := by
  rw [BoundedVariationOn, variation_eq_one]
  simp

theorem continuousWithinAt_Ici (t x : ℝ) : ContinuousWithinAt (step t) (Ici x) x := by
  by_cases htx : t ≤ x
  · apply (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ)) (Ici x) x).congr
    · intro y hy
      simp [step, htx.trans hy]
    · simp [step, htx]
  · have hxt : x < t := lt_of_not_ge htx
    apply (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici x) x).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxt)] with y hy
      change y < t at hy
      simp [step, not_le.mpr hy]
    · simp [step, htx]

theorem exists_leftlimit (t x : ℝ) : ∃ l : ℝ, Tendsto (step t) (𝓝[Iio x] x) (𝓝 l) := by
  by_cases hxt : x ≤ t
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyt : y < t := lt_of_lt_of_le hy hxt
    simp [step, not_le.mpr hyt]
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hxt))] with y hy
    change t < y at hy
    simp [step, le_of_lt hy]

theorem two_le_sub_variation {t s : ℝ} (hts : t < s) :
    2 ≤ eVariationOn (fun x => step t x - step s x) univ := by
  let u : ℕ → ℝ := fun i => if i = 0 then t - 1 else if i = 1 then t else s
  have hu : Monotone u := by
    intro i j hij
    dsimp only [u]
    split_ifs <;> try omega
    all_goals linarith
  have h := eVariationOn.sum_le (f := fun x => step t x - step s x)
    (s := univ) (n := 2) hu (fun _ => mem_univ _)
  have htm : ¬ t ≤ t - 1 := by linarith
  have hsm : ¬ s ≤ t - 1 := by linarith
  norm_num [Finset.sum_range_succ, u, step, htm, hsm,
    hts.le, not_le.mpr hts, edist_dist, Real.dist_eq] at h
  exact h

end HeavisideBV

namespace HeavisideBV
open Set
open scoped ENNReal

theorem sub_variation_eq_two {t s : ℝ} (hts : t ≠ s) :
    eVariationOn (fun x => step t x - step s x) univ = 2 := by
  apply le_antisymm
  · have h := BVNormBasics.eVariation_sub_le (step t) (step s)
    simpa only [variation_eq_one, one_add_one_eq_two] using h
  · rcases lt_or_gt_of_ne hts with h | h
    · exact two_le_sub_variation h
    · have hlow := two_le_sub_variation h
      rw [← BVNormBasics.eVariation_neg (fun x => step s x - step t x)] at hlow
      simpa only [neg_sub] using hlow

end HeavisideBV

/-! Countable Schauder bases cannot exist in a space containing an uncountable
uniformly separated family. No completeness assumption is needed. -/

namespace SchauderSeparation

open TopologicalSpace Filter
open scoped Topology BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem separable_of_series_representation
    (b : ℕ → X)
    (h : ∀ x : X, ∃ c : ℕ → ℝ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, c i • b i) atTop (𝓝 x)) :
    SeparableSpace X := by
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set X) := by
    intro x
    obtain ⟨c, hc⟩ := h x
    apply mem_closure_of_tendsto hc
    apply Eventually.of_forall
    intro n
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact hd.isSeparable_iff.mp ((Set.countable_range b).isSeparable.span (R := ℝ))

theorem separable_of_norm_residual_tendsto
    (b : ℕ → X)
    (h : ∀ x : X, ∃ c : ℕ → ℝ,
      Tendsto (fun n => ‖x - ∑ i ∈ Finset.range n, c i • b i‖) atTop (𝓝 0)) :
    SeparableSpace X := by
  apply separable_of_series_representation b
  intro x
  obtain ⟨c, hc⟩ := h x
  refine ⟨c, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hc

theorem basis_separable (b : SchauderBasis ℝ X) : SeparableSpace X := by
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set X) := by
    intro x
    apply mem_closure_of_tendsto (b.tendsto_proj x)
    apply Eventually.of_forall
    intro n
    show b.proj n x ∈ Submodule.span ℝ (Set.range b)
    rw [SchauderBasis.proj_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact hd.isSeparable_iff.mp ((Set.countable_range b).isSeparable.span (R := ℝ))

theorem not_separable_of_interval_separated
    (e : Set.Ioo (0 : ℝ) 1 → X)
    (hsep : ∀ s t, s ≠ t → 1 ≤ dist (e s) (e t)) : ¬ SeparableSpace X := by
  intro hs
  let : SeparableSpace X := hs
  have hd : Pairwise (fun s t : Set.Ioo (0 : ℝ) 1 =>
      Disjoint (Metric.ball (e s) (1 / 2 : ℝ)) (Metric.ball (e t) (1 / 2 : ℝ))) := by
    intro s t hst
    apply Metric.ball_disjoint_ball
    convert hsep s t hst using 1 <;> norm_num
  have hc : Countable (Set.Ioo (0 : ℝ) 1) := hd.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball) (fun s => ⟨e s, by simp⟩)
  have hcount : (Set.Ioo (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp hc
  norm_num at hcount

theorem no_basis_of_interval_separated
    (e : Set.Ioo (0 : ℝ) 1 → X)
    (hsep : ∀ s t, s ≠ t → 1 ≤ dist (e s) (e t)) :
    ¬ Nonempty (SchauderBasis ℝ X) := by
  rintro ⟨b⟩
  exact not_separable_of_interval_separated e hsep (basis_separable b)

end SchauderSeparation

namespace OnePointHardy

open Set

noncomputable def stepPath (t : Ioo (0 : ℝ) 1) : Path :=
  ⟨HeavisideBV.step t, by
    refine ⟨?_, HeavisideBV.boundedVariation t,
      HeavisideBV.continuousWithinAt_Ici t, HeavisideBV.exists_leftlimit t⟩
    intro x hx
    exact HeavisideBV.zero_on_nonpos t.property.1 x hx.le⟩

theorem stepPath_dist {s t : Ioo (0 : ℝ) 1} (hst : s ≠ t) :
    dist (stepPath s) (stepPath t) = 2 := by
  rw [Path.dist_eq]
  change (eVariationOn (fun x => HeavisideBV.step s x - HeavisideBV.step t x) univ).toReal = 2
  rw [HeavisideBV.sub_variation_eq_two (fun h => hst (Subtype.ext h))]
  norm_num

theorem not_separable : ¬ @TopologicalSpace.SeparableSpace Path
    (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) := by
  apply SchauderSeparation.not_separable_of_interval_separated stepPath
  intro s t hst
  rw [stepPath_dist hst]
  norm_num

theorem no_schauder_basis : ¬ Nonempty (SchauderBasis ℝ Path) := by
  apply SchauderSeparation.no_basis_of_interval_separated stepPath
  intro s t hst
  rw [stepPath_dist hst]
  norm_num

end OnePointHardy

namespace OnePointHardy

open Set Filter OMA.S_mo_425228
open scoped Topology

theorem no_raw_basis : ¬ HasBasis := by
  rintro ⟨b, hb, hrep⟩
  let bPath : ℕ → Path := fun n => ⟨b n, hb n⟩
  apply not_separable
  apply SchauderSeparation.separable_of_norm_residual_tendsto bPath
  intro x
  obtain ⟨c, hc, _⟩ := hrep (x : ℝ → ℝ) x.property
  refine ⟨c, ?_⟩
  change Tendsto (fun n => (eVariationOn (fun t => x t -
    ∑ i ∈ Finset.range n, c i * b i t) univ).toReal) atTop (𝓝 0) at hc
  convert hc using 1
  funext n
  rw [Path.norm_eq]
  apply congrArg (fun f : ℝ → ℝ => (eVariationOn f univ).toReal)
  funext t
  simp [bPath]

end OnePointHardy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425228.main) :=
  OnePointHardy.no_raw_basis
