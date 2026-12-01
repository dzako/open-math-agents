import OMAStatements.S_mo_121036
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Completion

/-!
Proof of `OMA.S_mo_121036.main` (MathOverflow 121036: Do ergodic isometries have discrete spectrum?).

Let `(X, d)` be a separable metric space, `μ` a Borel probability measure on `X`,
and `T : X → X` an ergodic measure-preserving isometry.
1. The topological support `S = {x : X | ∀ ε > 0, 0 < μ (Metric.ball x ε)}` is closed,
   has full measure (`μ Sᶜ = 0`), is `T`-invariant (`T '' S ⊆ S`), and satisfies:
   every orbit `{T^[n] x₀}` (`x₀ ∈ S`) is dense in `S` (via ergodicity applied to
   `⋃ n, B(T^[n] x₀, ε/2)`). Consequently `μ (B(y, ε)) ≥ μ (B(x₀, ε/2)) > 0` uniformly
   for `y ∈ S`, which forces `TotallyBounded S` by a packing bound.
2. Taking `K := closure ((↑) '' S)` inside the metric completion `UniformSpace.Completion X`
   yields a compact metric space on which `R := Completion.map T |_K` is a minimal surjective
   isometry. Defining `π : X → K` to agree with `(↑)` on `S` and `ν := μ.map π` gives a
   measure-preserving equivariant map injective on `S`. Since `π|_S : S → K` is a topological
   inducing map, a σ-algebra induction shows every Borel set `E ⊆ X` agrees `μ`-a.e. with
   `π ⁻¹' F` for a Borel set `F ⊆ K`.
3. On `(K, ν, R)`, the continuous symmetric `R`-invariant tent kernels
   `k_ε(x, y) = max 0 (1 - dist x y / ε)` define integral operators `A_ε : L²(ν) →L[ℂ] L²(ν)`
   that are symmetric, commute with the unitary Koopman operator `U_R`, and are compact
   (operator-norm limits of finite-rank partition approximations). Moreover,
   `c_ε(x) = ∫ k_ε(x, y) dν(y)` is continuous and `R`-invariant, hence constant `c_ε > 0`
   by minimality of `R`.
4. Each nonzero eigenspace `E_λ(A_ε)` is finite-dimensional and `U_R`-invariant, so by
   `Module.End.exists_eigenvalue` over `ℂ` it is contained in the closed span `W` of
   `U_R`-eigenfunctions. Any `f ∈ Wᗮ` therefore satisfies `A_ε f ⊥ ⨆ λ, E_λ(A_ε)`, hence
   `A_ε f = 0` by `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`.
   As `ε → 0`, `c_ε⁻¹ A_ε g → g` uniformly for every `g ∈ C(K, ℂ)`, forcing `⟪f, g⟫ = 0`
   for all `g ∈ C(K, ℂ)`, hence `f = 0` by `ContinuousMap.toLp_denseRange`.
5. Pulling back via the surjective linear isometry `Lp.compMeasurePreservingₗᵢ ℂ π hπ_mp`
   yields pure discrete spectrum on `L²(X, μ; ℂ)`.
-/

namespace OMA.P_mo_121036

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

-- ============================================================================
-- Section 1: Support `S`, orbit density, and total boundedness
-- ============================================================================

section Support

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X}

private def suppSet (μ : Measure X) : Set X :=
  {x : X | ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball x ε)}

private lemma isClosed_suppSet : IsClosed (suppSet μ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [suppSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
  rcases hx with ⟨ε, hε, hzero⟩
  refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
  simp only [suppSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt, nonpos_iff_eq_zero]
  refine ⟨ε / 2, half_pos hε, le_antisymm ?_ (zero_le' : (0 : ℝ≥0∞) ≤ _)⟩
  calc μ (Metric.ball y (ε / 2)) ≤ μ (Metric.ball x ε) := by
        refine measure_mono (fun z hz => ?_)
        rw [Metric.mem_ball] at hy hz ⊢
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < ε / 2 + ε / 2 := add_lt_add hz hy
          _ = ε := add_halves ε
    _ = 0 := hzero

private lemma measure_compl_suppSet : μ (suppSet μ)ᶜ = 0 := by
  rcases TopologicalSpace.exists_countable_basis X with ⟨B, hB_count, _, hB_basis⟩
  let B0 : Set (Set X) := {U ∈ B | μ U = 0}
  have hB0_count : B0.Countable := hB_count.mono (Set.sep_subset B (fun U => μ U = 0))
  have hsub : (suppSet μ)ᶜ ⊆ ⋃ U ∈ B0, U := by
    intro x hx
    simp only [suppSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
    rcases hx with ⟨ε, hε, hzero⟩
    rcases hB_basis.mem_nhds_iff.mp (Metric.ball_mem_nhds x hε) with ⟨U, hUB, hxU, hUsub⟩
    refine Set.mem_iUnion₂.mpr ⟨U, ⟨hUB, le_antisymm ?_ (zero_le' : (0 : ℝ≥0∞) ≤ _)⟩, hxU⟩
    calc μ U ≤ μ (Metric.ball x ε) := measure_mono hUsub
      _ = 0 := hzero
  have hnull : μ (⋃ U ∈ B0, U) = 0 := measure_biUnion_null_iff hB0_count |>.mpr (fun U hU => hU.2)
  exact measure_mono_null hsub hnull

private lemma nonempty_suppSet : (suppSet μ).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have h1 : μ Set.univ = 0 := by
    have : (suppSet μ)ᶜ = Set.univ := by rw [hempty, Set.compl_empty]
    rw [← this]; exact measure_compl_suppSet
  rw [measure_univ] at h1
  exact one_ne_zero h1

private lemma preimage_ball_isometry (hT : Isometry T) (x : X) (ε : ℝ) :
    T ⁻¹' Metric.ball (T x) ε = Metric.ball x ε := by
  ext y
  simp [Metric.mem_ball, hT.dist_eq]

private lemma measure_ball_iterate_eq (hT : Isometry T) (hmp : MeasurePreserving T μ μ)
    (n : ℕ) (x : X) (ε : ℝ) :
    μ (Metric.ball (T^[n] x) ε) = μ (Metric.ball x ε) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      preimage_ball_isometry hT, ih]

private lemma mapsTo_suppSet (hT : Isometry T) (hmp : MeasurePreserving T μ μ) :
    Set.MapsTo T (suppSet μ) (suppSet μ) := by
  intro x hx ε hε
  rw [← hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    preimage_ball_isometry hT]
  exact hx ε hε

private lemma orbit_dense_in_suppSet (hT : Isometry T) (hErg : Ergodic T μ)
    {x₀ : X} (hx₀ : x₀ ∈ suppSet μ) {y : X} (hy : y ∈ suppSet μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, dist (T^[n] x₀) y < ε := by
  let U : Set X := ⋃ n : ℕ, Metric.ball (T^[n] x₀) (ε / 2)
  have hU_open : IsOpen U := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_sub_pre : U ⊆ T ⁻¹' U := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', Metric.mem_ball, hT.dist_eq]
    exact hn
  have hU_ae : (U : Set X) ≤ᵐ[μ] T ⁻¹' U := Eventually.of_forall (fun _ hz => hU_sub_pre hz)
  have hzero_or_univ := hErg.ae_empty_or_univ_of_ae_le_preimage hU_meas.nullMeasurableSet hU_ae
  have hU_pos : 0 < μ U := lt_of_lt_of_le (hx₀ (ε / 2) (half_pos hε))
    (measure_mono (Set.subset_iUnion (fun n : ℕ => Metric.ball (T^[n] x₀) (ε / 2)) 0))
  have hU_compl_zero : μ Uᶜ = 0 := by
    rcases hzero_or_univ with hemp | huniv
    · have : μ U = 0 := by
        rw [measure_congr hemp, measure_empty]
      exact (hU_pos.ne' this).elim
    · exact ae_eq_univ.mp huniv
  -- Since `y ∈ suppSet μ`, `μ (ball y (ε/2)) > 0`, so `ball y (ε/2) ∩ U` is nonempty.
  have hinter_ne : (Metric.ball y (ε / 2) ∩ U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball y (ε / 2) ⊆ Uᶜ := Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    have hzero : μ (Metric.ball y (ε / 2)) = 0 := measure_mono_null hsub hU_compl_zero
    exact (hy (ε / 2) (half_pos hε)).ne' hzero
  rcases hinter_ne with ⟨z, hzy, hzU⟩
  rcases Set.mem_iUnion.mp hzU with ⟨n, hzn⟩
  refine ⟨n, ?_⟩
  rw [Metric.mem_ball] at hzy hzn
  calc dist (T^[n] x₀) y ≤ dist (T^[n] x₀) z + dist z y := dist_triangle _ _ _
    _ = dist z (T^[n] x₀) + dist z y := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hzn hzy
    _ = ε := add_halves ε

private lemma totallyBounded_suppSet (hT : Isometry T) (hErg : Ergodic T μ) :
    TotallyBounded (suppSet μ) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases nonempty_suppSet (μ := μ) with ⟨x₀, hx₀⟩
  let c : ℝ≥0∞ := μ (Metric.ball x₀ (ε / 4))
  have hc_pos : 0 < c := hx₀ (ε / 4) (by linarith)
  have hc_ne_top : c ≠ ⊤ := measure_ne_top μ _
  -- Uniform lower bound: every `y ∈ suppSet μ` has `c ≤ μ (ball y (ε / 2))`.
  have hunif : ∀ y ∈ suppSet μ, c ≤ μ (Metric.ball y (ε / 2)) := by
    intro y hy
    rcases orbit_dense_in_suppSet hT hErg hx₀ hy (show 0 < ε / 4 by linarith) with ⟨n, hn⟩
    calc c = μ (Metric.ball (T^[n] x₀) (ε / 4)) :=
          (measure_ball_iterate_eq hT hErg.toMeasurePreserving n x₀ (ε / 4)).symm
      _ ≤ μ (Metric.ball y (ε / 2)) := by
          refine measure_mono (fun z hz => ?_)
          rw [Metric.mem_ball] at hz ⊢
          calc dist z y ≤ dist z (T^[n] x₀) + dist (T^[n] x₀) y := dist_triangle _ _ _
            _ < ε / 4 + ε / 4 := add_lt_add hz hn
            _ = ε / 2 := by ring
  -- Any finite `ε`-separated subset of `suppSet μ` has cardinality bounded by `N`.
  have hcard_le : ∀ F : Finset X, (↑F : Set X) ⊆ suppSet μ →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ dist a b) →
      (F.card : ℝ≥0∞) * c ≤ 1 := by
    intro F hF_sub hF_sep
    have hdisj : (F : Set X).PairwiseDisjoint (fun y => Metric.ball y (ε / 2)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      rw [Metric.mem_ball] at hza hzb
      have hle := hF_sep a ha b hb hab
      have hlt : dist a b < ε := by
        calc dist a b ≤ dist a z + dist z b := dist_triangle a z b
          _ = dist z a + dist z b := by rw [dist_comm a z]
          _ < ε / 2 + ε / 2 := add_lt_add hza hzb
          _ = ε := add_halves ε
      linarith
    calc (F.card : ℝ≥0∞) * c = ∑ _y ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, μ (Metric.ball y (ε / 2)) :=
          Finset.sum_le_sum (fun y hy => hunif y (hF_sub hy))
      _ = μ (⋃ y ∈ F, Metric.ball y (ε / 2)) :=
          (measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  -- Pick `N : ℕ` strictly exceeding `1 / c.toReal`.
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  rcases exists_nat_gt (1 / c.toReal) with ⟨N, hN⟩
  have hbound : ∀ F : Finset X, (↑F : Set X) ⊆ suppSet μ →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ dist a b) → F.card < N := by
    intro F hF_sub hF_sep
    have h1 := hcard_le F hF_sub hF_sep
    have h2 : ((F.card : ℝ≥0∞) * c).toReal ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
    have h3 : (F.card : ℝ) ≤ 1 / c.toReal := (le_div_iff₀ hc_real_pos).mpr h2
    exact Nat.cast_lt.mp (lt_of_le_of_lt h3 hN)
  -- By backward induction on `N - F.card`, construct a maximal `ε`-separated `Finset`.
  have hex_max : ∀ k : ℕ, ∀ F : Finset X, (↑F : Set X) ⊆ suppSet μ →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ dist a b) → N - F.card ≤ k →
      ∃ G : Finset X, (↑G : Set X) ⊆ suppSet μ ∧ suppSet μ ⊆ ⋃ y ∈ (G : Set X), Metric.ball y ε := by
    intro k
    induction k with
    | zero =>
      intro F hF_sub hF_sep hle
      have := hbound F hF_sub hF_sep
      omega
    | succ m ih =>
      intro F hF_sub hF_sep hle
      by_cases hcov : suppSet μ ⊆ ⋃ y ∈ (F : Set X), Metric.ball y ε
      · exact ⟨F, hF_sub, hcov⟩
      · rw [Set.not_subset] at hcov
        rcases hcov with ⟨z, hzS, hznot⟩
        have hz_sep : ∀ y ∈ F, ε ≤ dist z y := by
          intro y hy
          by_contra hlt
          push Not at hlt
          exact hznot (Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr hlt⟩)
        have hz_not_mem : z ∉ F := fun h => by
          have := hz_sep z h; rw [dist_self] at this; linarith
        classical
        let F' := insert z F
        have hF'_sub : (↑F' : Set X) ⊆ suppSet μ := by
          intro a ha
          simp only [F', Finset.coe_insert, Set.mem_insert_iff] at ha
          rcases ha with rfl | h
          · exact hzS
          · exact hF_sub h
        have hF'_sep : ∀ a ∈ F', ∀ b ∈ F', a ≠ b → ε ≤ dist a b := by
          intro a ha b hb hab
          simp only [F', Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact hz_sep b hb
          · rw [dist_comm]; exact hz_sep a ha
          · exact hF_sep a ha b hb hab
        have hcard' : F'.card = F.card + 1 := Finset.card_insert_of_notMem hz_not_mem
        exact ih F' hF'_sub hF'_sep (by omega)
  rcases hex_max N ∅ (by simp) (by simp) (by simp) with ⟨G, _, hG_cov⟩
  exact ⟨(G : Set X), G.finite_toSet, hG_cov⟩

end Support

-- ============================================================================
-- Section 2: Compact completion `K`, minimal surjective isometry `R`, and `π`
-- ============================================================================

section CompactModel

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X}

/-- Topological inducing map pulls back Borel sets surjectively onto Borel sets. -/
private lemma exists_measurableSet_preimage_of_isInducing
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Topology.IsInducing f) :
    ∀ E : Set α, MeasurableSet E → ∃ F : Set β, MeasurableSet F ∧ E = f ⁻¹' F := by
  intro E hE
  rw [BorelSpace.measurable_eq (α := α)] at hE
  refine MeasurableSpace.generateFrom_induction {U : Set α | IsOpen U}
    (fun s _ => ∃ F : Set β, MeasurableSet F ∧ s = f ⁻¹' F)
    (fun s hs _ => ?_)
    ⟨∅, MeasurableSet.empty, rfl⟩
    (fun s _ ⟨F, hFm, hFs⟩ => ⟨Fᶜ, hFm.compl, by rw [hFs, Set.preimage_compl]⟩)
    (fun g _ hg => ?_)
    E hE
  · rcases hf.isOpen_iff.mp hs with ⟨U, hUopen, rfl⟩
    exact ⟨U, hUopen.measurableSet, rfl⟩
  · choose F hFm hFg using hg
    refine ⟨⋃ n, F n, MeasurableSet.iUnion hFm, ?_⟩
    rw [Set.preimage_iUnion]
    exact Set.iUnion_congr hFg

end CompactModel

-- ============================================================================
-- Section 3: Pure discrete spectrum for minimal surjective isometries on compact `K`
-- ============================================================================

section CompactDiscreteSpectrum

variable {K : Type} [MetricSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν]
  {R : K → K}

private noncomputable def tentKernel (ε : ℝ) (x y : K) : ℝ :=
  max 0 (1 - dist x y / ε)

private lemma tentKernel_nonneg (ε : ℝ) (x y : K) : 0 ≤ tentKernel ε x y :=
  le_max_left _ _

private lemma tentKernel_le_one {ε : ℝ} (hε : 0 < ε) (x y : K) : tentKernel ε x y ≤ 1 := by
  dsimp [tentKernel]
  refine max_le zero_le_one ?_
  have : 0 ≤ dist x y / ε := div_nonneg dist_nonneg hε.le
  linarith

private lemma tentKernel_symm (ε : ℝ) (x y : K) : tentKernel ε x y = tentKernel ε y x := by
  simp [tentKernel, dist_comm]

private lemma tentKernel_isometry {ε : ℝ} (hR : Isometry R) (x y : K) :
    tentKernel ε (R x) (R y) = tentKernel ε x y := by
  simp [tentKernel, hR.dist_eq]

private lemma tentKernel_lipschitz {ε : ℝ} (hε : 0 < ε) (x x' y : K) :
    |tentKernel ε x y - tentKernel ε x' y| ≤ dist x x' / ε := by
  dsimp [tentKernel]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  have h1 : |max (1 - dist x y / ε) 0 - max (1 - dist x' y / ε) 0| ≤
      |(1 - dist x y / ε) - (1 - dist x' y / ε)| := abs_max_sub_max_le_abs _ _ _
  have h2 : (1 - dist x y / ε) - (1 - dist x' y / ε) = (dist x' y - dist x y) / ε := by ring
  rw [h2, abs_div, abs_of_pos hε] at h1
  refine le_trans h1 (div_le_div_of_nonneg_right ?_ hε.le)
  rw [abs_sub_comm]
  exact abs_dist_sub_le x x' y

private lemma continuous_tentKernel (ε : ℝ) : Continuous (fun p : K × K => tentKernel ε p.1 p.2) :=
  continuous_const.max (continuous_const.sub (continuous_dist.div_const ε))

private lemma tentKernel_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {x y : K} (h : ε ≤ dist x y) :
    tentKernel ε x y = 0 := by
  dsimp [tentKernel]
  refine max_eq_left ?_
  have : 1 ≤ dist x y / ε := (one_le_div hε).mpr h
  linarith

/-- On a probability space, `∫ ‖f y‖ dν ≤ ‖f‖_{L²}`. -/
private lemma integral_norm_le_lp_norm (f : Lp ℂ 2 ν) :
    ∫ y, ‖f y‖ ∂ν ≤ ‖f‖ := by
  have h1 : eLpNorm f 1 ν ≤ eLpNorm f 2 ν :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
  have hfin : eLpNorm f 2 ν ≠ ⊤ := Lp.eLpNorm_ne_top f
  have hle : (eLpNorm f 1 ν).toReal ≤ (eLpNorm f 2 ν).toReal :=
    ENNReal.toReal_mono hfin h1
  have hnorm2 : ‖f‖ = (eLpNorm f 2 ν).toReal := Lp.norm_def f
  have hnorm1 : ∫ y, ‖f y‖ ∂ν = (eLpNorm f 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  rw [hnorm1, hnorm2]
  exact hle

/-- Pointwise kernel integral `T_ε f x = ∫ k_ε(x, y) f(y) dν(y)`. -/
private noncomputable def tentEval (ν : Measure K) (ε : ℝ) (f : Lp ℂ 2 ν) (x : K) : ℂ :=
  ∫ y, (tentKernel ε x y : ℂ) * f y ∂ν

private lemma integrable_tent_mul {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) (x : K) :
    Integrable (fun y => (tentKernel ε x y : ℂ) * f y) ν := by
  have hf1 : Integrable f ν := (Lp.memLp f).integrable one_le_two
  have hk_c : Continuous (fun y => (tentKernel ε x y : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id))
  refine hf1.norm.mono' (hk_c.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentKernel_nonneg ε x y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (tentKernel_le_one hε x y)

private lemma norm_tentEval_le {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) (x : K) :
    ‖tentEval ν ε f x‖ ≤ ‖f‖ := by
  have hf1 : Integrable f ν := (Lp.memLp f).integrable one_le_two
  calc ‖tentEval ν ε f x‖ ≤ ∫ y, ‖(tentKernel ε x y : ℂ) * f y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ ∂ν := by
        refine integral_mono (integrable_tent_mul hε f x).norm hf1.norm (fun y => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentKernel_nonneg ε x y)]
        exact mul_le_of_le_one_left (norm_nonneg _) (tentKernel_le_one hε x y)
    _ ≤ ‖f‖ := integral_norm_le_lp_norm f

private lemma norm_tentEval_sub_le {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) (x x' : K) :
    ‖tentEval ν ε f x - tentEval ν ε f x'‖ ≤ (dist x x' / ε) * ‖f‖ := by
  have hf1 : Integrable f ν := (Lp.memLp f).integrable one_le_two
  have hsub : tentEval ν ε f x - tentEval ν ε f x' =
      ∫ y, ((tentKernel ε x y - tentKernel ε x' y : ℝ) : ℂ) * f y ∂ν := by
    dsimp [tentEval]
    rw [← integral_sub (integrable_tent_mul hε f x) (integrable_tent_mul hε f x')]
    congr 1; ext y; push_cast; ring
  rw [hsub]
  calc ‖∫ y, ((tentKernel ε x y - tentKernel ε x' y : ℝ) : ℂ) * f y ∂ν‖
      ≤ ∫ y, ‖((tentKernel ε x y - tentKernel ε x' y : ℝ) : ℂ) * f y‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (dist x x' / ε) * ‖f y‖ ∂ν := by
        have hint_lhs : Integrable (fun y => ‖((tentKernel ε x y - tentKernel ε x' y : ℝ) : ℂ) * f y‖) ν := by
          have h1 : Integrable (fun y => ((tentKernel ε x y - tentKernel ε x' y : ℝ) : ℂ) * f y) ν :=
            ((integrable_tent_mul hε f x).sub (integrable_tent_mul hε f x')).congr
              (Eventually.of_forall (fun y => by
                change (tentKernel ε x y : ℂ) * f y - (tentKernel ε x' y : ℂ) * f y = _
                push_cast; ring))
          exact h1.norm
        refine integral_mono hint_lhs (hf1.norm.const_mul _) (fun y => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (tentKernel_lipschitz hε x x' y) (norm_nonneg _)
    _ = (dist x x' / ε) * ∫ y, ‖f y‖ ∂ν := integral_const_mul _ _
    _ ≤ (dist x x' / ε) * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm f) (div_nonneg dist_nonneg hε.le)

private lemma continuous_tentEval {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) :
    Continuous (tentEval ν ε f) := by
  rw [Metric.continuous_iff]
  intro x η hη
  refine ⟨ε * η / (‖f‖ + 1), by positivity, fun x' hx' => ?_⟩
  rw [dist_eq_norm]
  calc ‖tentEval ν ε f x' - tentEval ν ε f x‖
      ≤ (dist x' x / ε) * ‖f‖ := norm_tentEval_sub_le hε f x' x
    _ ≤ (dist x' x / ε) * (‖f‖ + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg dist_nonneg hε.le)
    _ < (ε * η / (‖f‖ + 1) / ε) * (‖f‖ + 1) := by
        have hpos : 0 < ‖f‖ + 1 := by positivity
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hx' hε) hpos
    _ = η := by field_simp [hε.ne', (show (‖f‖ + 1 : ℝ) ≠ 0 by positivity)]

private lemma memLp_tentEval {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) :
    MemLp (tentEval ν ε f) 2 ν :=
  MemLp.of_bound (continuous_tentEval hε f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (norm_tentEval_le hε f))

/-- Linear functional `f ↦ tentEval ν ε f x` as a continuous linear map `L²(ν) →L[ℂ] ℂ`. -/
private noncomputable def tentEvalCLM (ν : Measure K) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (x : K) : Lp ℂ 2 ν →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => tentEval ν ε f x
      map_add' := fun f g => by
        dsimp [tentEval]
        rw [← integral_add (integrable_tent_mul hε f x) (integrable_tent_mul hε g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        change (tentKernel ε x y : ℂ) * ((f + g : Lp ℂ 2 ν) : K → ℂ) y = _
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        dsimp [tentEval]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        change (tentKernel ε x y : ℂ) * ((c • f : Lp ℂ 2 ν) : K → ℂ) y = _
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun f => by rw [one_mul]; exact norm_tentEval_le hε f x)

/-- Integral operator `A_ε : L²(ν) →L[ℂ] L²(ν)` with kernel `tentKernel ε`. -/
private noncomputable def tentOp (ν : Measure K) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_tentEval hε f).toLp (tentEval ν ε f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_tentEval hε (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_tentEval hε f).toLp _) ((memLp_tentEval hε g).toLp _),
          (memLp_tentEval hε f).coeFn_toLp, (memLp_tentEval hε g).coeFn_toLp] with x hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        exact (tentEvalCLM ν hε x).map_add f g
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_tentEval hε (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_tentEval hε f).toLp _),
          (memLp_tentEval hε f).coeFn_toLp] with x hcf hsm hf
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf]
        exact (tentEvalCLM ν hε x).map_smul c f }
    1 (fun f => by
      rw [one_mul]
      have h1 : eLpNorm ((memLp_tentEval hε f).toLp (tentEval ν ε f)) 2 ν ≤
          (ν Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖f‖ := by
        rw [eLpNorm_congr_ae (memLp_tentEval hε f).coeFn_toLp]
        exact eLpNorm_le_of_ae_bound (Eventually.of_forall (norm_tentEval_le hε f))
      rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
      rw [Lp.norm_def]
      calc (eLpNorm ((memLp_tentEval hε f).toLp (tentEval ν ε f)) 2 ν).toReal
          ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f))

private lemma tentOp_coeFn {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ν) :
    (tentOp ν hε f : K → ℂ) =ᵐ[ν] tentEval ν ε f :=
  (memLp_tentEval hε f).coeFn_toLp

private lemma tentOp_isSymmetric {ε : ℝ} (hε : 0 < ε) :
    (tentOp ν hε).IsSymmetric := by
  intro f g
  change ⟪tentOp ν hε f, g⟫_ℂ = ⟪f, tentOp ν hε g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ x, ⟪(tentOp ν hε f) x, g x⟫_ℂ ∂ν =
      ∫ x, ∫ y, (tentKernel ε x y : ℂ) * ⟪f y, g x⟫_ℂ ∂ν ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [tentOp_coeFn hε f] with x hx
    rw [hx]
    dsimp [tentEval]
    change g x * (starRingEnd ℂ) (∫ y, (tentKernel ε x y : ℂ) * f y ∂ν) =
      ∫ y, (tentKernel ε x y : ℂ) * (g x * (starRingEnd ℂ) (f y)) ∂ν
    rw [← integral_conj, ← integral_const_mul]
    congr 1; ext y
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hR : ∫ y, ⟪f y, (tentOp ν hε g) y⟫_ℂ ∂ν =
      ∫ y, ∫ x, (tentKernel ε x y : ℂ) * ⟪f y, g x⟫_ℂ ∂ν ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [tentOp_coeFn hε g] with y hy
    rw [hy]
    dsimp [tentEval]
    change (∫ x, (tentKernel ε y x : ℂ) * g x ∂ν) * (starRingEnd ℂ) (f y) =
      ∫ x, (tentKernel ε x y : ℂ) * (g x * (starRingEnd ℂ) (f y)) ∂ν
    rw [← integral_mul_const]
    congr 1; ext x
    rw [tentKernel_symm ε y x]
    ring
  have hprod_int : Integrable (fun p : K × K => (tentKernel ε p.1 p.2 : ℂ) * ⟪f p.2, g p.1⟫_ℂ) (ν.prod ν) := by
    have hf1 : Integrable f ν := (Lp.memLp f).integrable one_le_two
    have hg1 : Integrable g ν := (Lp.memLp g).integrable one_le_two
    have hdom : Integrable (fun p : K × K => ‖g p.1‖ * ‖f p.2‖) (ν.prod ν) :=
      hg1.norm.mul_prod hf1.norm
    have hmeas : AEStronglyMeasurable (fun p : K × K => (tentKernel ε p.1 p.2 : ℂ) * ⟪f p.2, g p.1⟫_ℂ) (ν.prod ν) := by
      have hk_m : AEStronglyMeasurable (fun p : K × K => (tentKernel ε p.1 p.2 : ℂ)) (ν.prod ν) :=
        (Complex.continuous_ofReal.comp (continuous_tentKernel ε)).aestronglyMeasurable
      have hf_m : AEStronglyMeasurable (fun p : K × K => f p.2) (ν.prod ν) :=
        (Lp.aestronglyMeasurable f).comp_snd
      have hg_m : AEStronglyMeasurable (fun p : K × K => g p.1) (ν.prod ν) :=
        (Lp.aestronglyMeasurable g).comp_fst
      exact hk_m.mul (hf_m.inner hg_m)
    refine hdom.mono' hmeas ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentKernel_nonneg ε p.1 p.2),
      RCLike.inner_apply, norm_mul, RCLike.norm_conj]
    calc tentKernel ε p.1 p.2 * (‖g p.1‖ * ‖f p.2‖) ≤ 1 * (‖g p.1‖ * ‖f p.2‖) :=
          mul_le_mul_of_nonneg_right (tentKernel_le_one hε p.1 p.2) (by positivity)
      _ = ‖g p.1‖ * ‖f p.2‖ := one_mul _
  rw [hL, hR]
  exact MeasureTheory.integral_integral_swap (f := fun x y => (tentKernel ε x y : ℂ) * ⟪f y, g x⟫_ℂ) hprod_int

private lemma tentOp_comm_koopman {ε : ℝ} (hε : 0 < ε) (hR : Isometry R)
    (hR_mp : MeasurePreserving R ν ν) (f : Lp ℂ 2 ν) :
    tentOp ν hε (Lp.compMeasurePreserving R hR_mp f) =
      Lp.compMeasurePreserving R hR_mp (tentOp ν hε f) := by
  apply Lp.ext
  filter_upwards [tentOp_coeFn hε (Lp.compMeasurePreserving R hR_mp f),
    Lp.coeFn_compMeasurePreserving (tentOp ν hε f) hR_mp,
    hR_mp.quasiMeasurePreserving.ae (tentOp_coeFn hε f)] with x hx1 hx2 hx3
  rw [hx1, hx2, Function.comp_apply, hx3]
  change ∫ y, (tentKernel ε x y : ℂ) * (Lp.compMeasurePreserving R hR_mp f) y ∂ν =
      ∫ y, (tentKernel ε (R x) y : ℂ) * f y ∂ν
  have h1 : ∫ y, (tentKernel ε x y : ℂ) * (Lp.compMeasurePreserving R hR_mp f) y ∂ν =
      ∫ y, (tentKernel ε (R x) (R y) : ℂ) * f (R y) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f hR_mp] with y hy
    rw [hy, Function.comp_apply, tentKernel_isometry hR]
  rw [h1]
  have hmeas : AEStronglyMeasurable (fun z => (tentKernel ε (R x) z : ℂ) * f z) ν :=
    ((Complex.continuous_ofReal.comp ((continuous_tentKernel ε).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
  have hmeas' : AEStronglyMeasurable (fun z => (tentKernel ε (R x) z : ℂ) * f z) (ν.map R) := by
    rw [hR_mp.map_eq]; exact hmeas
  calc ∫ y, (tentKernel ε (R x) (R y) : ℂ) * f (R y) ∂ν
      = ∫ z, (tentKernel ε (R x) z : ℂ) * f z ∂(ν.map R) :=
        (integral_map hR_mp.measurable.aemeasurable hmeas').symm
    _ = ∫ z, (tentKernel ε (R x) z : ℂ) * f z ∂ν := by rw [hR_mp.map_eq]

/-- Finite-rank approximation proves `IsCompactOperator (tentOp ν hε)`. -/
private lemma tentOp_isCompact {ε : ℝ} (hε : 0 < ε) :
    IsCompactOperator (tentOp ν hε) := by
  -- For each `n : ℕ`, construct a finite-rank operator `P n` with `‖tentOp ν hε - P n‖ ≤ 1 / (n + 1)`.
  have hex_approx : ∀ n : ℕ, ∃ P : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      IsCompactOperator P ∧ ‖tentOp ν hε - P‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    let δ : ℝ := ε / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    rcases isCompact_univ.elim_finite_subcover (fun c : K => Metric.ball c δ)
      (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩) with
      ⟨t, ht_cov⟩
    let l : List K := t.toList
    -- Disjointify balls along `l`: `E i := ball (l[i]) δ \ ⋃_{j < i} ball (l[j]) δ`.
    let E : Fin l.length → Set K := fun i =>
      Metric.ball l[i] δ \ ⋃ (j : Fin l.length) (_ : j.1 < i.1), Metric.ball l[j] δ
    have hE_meas : ∀ i : Fin l.length, MeasurableSet (E i) := fun i =>
      Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet)))
    have hE_sub : ∀ i : Fin l.length, E i ⊆ Metric.ball l[i] δ := fun _ => Set.sdiff_subset
    have hE_disj : Pairwise (fun i j : Fin l.length => Disjoint (E i) (E j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
      · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
    have hE_cov : ∀ x : K, ∃ i : Fin l.length, x ∈ E i := by
      intro x
      have hx : ∃ i : Fin l.length, x ∈ Metric.ball l[i] δ := by
        have hmem := ht_cov (Set.mem_univ x)
        rcases Set.mem_iUnion₂.mp hmem with ⟨c, hct, hxc⟩
        have hcl : c ∈ l := Finset.mem_toList.mpr hct
        rcases List.mem_iff_getElem.mp hcl with ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, hxc⟩
      classical
      let k₀ := Nat.find (show ∃ k : ℕ, ∃ hk : k < l.length, x ∈ Metric.ball l[k] δ from
        let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩)
      have hk₀_spec := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < l.length, x ∈ Metric.ball l[k] δ from
        let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩)
      rcases hk₀_spec with ⟨hk₀_lt, hx_ball⟩
      refine ⟨⟨k₀, hk₀_lt⟩, hx_ball, fun hprev => ?_⟩
      rcases Set.mem_iUnion₂.mp hprev with ⟨j, hjlt, hxj⟩
      exact Nat.find_min (show ∃ k : ℕ, ∃ hk : k < l.length, x ∈ Metric.ball l[k] δ from
        let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩) hjlt ⟨j.2, hxj⟩
    -- Define rank-1 terms `S i f := tentEvalCLM ν hε l[i] f • indicatorConstLp 2 (hE_meas i) ... 1`.
    let ind : Fin l.length → Lp ℂ 2 ν := fun i =>
      indicatorConstLp 2 (hE_meas i) (measure_ne_top ν (E i)) (1 : ℂ)
    let S : Fin l.length → (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := fun i =>
      (ContinuousLinearMap.toSpanSingleton ℂ (ind i)).comp (tentEvalCLM ν hε l[i])
    let P : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := ∑ i : Fin l.length, S i
    have hP_comp : IsCompactOperator P := by
      have hmem : P ∈ compactOperator (RingHom.id ℂ) (Lp ℂ 2 ν) (Lp ℂ 2 ν) := by
        refine Submodule.sum_mem _ (fun i _ => ?_)
        change IsCompactOperator (S i)
        exact (isCompactOperator_of_locallyCompactSpace_dom (tentEvalCLM ν hε l[i])).clm_comp
          (ContinuousLinearMap.toSpanSingleton ℂ (ind i))
      exact hmem
    have hP_norm : ‖tentOp ν hε - P‖ ≤ 1 / ((n : ℝ) + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
      -- Compute `(P f) x` a.e. as `∑ i, (E i).indicator (fun _ => tentEval ν ε f l[i]) x`.
      have hP_ae : ∀ᵐ x ∂ν, (P f : K → ℂ) x =
          ∑ i : Fin l.length, (E i).indicator (fun _ => tentEval ν ε f l[i]) x := by
        have hsum_ae : (P f : K → ℂ) =ᵐ[ν] fun x => ∑ i : Fin l.length, (S i f : K → ℂ) x := by
          have hPf : P f = ∑ i : Fin l.length, S i f := by
            simp [P, ContinuousLinearMap.coe_sum', Finset.sum_apply]
          rw [hPf]
          have hfin : ∀ s : Finset (Fin l.length),
              ((∑ i ∈ s, S i f : Lp ℂ 2 ν) : K → ℂ) =ᵐ[ν] fun x => ∑ i ∈ s, (S i f : K → ℂ) x := by
            intro s
            classical
            induction s using Finset.induction with
            | empty =>
              filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
              simp [hx]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (S a f) (∑ i ∈ s, S i f), ih] with x hadd hih
              rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
          exact hfin Finset.univ
        have hterm_ae : ∀ i : Fin l.length,
            (S i f : K → ℂ) =ᵐ[ν] fun x => (E i).indicator (fun _ => tentEval ν ε f l[i]) x := by
          intro i
          have hSi : S i f = tentEval ν ε f l[i] • ind i := rfl
          rw [hSi]
          filter_upwards [Lp.coeFn_smul (tentEval ν ε f l[i]) (ind i),
            indicatorConstLp_coeFn (p := 2) (hs := hE_meas i) (hμs := measure_ne_top ν (E i)) (c := (1 : ℂ))] with x hx1 hx2
          rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
          by_cases hxi : x ∈ E i <;> simp [hxi]
        filter_upwards [hsum_ae, ae_all_iff.mpr hterm_ae] with x hxs hxt
        rw [hxs]
        exact Finset.sum_congr rfl (fun i _ => hxt i)
      -- Pointwise a.e. bound `‖((tentOp ν hε - P) f) x‖ ≤ (1 / (n + 1)) * ‖f‖`.
      have hpt_ae : ∀ᵐ x ∂ν, ‖((tentOp ν hε - P) f : K → ℂ) x‖ ≤ (1 / ((n : ℝ) + 1)) * ‖f‖ := by
        filter_upwards [Lp.coeFn_sub (tentOp ν hε f) (P f), tentOp_coeFn hε f, hP_ae] with x hsub htx hpx
        rw [ContinuousLinearMap.sub_apply, hsub, Pi.sub_apply, htx, hpx]
        rcases hE_cov x with ⟨i₀, hi₀⟩
        have hsum_eq : (∑ i : Fin l.length, (E i).indicator (fun _ => tentEval ν ε f l[i]) x) =
            tentEval ν ε f l[i₀] := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            have hnot : x ∉ E j := fun hxj => Set.disjoint_left.mp (hE_disj hji) hxj hi₀
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hsum_eq]
        have hdist : dist x l[i₀] < δ := Metric.mem_ball.mp (hE_sub i₀ hi₀)
        calc ‖tentEval ν ε f x - tentEval ν ε f l[i₀]‖
            ≤ (dist x l[i₀] / ε) * ‖f‖ := norm_tentEval_sub_le hε f x l[i₀]
          _ ≤ (δ / ε) * ‖f‖ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist.le hε.le) (norm_nonneg f)
          _ = (1 / ((n : ℝ) + 1)) * ‖f‖ := by
              dsimp [δ]; field_simp [hε.ne', (show ((n : ℝ) + 1) ≠ 0 by positivity)]
      have h1 : eLpNorm ((tentOp ν hε - P) f) 2 ν ≤
          (ν Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ‖f‖) :=
        eLpNorm_le_of_ae_bound hpt_ae
      rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
      rw [Lp.norm_def]
      calc (eLpNorm ((tentOp ν hε - P) f) 2 ν).toReal
          ≤ (ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ‖f‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = (1 / ((n : ℝ) + 1)) * ‖f‖ := ENNReal.toReal_ofReal (by positivity)
    exact ⟨P, hP_comp, hP_norm⟩
  choose P hP_comp hP_norm using hex_approx
  have hP_tend : Tendsto P atTop (𝓝 (tentOp ν hε)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hupper
    rw [norm_sub_rev]
    exact hP_norm n
  exact isCompactOperator_of_tendsto hP_tend (Eventually.of_forall hP_comp)

/-- Every nonempty open ball in `K` has positive `ν`-measure when `R` is minimal and `ν` is a probability measure. -/
private lemma measure_ball_pos_of_minimal (hR : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (hR_min : ∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) (x : K) {r : ℝ} (hr : 0 < r) :
    0 < ν (Metric.ball x r) := by
  by_contra hzero
  simp only [not_lt, nonpos_iff_eq_zero] at hzero
  -- Every point `y : K` has some `n` with `R^[n] y ∈ ball x (r/2)`, so `ball y (r/2)` has measure 0.
  have hall : ∀ y : K, ν (Metric.ball y (r / 2)) = 0 := by
    intro y
    rcases Metric.denseRange_iff.mp (hR_min y) x (r / 2) (half_pos hr) with ⟨n, hn⟩
    rw [dist_comm] at hn
    have hsub : Metric.ball (R^[n] y) (r / 2) ⊆ Metric.ball x r := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢
      calc dist z x ≤ dist z (R^[n] y) + dist (R^[n] y) x := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hz hn
        _ = r := add_halves r
    have h1 : ν (Metric.ball (R^[n] y) (r / 2)) = ν (Metric.ball y (r / 2)) :=
      measure_ball_iterate_eq hR hR_mp n y (r / 2)
    rw [← h1]
    exact measure_mono_null hsub hzero
  rcases isCompact_univ.elim_finite_subcover (fun y : K => Metric.ball y (r / 2))
    (fun _ => Metric.isOpen_ball) (fun y _ => Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hr)⟩) with
    ⟨t, ht⟩
  have h1 : ν Set.univ = 0 := by
    refine measure_mono_null ht ?_
    exact (measure_biUnion_null_iff t.countable_toSet).mpr (fun y _ => hall y)
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- Constant kernel mass `c_ε = ∫ k_ε(x, y) dν(y) > 0`, independent of `x` by minimality of `R`. -/
private lemma tentKernel_integral_const (hR : Isometry R) (hR_mp : MeasurePreserving R ν ν)
    (hR_min : ∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, ∫ y, tentKernel ε x y ∂ν = c := by
  have hK_ne : Nonempty K := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ν Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    rw [measure_univ] at this
    exact one_ne_zero this
  rcases hK_ne with ⟨x₀⟩
  let mass : K → ℝ := fun x => ∫ y, tentKernel ε x y ∂ν
  have hmass_cont : Continuous mass := by
    have hk_int : ∀ z : K, Integrable (fun y => tentKernel ε z y) ν := fun z =>
      ((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [Metric.continuous_iff]
    intro x η hη
    refine ⟨ε * η, by positivity, fun x' hx' => ?_⟩
    rw [Real.dist_eq]
    have hsub : mass x' - mass x = ∫ y, (tentKernel ε x' y - tentKernel ε x y) ∂ν := by
      dsimp [mass]
      rw [← integral_sub (hk_int x') (hk_int x)]
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖∫ y, (tentKernel ε x' y - tentKernel ε x y) ∂ν‖
        ≤ ∫ y, ‖tentKernel ε x' y - tentKernel ε x y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, dist x' x / ε ∂ν := by
          refine integral_mono ?_ (integrable_const _) (fun y => ?_)
          · exact (((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)).sub
              ((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id))).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · rw [Real.norm_eq_abs]; exact tentKernel_lipschitz hε x' x y
      _ = dist x' x / ε := by simp [integral_const, measure_univ]
      _ < (ε * η) / ε := div_lt_div_of_pos_right hx' hε
      _ = η := mul_div_cancel_left₀ η hε.ne'
  have hmass_inv : ∀ x : K, mass (R x) = mass x := fun x => by
    dsimp [mass]
    have hcont : Continuous (fun z : K => tentKernel ε (R x) z) :=
      (continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)
    calc ∫ y, tentKernel ε (R x) y ∂ν
        = ∫ z, tentKernel ε (R x) z ∂(ν.map R) := by rw [hR_mp.map_eq]
      _ = ∫ y, tentKernel ε (R x) (R y) ∂ν :=
          integral_map hR_mp.measurable.aemeasurable hcont.aestronglyMeasurable
      _ = ∫ y, tentKernel ε x y ∂ν := by simp_rw [tentKernel_isometry hR]
  have hmass_iter : ∀ n : ℕ, mass (R^[n] x₀) = mass x₀ := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hmass_inv, ih]
  have hmass_const : ∀ x : K, mass x = mass x₀ := by
    intro x
    have hdense := hR_min x₀
    have hclosed : IsClosed {z : K | mass z = mass x₀} := isClosed_eq hmass_cont continuous_const
    have hsub : Set.range (fun n : ℕ => R^[n] x₀) ⊆ {z : K | mass z = mass x₀} := by
      rintro _ ⟨n, rfl⟩; exact hmass_iter n
    have huniv : Set.univ ⊆ {z : K | mass z = mass x₀} := by
      rw [← hdense.closure_eq]
      exact closure_minimal hsub hclosed
    exact huniv (Set.mem_univ x)
  have hmass_pos : 0 < mass x₀ := by
    have hball_pos : 0 < ν (Metric.ball x₀ (ε / 2)) :=
      measure_ball_pos_of_minimal hR hR_mp hR_min x₀ (half_pos hε)
    have hint_k : Integrable (fun y => tentKernel ε x₀ y) ν :=
      ((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ y in Metric.ball x₀ (ε / 2), (1 / 2 : ℝ) ∂ν ≤
        ∫ y in Metric.ball x₀ (ε / 2), tentKernel ε x₀ y ∂ν := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hint_k.integrableOn
        Metric.isOpen_ball.measurableSet (fun y hy => ?_)
      dsimp [tentKernel]
      refine le_trans ?_ (le_max_right _ _)
      have hdist : dist x₀ y < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      have hdiv : dist x₀ y / ε ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hε two_pos]; linarith
      linarith
    have h2 : ∫ y in Metric.ball x₀ (ε / 2), tentKernel ε x₀ y ∂ν ≤ mass x₀ :=
      setIntegral_le_integral hint_k (Eventually.of_forall (tentKernel_nonneg ε x₀))
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
    have hr_pos : 0 < (ν (Metric.ball x₀ (ε / 2))).toReal :=
      ENNReal.toReal_pos hball_pos.ne' (measure_ne_top ν _)
    linarith [mul_pos hr_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  exact ⟨mass x₀, hmass_pos, hmass_const⟩

/-- Pure discrete spectrum for a minimal surjective measure-preserving isometry on a compact metric space. -/
private lemma hasDiscreteSpectrum_compact (hR : Isometry R) (hR_surj : Function.Surjective R)
    (hR_mp : MeasurePreserving R ν ν) (hR_min : ∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) :
    OMA.S_mo_121036.HasDiscreteSpectrum hR_mp := by
  let U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ R hR_mp
  -- `R` is an isometric bijection, so `U` is a surjective linear isometry (unitary).
  let eR : K ≃ K := Equiv.ofBijective R ⟨hR.injective, hR_surj⟩
  have hRinv_cont : Continuous eR.symm := by
    have h1 : Isometry eR.symm := by
      refine Isometry.of_dist_eq (fun x y => ?_)
      have h := hR.dist_eq (eR.symm x) (eR.symm y)
      rw [show R (eR.symm x) = x from eR.apply_symm_apply x,
          show R (eR.symm y) = y from eR.apply_symm_apply y] at h
      exact h.symm
    exact h1.continuous
  have hRinv_mp : MeasurePreserving eR.symm ν ν := by
    refine ⟨hRinv_cont.measurable, ?_⟩
    have hcomp : ν.map R = ν := hR_mp.map_eq
    calc ν.map eR.symm = (ν.map R).map eR.symm := by rw [hcomp]
      _ = ν.map (eR.symm ∘ R) := Measure.map_map hRinv_cont.measurable hR.continuous.measurable
      _ = ν.map id := by congr 1; ext x; exact eR.symm_apply_apply x
      _ = ν := Measure.map_id
  let Uinv : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ eR.symm hRinv_mp
  have hU_left : ∀ f : Lp ℂ 2 ν, Uinv (U f) = f := fun f => by
    change Lp.compMeasurePreserving eR.symm hRinv_mp (Lp.compMeasurePreserving R hR_mp f) = f
    rw [← Lp.compMeasurePreserving_comp_apply f hR_mp hRinv_mp]
    have heq : R ∘ eR.symm = id := funext (fun x => eR.apply_symm_apply x)
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hR_mp.comp hRinv_mp)] with x hx
    rw [hx, heq]; rfl
  have hU_right : ∀ f : Lp ℂ 2 ν, U (Uinv f) = f := fun f => by
    change Lp.compMeasurePreserving R hR_mp (Lp.compMeasurePreserving eR.symm hRinv_mp f) = f
    rw [← Lp.compMeasurePreserving_comp_apply f hRinv_mp hR_mp]
    have heq : eR.symm ∘ R = id := funext (fun x => eR.symm_apply_apply x)
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hRinv_mp.comp hR_mp)] with x hx
    rw [hx, heq]; rfl
  -- Define the closed span `W` of `U`-eigenfunctions.
  let EigSet : Set (Lp ℂ 2 ν) :=
    {f : Lp ℂ 2 ν | ∃ lam : ℂ, Lp.compMeasurePreserving R hR_mp f = lam • f}
  let W : Submodule ℂ (Lp ℂ 2 ν) := (Submodule.span ℂ EigSet).topologicalClosure
  change W = ⊤
  haveI : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff (K := W)]
  rw [Submodule.eq_bot_iff]
  intro f hf_orth
  -- Step 1: Every nonzero eigenspace `E_λ(A_ε)` is contained in `W`.
  have heig_sub_W : ∀ {ε : ℝ} (hε : 0 < ε) (lam : ℂ), lam ≠ 0 →
      Module.End.eigenspace (tentOp ν hε : Module.End ℂ (Lp ℂ 2 ν)) lam ≤ W := by
    intro ε hε lam hlam
    let A := tentOp ν hε
    let E : Submodule ℂ (Lp ℂ 2 ν) := Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 ν)) lam
    haveI : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace (tentOp_isCompact hε) lam hlam
    -- `E` is `U`-invariant and `Uinv`-invariant.
    have hE_U : ∀ v ∈ E, U v ∈ E := fun v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change A v = lam • v at hv
      change tentOp ν hε (Lp.compMeasurePreserving R hR_mp v) = lam • Lp.compMeasurePreserving R hR_mp v
      rw [tentOp_comm_koopman hε hR hR_mp v]
      have hlin := (Lp.compMeasurePreservingₗ ℂ R hR_mp).map_smul lam v
      change Lp.compMeasurePreserving R hR_mp (A v) = _
      rw [hv]
      exact hlin
    have hE_Uinv : ∀ v ∈ E, Uinv v ∈ E := fun v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change A v = lam • v at hv
      have h1 : U (A (Uinv v)) = U (lam • Uinv v) := by
        change Lp.compMeasurePreserving R hR_mp (tentOp ν hε (Uinv v)) = _
        rw [← tentOp_comm_koopman hε hR hR_mp (Uinv v),
          show Lp.compMeasurePreserving R hR_mp (Uinv v) = U (Uinv v) from rfl, hU_right v]
        rw [map_smul, hU_right v]
        exact hv
      exact U.injective h1
    -- `W` is `U`-invariant and `Uinv`-invariant.
    have hEig_U : ∀ v ∈ EigSet, U v ∈ EigSet := by
      rintro v ⟨c, hc⟩
      refine ⟨c, ?_⟩
      change U (U v) = c • U v
      calc U (U v) = U (c • v) := congr_arg U hc
        _ = c • U v := U.map_smul c v
    have hEig_Uinv : ∀ v ∈ EigSet, Uinv v ∈ EigSet := by
      rintro v ⟨c, hc⟩
      refine ⟨c, ?_⟩
      change U (Uinv v) = c • Uinv v
      calc U (Uinv v) = v := hU_right v
        _ = Uinv (U v) := (hU_left v).symm
        _ = Uinv (c • v) := congr_arg Uinv hc
        _ = c • Uinv v := Uinv.map_smul c v
    have hW_U : ∀ v ∈ W, U v ∈ W := by
      intro v hv
      have hsub : Submodule.span ℂ EigSet ≤ W.comap U.toLinearMap := by
        rw [Submodule.span_le]
        intro w hw
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hEig_U w hw))
      have hcl : W ≤ W.comap U.toLinearMap := by
        have hclosed : IsClosed ((W.comap U.toLinearMap : Submodule ℂ (Lp ℂ 2 ν)) : Set (Lp ℂ 2 ν)) :=
          (Submodule.isClosed_topologicalClosure _).preimage U.continuous
        exact Submodule.topologicalClosure_minimal (Submodule.span ℂ EigSet) hsub hclosed
      exact hcl hv
    have hW_Uinv : ∀ v ∈ W, Uinv v ∈ W := by
      intro v hv
      have hsub : Submodule.span ℂ EigSet ≤ W.comap Uinv.toLinearMap := by
        rw [Submodule.span_le]
        intro w hw
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hEig_Uinv w hw))
      have hcl : W ≤ W.comap Uinv.toLinearMap := by
        have hclosed : IsClosed ((W.comap Uinv.toLinearMap : Submodule ℂ (Lp ℂ 2 ν)) : Set (Lp ℂ 2 ν)) :=
          (Submodule.isClosed_topologicalClosure _).preimage Uinv.continuous
        exact Submodule.topologicalClosure_minimal (Submodule.span ℂ EigSet) hsub hclosed
      exact hcl hv
    -- Inside the finite-dimensional inner product space `E`, consider `K_E := E ∩ W` (as a submodule of `E`)
    -- and its orthogonal complement `M := K_Eᗮ` inside `E`.
    let KE : Submodule ℂ E := W.comap E.subtype
    let M : Submodule ℂ E := KEᗮ
    -- `M` is `U`-invariant: if `v ∈ M` and `w ∈ KE`, then `⟪U v, w⟫ = ⟪v, Uinv w⟫ = 0`.
    have hM_U : ∀ v : M, U v.1.1 ∈ E ∧ (⟨U v.1.1, hE_U v.1.1 v.1.2⟩ : E) ∈ M := by
      intro v
      refine ⟨hE_U v.1.1 v.1.2, ?_⟩
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw' : (⟨Uinv w.1, hE_Uinv w.1 w.2⟩ : E) ∈ KE := hW_Uinv w.1 hw
      have hv2 := v.2
      rw [Submodule.mem_orthogonal] at hv2
      have horth := hv2 ⟨Uinv w.1, hE_Uinv w.1 w.2⟩ hw'
      change ⟪w.1, U v.1.1⟫_ℂ = 0
      calc ⟪w.1, U v.1.1⟫_ℂ = ⟪U (Uinv w.1), U v.1.1⟫_ℂ := by rw [hU_right w.1]
        _ = ⟪Uinv w.1, v.1.1⟫_ℂ := U.inner_map_map _ _
        _ = 0 := horth
    -- Show `M = ⊥` using `Module.End.exists_eigenvalue` on `M`.
    have hM_bot : M = ⊥ := by
      by_contra hM_ne
      haveI : Nontrivial M := (Submodule.nontrivial_iff_ne_bot).mpr hM_ne
      let UM : Module.End ℂ M :=
        { toFun := fun v => ⟨⟨U v.1.1, (hM_U v).1⟩, (hM_U v).2⟩
          map_add' := fun a b => by apply Subtype.ext; apply Subtype.ext; exact U.map_add a.1.1 b.1.1
          map_smul' := fun c a => by apply Subtype.ext; apply Subtype.ext; exact U.map_smul c a.1.1 }
      rcases Module.End.exists_eigenvalue UM with ⟨c, hc⟩
      rcases hc.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
      have hv_in_Eig : v.1.1 ∈ EigSet := by
        refine ⟨c, ?_⟩
        have h1 : UM v = c • v := Module.End.mem_eigenspace_iff.mp hv_eig
        exact congr_arg (fun z : M => z.1.1) h1
      have hv_in_KE : v.1 ∈ KE := Submodule.le_topologicalClosure _ (Submodule.subset_span hv_in_Eig)
      have hv_zero : v.1 = 0 := by
        have hv2 := v.2
        rw [Submodule.mem_orthogonal] at hv2
        exact inner_self_eq_zero.mp (hv2 v.1 hv_in_KE)
      exact hv_ne (Subtype.ext hv_zero)
    -- Since `KE` is finite-dimensional (hence complete), `KEᗮ = ⊥` implies `KE = ⊤`, so `E ≤ W`.
    have hKE_top : KE = ⊤ :=
      (Submodule.orthogonal_eq_bot_iff (K := KE)).mp hM_bot
    intro v hv
    have hmem : (⟨v, hv⟩ : E) ∈ KE := by rw [hKE_top]; trivial
    exact hmem
  -- Step 2: For every `ε > 0`, `tentOp ν hε f = 0`.
  have hAf_zero : ∀ ε : ℝ, (hε : 0 < ε) → tentOp ν hε f = 0 := by
    intro ε hε
    let A := tentOp ν hε
    have horth_all : A f ∈ (⨆ lam : ℂ, Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 ν)) lam)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      -- Show `∀ v ∈ ⨆ lam, eigenspace A lam, ⟪v, A f⟫ = 0`.
      have hle : (⨆ lam : ℂ, Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 ν)) lam) ≤
          (Submodule.span ℂ {A f})ᗮ := by
        rw [iSup_le_iff]
        intro lam v hv
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        rw [inner_smul_left]
        have hv_eq : A v = lam • v := Module.End.mem_eigenspace_iff.mp hv
        have hsymm : ⟪A f, v⟫_ℂ = ⟪f, A v⟫_ℂ := tentOp_isSymmetric hε f v
        rw [hsymm, hv_eq, inner_smul_right]
        by_cases hlam : lam = 0
        · simp [hlam]
        · have hvW : v ∈ W := heig_sub_W hε lam hlam hv
          have hf_o := hf_orth
          rw [Submodule.mem_orthogonal] at hf_o
          have hfv : ⟪v, f⟫_ℂ = 0 := hf_o v hvW
          have hfv' : ⟪f, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hfv, map_zero]
          simp [hfv']
      have h1 := hle hu
      rw [Submodule.mem_orthogonal] at h1
      have h2 := h1 (A f) (Submodule.subset_span rfl)
      rw [← inner_conj_symm, h2, map_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (tentOp_isCompact hε)
      (tentOp_isSymmetric hε)] at horth_all
    simpa [Submodule.mem_bot] using horth_all
  -- Step 3: For every continuous `g : C(K, ℂ)`, `⟪f, toLp g⟫ = 0`.
  have horth_cont : ∀ g : C(K, ℂ), ⟪f, ContinuousMap.toLp 2 ν ℂ g⟫_ℂ = 0 := by
    intro g
    let gLp : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ g
    have hg_coe : (gLp : K → ℂ) =ᵐ[ν] g := ContinuousMap.coeFn_toLp ν g
    -- For every `ε > 0`, `c_ε⁻¹ • A_ε gLp` is orthogonal to `f`, and converges to `gLp` as `ε → 0`.
    have hzero_eps : ∀ ε : ℝ, (hε : 0 < ε) → ⟪f, tentOp ν hε gLp⟫_ℂ = 0 := by
      intro ε hε
      have hsymm : ⟪tentOp ν hε f, gLp⟫_ℂ = ⟪f, tentOp ν hε gLp⟫_ℂ := tentOp_isSymmetric hε f gLp
      rw [← hsymm, hAf_zero ε hε, inner_zero_left]
    -- Show `‖c_ε⁻¹ • A_ε gLp - gLp‖ → 0` as `ε → 0+`, hence `‖⟪f, gLp⟫‖ ≤ η` for every `η > 0`.
    have hnorm_le : ∀ η : ℝ, 0 < η → ‖⟪f, gLp⟫_ℂ‖ ≤ η := by
      intro η hη
      by_cases hf0 : ‖f‖ = 0
      · rw [norm_eq_zero.mp hf0, inner_zero_left, norm_zero]; exact hη.le
      have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hunif_g : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
      rcases Metric.uniformContinuous_iff.mp hunif_g (η / ‖f‖) (div_pos hη hf_pos) with ⟨ε, hε, hδg⟩
      rcases tentKernel_integral_const hR hR_mp hR_min hε with ⟨c, hc_pos, hc_eq⟩
      let hLp : Lp ℂ 2 ν := ((c : ℂ)⁻¹) • tentOp ν hε gLp
      have horth_h : ⟪f, hLp⟫_ℂ = 0 := by
        dsimp [hLp]; rw [inner_smul_right, hzero_eps ε hε, mul_zero]
      -- Bound `‖hLp - gLp‖ ≤ η / ‖f‖`.
      have hdiff_pt : ∀ᵐ x ∂ν, ‖((hLp - gLp : Lp ℂ 2 ν) : K → ℂ) x‖ ≤ η / ‖f‖ := by
        filter_upwards [Lp.coeFn_sub hLp gLp, Lp.coeFn_smul ((c : ℂ)⁻¹) (tentOp ν hε gLp),
          tentOp_coeFn hε gLp, hg_coe] with x hsub hsm htx hgx
        rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, htx, hgx, smul_eq_mul]
        dsimp [tentEval]
        have htg : ∫ y, (tentKernel ε x y : ℂ) * gLp y ∂ν = ∫ y, (tentKernel ε x y : ℂ) * g y ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hg_coe] with y hy; rw [hy]
        rw [htg]
        have hconst_g : g x = (c : ℂ)⁻¹ * ∫ y, (tentKernel ε x y : ℂ) * g x ∂ν := by
          rw [integral_mul_const]
          have hreal : ∫ y, (tentKernel ε x y : ℂ) ∂ν = (c : ℂ) := by
            have hk_int : Integrable (fun y => tentKernel ε x y) ν :=
              ((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            have h1 := Complex.ofRealCLM.integral_comp_comm hk_int
            simpa [hc_eq x] using h1
          rw [hreal, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_mul]
        have hrew : (c : ℂ)⁻¹ * (∫ y, (tentKernel ε x y : ℂ) * g y ∂ν) - g x =
            (c : ℂ)⁻¹ * ∫ y, (tentKernel ε x y : ℂ) * (g y - g x) ∂ν := by
          conv_lhs => rw [hconst_g]
          rw [← mul_sub]
          congr 1
          have hi1 : Integrable (fun y => (tentKernel ε x y : ℂ) * g y) ν :=
            ((Complex.continuous_ofReal.comp ((continuous_tentKernel ε).comp
              (continuous_const.prodMk continuous_id))).mul g.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun y => (tentKernel ε x y : ℂ) * g x) ν :=
            ((Complex.continuous_ofReal.comp ((continuous_tentKernel ε).comp
              (continuous_const.prodMk continuous_id))).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hi1 hi2]
          congr 1; ext y; ring
        rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
        have hbound_int : ‖∫ y, (tentKernel ε x y : ℂ) * (g y - g x) ∂ν‖ ≤ c * (η / ‖f‖) := by
          have hint_n : Integrable (fun y => ‖(tentKernel ε x y : ℂ) * (g y - g x)‖) ν :=
            (((Complex.continuous_ofReal.comp ((continuous_tentKernel ε).comp
              (continuous_const.prodMk continuous_id))).mul (g.continuous.sub continuous_const)).norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint_r : Integrable (fun y => tentKernel ε x y * (η / ‖f‖)) ν :=
            (((continuous_tentKernel ε).comp (continuous_const.prodMk continuous_id)).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          calc ‖∫ y, (tentKernel ε x y : ℂ) * (g y - g x) ∂ν‖
              ≤ ∫ y, ‖(tentKernel ε x y : ℂ) * (g y - g x)‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ y, tentKernel ε x y * (η / ‖f‖) ∂ν := by
                refine integral_mono hint_n hint_r (fun y => ?_)
                by_cases hlt : dist y x < ε
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentKernel_nonneg ε x y)]
                  have hgd : ‖g y - g x‖ < η / ‖f‖ := by simpa [dist_eq_norm] using hδg hlt
                  exact mul_le_mul_of_nonneg_left hgd.le (tentKernel_nonneg ε x y)
                · push Not at hlt
                  rw [dist_comm] at hlt
                  rw [tentKernel_eq_zero_of_ge hε hlt]
                  simp
            _ = (∫ y, tentKernel ε x y ∂ν) * (η / ‖f‖) := integral_mul_const _ _
            _ = c * (η / ‖f‖) := by rw [hc_eq x]
        calc c⁻¹ * ‖∫ y, (tentKernel ε x y : ℂ) * (g y - g x) ∂ν‖
            ≤ c⁻¹ * (c * (η / ‖f‖)) := mul_le_mul_of_nonneg_left hbound_int (inv_pos.mpr hc_pos).le
          _ = η / ‖f‖ := by field_simp [hc_pos.ne']
      have hLp_norm : ‖hLp - gLp‖ ≤ η / ‖f‖ := by
        have h1 : eLpNorm (hLp - gLp) 2 ν ≤ (ν Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (η / ‖f‖) :=
          eLpNorm_le_of_ae_bound hdiff_pt
        rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
        rw [Lp.norm_def]
        calc (eLpNorm (hLp - gLp) 2 ν).toReal ≤ (ENNReal.ofReal (η / ‖f‖)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          _ = η / ‖f‖ := ENNReal.toReal_ofReal (by positivity)
      have heq_in : ⟪f, gLp⟫_ℂ = ⟪f, gLp - hLp⟫_ℂ := by rw [inner_sub_right, horth_h, sub_zero]
      rw [heq_in]
      calc ‖⟪f, gLp - hLp⟫_ℂ‖ ≤ ‖f‖ * ‖gLp - hLp‖ := norm_inner_le_norm f (gLp - hLp)
        _ = ‖f‖ * ‖hLp - gLp‖ := by rw [norm_sub_rev]
        _ ≤ ‖f‖ * (η / ‖f‖) := mul_le_mul_of_nonneg_left hLp_norm (norm_nonneg f)
        _ = η := mul_div_cancel₀ η hf_pos.ne'
    exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add (fun η hη => by
      simpa using hnorm_le η hη)) (norm_nonneg _))
  -- Step 4: By density of `ContinuousMap.toLp 2 ν ℂ` in `Lp ℂ 2 ν`, `⟪f, f⟫ = 0`, so `f = 0`.
  have hdense : DenseRange (ContinuousMap.toLp 2 ν ℂ : C(K, ℂ) →L[ℂ] Lp ℂ 2 ν) :=
    ContinuousMap.toLp_denseRange (α := K) (E := ℂ) (p := 2) (μ := ν) (𝕜 := ℂ) (by norm_num)
  have hclosed : IsClosed {h : Lp ℂ 2 ν | ⟪f, h⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have huniv : Set.univ ⊆ {h : Lp ℂ 2 ν | ⟪f, h⟫_ℂ = 0} := by
    rw [← hdense.closure_eq]
    refine closure_minimal ?_ hclosed
    rintro _ ⟨g, rfl⟩
    exact horth_cont g
  exact inner_self_eq_zero.mp (huniv (Set.mem_univ f))

end CompactDiscreteSpectrum

-- ============================================================================
-- Section 4: Assemble the main theorem `OMA.S_mo_121036.main`
-- ============================================================================

open Classical in
private lemma main_proof : type_of% @OMA.S_mo_121036.main := by
  intro X _ _ _ _ μ _ T hT hErg
  let S : Set X := suppSet μ
  have hS_closed : IsClosed S := isClosed_suppSet
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hS_compl : μ Sᶜ = 0 := measure_compl_suppSet
  have hS_ne : S.Nonempty := nonempty_suppSet
  have hS_maps : Set.MapsTo T S S := mapsTo_suppSet hT hErg.toMeasurePreserving
  have hS_tb : TotallyBounded S := totallyBounded_suppSet hT hErg
  -- Build the compact completion `K = closure ((↑) '' S) ⊆ UniformSpace.Completion X`.
  let ι : X → UniformSpace.Completion X := (↑)
  have hι_iso : Isometry ι := UniformSpace.Completion.coe_isometry
  let K0 : Set (UniformSpace.Completion X) := closure (ι '' S)
  have hK0_comp : IsCompact K0 := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, isClosed_closure.isComplete⟩
    exact (hS_tb.image hι_iso.uniformContinuous).closure
  let K : Type := K0
  letI : MetricSpace K := inferInstance
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK0_comp
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  -- Define `R : K → K` as the restriction of `Completion.map T` to `K0`.
  let That : UniformSpace.Completion X → UniformSpace.Completion X := UniformSpace.Completion.map T
  have hThat_iso : Isometry That := hT.completion_map
  have hThat_maps : Set.MapsTo That K0 K0 := by
    have h1 : That '' (ι '' S) ⊆ ι '' S := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨T x, hS_maps hx, ?_⟩
      exact (UniformSpace.Completion.map_coe hT.uniformContinuous x).symm
    have h2 : That '' K0 ⊆ closure (That '' (ι '' S)) :=
      image_closure_subset_closure_image hThat_iso.continuous
    intro z hz
    exact closure_mono h1 (h2 ⟨z, hz, rfl⟩)
  let R : K → K := fun z => ⟨That z.1, hThat_maps z.2⟩
  have hR_iso : Isometry R := Isometry.of_dist_eq (fun z w => hThat_iso.dist_eq z.1 w.1)
  have hR_coe : ∀ x (hx : x ∈ S),
      R ⟨ι x, subset_closure ⟨x, hx, rfl⟩⟩ = ⟨ι (T x), subset_closure ⟨T x, hS_maps hx, rfl⟩⟩ := by
    intro x hx
    apply Subtype.ext
    exact UniformSpace.Completion.map_coe hT.uniformContinuous x
  have hR_iter_coe : ∀ (n : ℕ) (x : X) (hx : x ∈ S),
      (R^[n] ⟨ι x, subset_closure ⟨x, hx, rfl⟩⟩).1 = ι (T^[n] x) := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change That (R^[k] ⟨ι x, subset_closure ⟨x, hx, rfl⟩⟩).1 = ι (T (T^[k] x))
      rw [ih x hx]
      exact UniformSpace.Completion.map_coe hT.uniformContinuous (T^[k] x)
  -- Minimality of `R`: every orbit `{R^[n] y}` is dense in `K`.
  have hR_min : ∀ y : K, DenseRange (fun n : ℕ => R^[n] y) := by
    intro y
    rw [Metric.denseRange_iff]
    intro w r hr
    have hy_mem : y.1 ∈ closure (ι '' S) := y.2
    have hw_mem : w.1 ∈ closure (ι '' S) := w.2
    rcases Metric.mem_closure_iff.mp hy_mem (r / 3) (by linarith) with ⟨_, ⟨x₀, hx₀, rfl⟩, hdy⟩
    rcases Metric.mem_closure_iff.mp hw_mem (r / 3) (by linarith) with ⟨_, ⟨z₀, hz₀, rfl⟩, hdw⟩
    rcases orbit_dense_in_suppSet hT hErg hx₀ hz₀ (show 0 < r / 3 by linarith) with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    let ky : K := ⟨ι x₀, subset_closure ⟨x₀, hx₀, rfl⟩⟩
    let kw : K := ⟨ι z₀, subset_closure ⟨z₀, hz₀, rfl⟩⟩
    have h1 : dist w (R^[n] y) ≤ dist w kw + dist kw (R^[n] ky) + dist (R^[n] ky) (R^[n] y) :=
      dist_triangle4 w kw (R^[n] ky) (R^[n] y)
    have h2 : dist w kw < r / 3 := hdw
    have h3 : dist kw (R^[n] ky) < r / 3 := by
      change dist (ι z₀) (R^[n] ky).1 < r / 3
      rw [hR_iter_coe n x₀ hx₀, hι_iso.dist_eq, dist_comm]
      exact hn
    have h4 : dist (R^[n] ky) (R^[n] y) < r / 3 := by
      have hR_iter : ∀ m : ℕ, Isometry R^[m] := fun m => by
        induction m with
        | zero => exact isometry_id
        | succ k ih => rw [Function.iterate_succ']; exact hR_iso.comp ih
      rw [(hR_iter n).dist_eq]
      change dist (ι x₀) y.1 < r / 3
      rwa [dist_comm]
    linarith
  -- Surjectivity of `R`: `range R` is compact (hence closed) and dense.
  have hR_surj : Function.Surjective R := by
    rcases hS_ne with ⟨x₀, hx₀⟩
    let k₀ : K := ⟨ι x₀, subset_closure ⟨x₀, hx₀, rfl⟩⟩
    have hclosed : IsClosed (Set.range R) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hR_iso.continuous).isClosed
    have hsub : Set.range (fun n : ℕ => R^[n] (R k₀)) ⊆ Set.range R := by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact ⟨R^[n] k₀, rfl⟩
    have hrange_eq : Set.range R = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      have huniv : Set.univ ⊆ Set.range R := by
        rw [← (hR_min (R k₀)).closure_eq]
        exact closure_minimal hsub hclosed
      exact fun z => huniv (Set.mem_univ z)
    exact Set.range_eq_univ.mp hrange_eq
  -- Define `π : X → K` agreeing with `x ↦ ⟨ι x, ...⟩` on `S`, and `ν := μ.map π`.
  rcases hS_ne with ⟨x₀, hx₀⟩
  let k₀ : K := ⟨ι x₀, subset_closure ⟨x₀, hx₀, rfl⟩⟩
  let π : X → K := fun x => if hx : x ∈ S then ⟨ι x, subset_closure ⟨x, hx, rfl⟩⟩ else k₀
  have hπ_meas : Measurable π := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap π (MeasurableSpace.generateFrom {U : Set K | IsOpen U}) ≤ _
    rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le (fun s hs => ?_)
    rcases hs with ⟨U, hUopen, rfl⟩
    rcases isOpen_induced_iff.mp hUopen with ⟨V, hVopen, rfl⟩
    have heq : π ⁻¹' (Subtype.val ⁻¹' V) = (S ∩ ι ⁻¹' V) ∪ (if k₀.1 ∈ V then Sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ S
      · simp [π, hx]
      · by_cases hk : k₀.1 ∈ V <;> simp [π, hx, hk]
    rw [heq]
    refine (hS_meas.inter (hVopen.preimage hι_iso.continuous).measurableSet).union ?_
    split_ifs
    · exact hS_meas.compl
    · exact MeasurableSet.empty
  let ν : Measure K := μ.map π
  have hπ_mp : MeasurePreserving π μ ν := ⟨hπ_meas, rfl⟩
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hπ_meas.aemeasurable
  have hπ_inj : Set.InjOn π S := by
    intro x hx y hy hxy
    simp only [π, dif_pos hx, dif_pos hy] at hxy
    exact hι_iso.injective (congr_arg Subtype.val hxy)
  have hπ_eqv : ∀ x ∈ S, π (T x) = R (π x) := by
    intro x hx
    simp only [π, dif_pos hx, dif_pos (hS_maps hx)]
    exact (hR_coe x hx).symm
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff]; exact hS_compl
  have hR_mp : MeasurePreserving R ν ν := by
    refine ⟨hR_iso.continuous.measurable, ?_⟩
    dsimp [ν]
    rw [Measure.map_map hR_iso.continuous.measurable hπ_meas]
    have hae : R ∘ π =ᵐ[μ] π ∘ T := by
      filter_upwards [hS_ae] with x hx
      exact (hπ_eqv x hx).symm
    rw [Measure.map_congr hae, ← Measure.map_map hπ_meas hT.continuous.measurable,
      hErg.toMeasurePreserving.map_eq]
  -- Measure-algebra isomorphism: every Borel set `E ⊆ X` agrees `μ`-a.e. with `π ⁻¹' F` for Borel `F ⊆ K`.
  have hmeas_iso : ∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F := by
    intro E hE
    let iS : S → K := fun x => ⟨ι x.1, subset_closure ⟨x.1, x.2, rfl⟩⟩
    have hiS_iso : Isometry iS := Isometry.of_dist_eq (fun a b => hι_iso.dist_eq a.1 b.1)
    have hiS_ind : Topology.IsInducing iS := hiS_iso.isUniformInducing.isInducing
    have hES_meas : MeasurableSet ((Subtype.val : S → X) ⁻¹' E) := hE.preimage measurable_subtype_coe
    rcases exists_measurableSet_preimage_of_isInducing hiS_ind ((Subtype.val : S → X) ⁻¹' E) hES_meas with
      ⟨F, hF_meas, hF_eq⟩
    refine ⟨F, hF_meas, ?_⟩
    filter_upwards [hS_ae] with x hx
    have h1 : (⟨x, hx⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' E ↔ (⟨x, hx⟩ : S) ∈ iS ⁻¹' F := by
      rw [hF_eq]
    have hπx : π x = iS ⟨x, hx⟩ := dif_pos hx
    show (x ∈ E) = (x ∈ π ⁻¹' F)
    rw [Set.mem_preimage, hπx]
    exact propext h1
  -- Pure discrete spectrum on `(K, ν, R)`.
  have hK_disc : OMA.S_mo_121036.HasDiscreteSpectrum hR_mp :=
    hasDiscreteSpectrum_compact hR_iso hR_surj hR_mp hR_min
  -- Pull back pure discrete spectrum to `(X, μ, T)` via `V = Lp.compMeasurePreservingₗᵢ ℂ π hπ_mp`.
  have hX_disc : OMA.S_mo_121036.HasDiscreteSpectrum hErg.toMeasurePreserving := by
    let V : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hπ_mp
    -- `V` intertwines `U_R` and `U_T`.
    have hV_intertwine : ∀ g : Lp ℂ 2 ν,
        Lp.compMeasurePreserving T hErg.toMeasurePreserving (V g) =
          V (Lp.compMeasurePreserving R hR_mp g) := by
      intro g
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving π hπ_mp g) hErg.toMeasurePreserving
      have h2 := hErg.toMeasurePreserving.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hπ_mp)
      have h3 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving R hR_mp g) hπ_mp
      have h4 := hπ_mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hR_mp)
      filter_upwards [h1, h2, h3, h4, hS_ae] with x hx1 hx2 hx3 hx4 hxS
      change (Lp.compMeasurePreserving T hErg.toMeasurePreserving (Lp.compMeasurePreserving π hπ_mp g)) x =
        (Lp.compMeasurePreserving π hπ_mp (Lp.compMeasurePreserving R hR_mp g)) x
      rw [hx1, Function.comp_apply, hx2, Function.comp_apply,
        hx3, Function.comp_apply, hx4, Function.comp_apply, hπ_eqv x hxS]
    -- `V` is surjective onto `Lp ℂ 2 μ` (range is closed and contains all indicator functions, hence all simple functions).
    have hV_surj : Function.Surjective V := by
      have hV_closed : IsClosed (Set.range V) := V.isometry.isUniformInducing.isComplete_range.isClosed
      have hind_in : ∀ (E : Set X) (hE : MeasurableSet E) (c : ℂ),
          indicatorConstLp 2 hE (measure_ne_top μ E) c ∈ LinearMap.range V.toLinearMap := by
        intro E hE c
        rcases hmeas_iso E hE with ⟨F, hF, hEF⟩
        refine ⟨indicatorConstLp 2 hF (measure_ne_top ν F) c, ?_⟩
        change Lp.compMeasurePreserving π hπ_mp (indicatorConstLp 2 hF (measure_ne_top ν F) c) =
          indicatorConstLp 2 hE (measure_ne_top μ E) c
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hF (measure_ne_top ν F) c) hπ_mp,
          hπ_mp.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := measure_ne_top ν F) (c := c)),
          indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top μ E) (c := c),
          hEF] with x hx1 hx2 hx3 hmem
        rw [hx1, Function.comp_apply, hx2, hx3]
        have hiff : x ∈ E ↔ π x ∈ F := eq_iff_iff.mp hmem
        by_cases hxE : x ∈ E
        · simp [hxE, hiff.mp hxE]
        · simp [hxE, mt hiff.mpr hxE]
      -- Every `Lp.simpleFunc` is a finite sum of indicatorConstLp, hence lies in `range V`.
      have hsf_in : ∀ s : Lp.simpleFunc ℂ 2 μ, (s : Lp ℂ 2 μ) ∈ LinearMap.range V.toLinearMap := by
        intro s
        refine Lp.simpleFunc.induction (P := fun f : Lp.simpleFunc ℂ 2 μ => (f : Lp ℂ 2 μ) ∈ LinearMap.range V.toLinearMap)
          (by norm_num) (by norm_num) ?_ ?_ s
        · intro c E hE _
          exact hind_in E hE c
        · intro _ _ _ _ _ hf hg
          exact Submodule.add_mem _ hf hg
      have hdense_sf : DenseRange (fun s : Lp.simpleFunc ℂ 2 μ => (s : Lp ℂ 2 μ)) :=
        Lp.simpleFunc.denseRange (by norm_num)
      have huniv : Set.univ ⊆ Set.range V := by
        rw [← hdense_sf.closure_eq]
        refine closure_minimal ?_ hV_closed
        rintro _ ⟨s, rfl⟩
        exact hsf_in s
      intro f
      exact huniv (Set.mem_univ f)
    -- Now transfer density of eigenfunction span from `Lp ℂ 2 ν` to `Lp ℂ 2 μ`.
    let EigK : Set (Lp ℂ 2 ν) :=
      {g | ∃ lam : ℂ, Lp.compMeasurePreserving R hR_mp g = lam • g}
    let EigX : Set (Lp ℂ 2 μ) :=
      {f | ∃ lam : ℂ, Lp.compMeasurePreserving T hErg.toMeasurePreserving f = lam • f}
    let WX : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ EigX).topologicalClosure
    change WX = ⊤
    haveI : CompleteSpace WX := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff (K := WX)]
    rw [Submodule.eq_bot_iff]
    intro f hf_orth
    rcases hV_surj f with ⟨g, rfl⟩
    have hg_orth : g ∈ ((Submodule.span ℂ EigK).topologicalClosure)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      -- `V` maps `span EigK` into `span EigX`, hence maps `(span EigK).topologicalClosure` into `WX`.
      have hVu : V u ∈ WX := by
        have hsub : Submodule.span ℂ EigK ≤ WX.comap V.toLinearMap := by
          rw [Submodule.span_le]
          intro w hw
          rcases hw with ⟨lam, hlam⟩
          have hVw : V w ∈ EigX := by
            refine ⟨lam, ?_⟩
            rw [hV_intertwine w, hlam, map_smul]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span hVw)
        have hcl : (Submodule.span ℂ EigK).topologicalClosure ≤ WX.comap V.toLinearMap :=
          Submodule.topologicalClosure_minimal (Submodule.span ℂ EigK) hsub
            ((Submodule.isClosed_topologicalClosure _).preimage V.continuous)
        exact hcl hu
      rw [← V.inner_map_map u g]
      have hf_o := hf_orth
      rw [Submodule.mem_orthogonal] at hf_o
      exact hf_o (V u) hVu
    rw [hK_disc, Submodule.top_orthogonal_eq_bot] at hg_orth
    have hg0 : g = 0 := by simpa [Submodule.mem_bot] using hg_orth
    rw [hg0, map_zero]
  exact ⟨hX_disc, K, inferInstance, inferInstance, inferInstance, inferInstance, ν, inferInstance,
    R, hR_iso, hR_surj, hR_min, π, S, hS_meas, hS_compl, hπ_mp, hπ_inj, hπ_eqv, hmeas_iso⟩

end OMA.P_mo_121036

theorem OMA.solution : type_of% @OMA.S_mo_121036.main :=
  OMA.P_mo_121036.main_proof
