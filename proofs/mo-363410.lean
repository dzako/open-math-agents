import OMAStatements.S_mo_363410
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proof of MathOverflow 363410

We prove that if $f_n \in W^{1,2}(\Omega, \mathcal{N})$ satisfy $f_n \rightharpoonup f_0$ weakly in
$W^{1,2}(\Omega, \mathbb{R}^K)$ and $\int_\Omega \operatorname{dist}^2(df_n, \mathrm{CO}_2)\,dV_g \to 0$,
then $f_0(x) \in \mathcal{N}$ and $df_0(x) \in \mathrm{CO}_2(T_x \Omega, T_{f_0(x)} \mathcal{N})$
for almost every $x \in \Omega$.

The proof bypasses weak continuity of Jacobians entirely by rewriting the conformal distance as
the squared norm of the linear-in-$df_n$ Cauchy–Riemann defect
$$W_n(x) = (df_n)_{\mathrm{on}}(x, 1) - J(f_n(x))\,(df_n)_{\mathrm{on}}(x, 0),$$
which satisfies $\|W_n(x)\|^2 = 2\operatorname{dist}^2(df_n(x), \mathrm{CO}_2)$ a.e.
Using Banach–Steinhaus, a 2D product-bump mollifier, and a dyadic-square Poincaré inequality, we
prove local Rellich–Kondrachov strong $L^2$ convergence $f_n \to f_0$ on every compactly contained
open square $Q \Subset \Omega$. Since $P$ and $J$ are Lipschitz on compact $\mathcal{N}$, weak
times strong convergence gives $P(f_0)\,df_0 = df_0$ and $W_n \rightharpoonup W_0$ weakly in
$L^2(Q)$, while $\|W_n\|_{L^2(Q)} \to 0$ forces $W_0 = 0$ a.e. on $Q$, hence $df_0 \in \mathrm{CO}_2$
a.e. on $Q$, and therefore a.e. on $\Omega$ by covering $\Omega$ with countably many rational squares.
-/

namespace OMA.Mo363410Proof

open OMA.S_mo_363410 MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal Matrix

noncomputable section

lemma aestronglyMeasurable_fin_pi {K : ℕ} {μ : Measure (Fin 2 → ℝ)}
    {f : (Fin 2 → ℝ) → Fin K → ℝ} (hf : ∀ k, AEStronglyMeasurable (fun x => f x k) μ) :
    AEStronglyMeasurable f μ :=
  (aemeasurable_pi_lambda f fun k => (hf k).aemeasurable).aestronglyMeasurable

lemma integrableOn_sq_of_memLp {S : Set (Fin 2 → ℝ)} {u : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume.restrict S)) :
    IntegrableOn (fun x => u x ^ 2) S volume :=
  (hu.integrable_mul hu).congr (Eventually.of_forall fun _ => by simp [sq])

lemma integrableOn_mul_of_memLp {S : Set (Fin 2 → ℝ)} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume.restrict S)) (hv : MemLp v 2 (volume.restrict S)) :
    IntegrableOn (fun x => u x * v x) S volume :=
  (hu.integrable_mul hv).congr (Eventually.of_forall fun _ => rfl)

/-! ### Section 1: Pointwise linear algebra for `(P, J)` and `CO₂` -/

lemma mulVec_dot_eq_transpose {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (u v : Fin K → ℝ) :
    ∑ k : Fin K, (A *ᵥ u) k * v k = ∑ k : Fin K, u k * (Aᵀ *ᵥ v) k := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma normSq_J_mulVec {K : ℕ} {𝒩 : Set (Fin K → ℝ)}
    {P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    (hT : IsOrientedSurfaceTarget 𝒩 P J) {y : Fin K → ℝ} (hy : y ∈ 𝒩)
    {u : Fin K → ℝ} (hu : P y *ᵥ u = u) :
    ∑ k : Fin K, (J y *ᵥ u) k ^ 2 = ∑ k : Fin K, u k ^ 2 := by
  obtain ⟨_, _, hJsym, _, _, hJsq, _⟩ := hT.2.2.2 y hy
  have h1 : ∑ k : Fin K, (J y *ᵥ u) k ^ 2 = ∑ k : Fin K, (J y *ᵥ u) k * (J y *ᵥ u) k := by
    refine Finset.sum_congr rfl fun k _ => sq _
  rw [h1, mulVec_dot_eq_transpose, hJsym]
  have h2 : (-J y) *ᵥ (J y *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.neg_mul, hJsq, neg_neg, hu]
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => (sq _).symm

lemma P_mulVec_mapOrtho {K : ℕ} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {P : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    {x : Fin 2 → ℝ} {y : Fin K → ℝ} {L : Fin 2 → Fin K → ℝ}
    (hL : ∀ i : Fin 2, P y *ᵥ L i = L i) (a : Fin 2) :
    P y *ᵥ mapOrtho g x L a = mapOrtho g x L a := by
  have hlin : ∀ (c₀ c₁ : ℝ),
      P y *ᵥ (fun k => c₀ * L 0 k + c₁ * L 1 k) = fun k => c₀ * L 0 k + c₁ * L 1 k := by
    intro c₀ c₁
    have hEq : (fun k => c₀ * L 0 k + c₁ * L 1 k) = c₀ • L 0 + c₁ • L 1 := by
      ext k; simp
    rw [hEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL 0, hL 1]
  match a with
  | 0 => exact hlin (orthoBasis0 g x 0) (orthoBasis0 g x 1)
  | 1 => exact hlin (orthoBasis1 g x 0) (orthoBasis1 g x 1)

/-- Conformal defect vector $W(x) = L e_2 - J(y)(L e_1) \in \mathbb{R}^K$. -/
def defectVec (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    {K : ℕ} (J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ)
    (x : Fin 2 → ℝ) (y : Fin K → ℝ) (L : Fin 2 → Fin K → ℝ) : Fin K → ℝ :=
  fun k => mapOrtho g x L 1 k - (J y *ᵥ mapOrtho g x L 0) k

lemma two_mul_distSqCO2_eq_defect_sq {K : ℕ}
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {𝒩 : Set (Fin K → ℝ)} {P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    (hT : IsOrientedSurfaceTarget 𝒩 P J) {x : Fin 2 → ℝ} {y : Fin K → ℝ} (hy : y ∈ 𝒩)
    {L : Fin 2 → Fin K → ℝ} (hL : ∀ i : Fin 2, P y *ᵥ L i = L i) :
    2 * distSqCO2 g J x y L = ∑ k : Fin K, defectVec g J x y L k ^ 2 := by
  have hP0 : P y *ᵥ mapOrtho g x L 0 = mapOrtho g x L 0 := P_mulVec_mapOrtho hL 0
  have hJnorm := normSq_J_mulVec hT hy hP0
  have hexp : ∑ k : Fin K, defectVec g J x y L k ^ 2 =
      ∑ k : Fin K, mapOrtho g x L 1 k ^ 2 +
      ∑ k : Fin K, (J y *ᵥ mapOrtho g x L 0) k ^ 2 -
      2 * ∑ k : Fin K, (J y *ᵥ mapOrtho g x L 0) k * mapOrtho g x L 1 k := by
    have hpt : ∀ k : Fin K, defectVec g J x y L k ^ 2 =
        mapOrtho g x L 1 k ^ 2 + (J y *ᵥ mapOrtho g x L 0) k ^ 2 -
          2 * ((J y *ᵥ mapOrtho g x L 0) k * mapOrtho g x L 1 k) := by
      intro k; simp only [defectVec]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hJnorm]
  simp only [distSqCO2, hsNormSq, jacMap]
  ring

lemma isInCO2_of_defect_zero {K : ℕ}
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {𝒩 : Set (Fin K → ℝ)} {P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    (hT : IsOrientedSurfaceTarget 𝒩 P J) {x : Fin 2 → ℝ} {y : Fin K → ℝ} (hy : y ∈ 𝒩)
    {L : Fin 2 → Fin K → ℝ} (hL : ∀ i : Fin 2, P y *ᵥ L i = L i)
    (hdef : ∀ k : Fin K, defectVec g J x y L k = 0) :
    IsInCO2 g P J x y L := by
  refine ⟨hL, ?_⟩
  have heq1 : mapOrtho g x L 1 = J y *ᵥ mapOrtho g x L 0 := by
    ext k; exact sub_eq_zero.mp (hdef k)
  set s : ℝ := ∑ k : Fin K, mapOrtho g x L 0 k ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hs0 : s = 0
  · obtain ⟨w, hwP, hwnorm⟩ := (hT.2.2.2 y hy).2.2.2.2.2.2
    have h0 : mapOrtho g x L 0 = 0 := by
      ext k
      have hk : mapOrtho g x L 0 k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs0 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    refine ⟨0, w, le_rfl, hwP, hwnorm, ?_, ?_⟩
    · simp [h0]
    · simp [heq1, h0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    set lam : ℝ := Real.sqrt s
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hs_pos
    have hlam_sq : lam ^ 2 = s := Real.sq_sqrt hs_nonneg
    let w : Fin K → ℝ := (1 / lam) • mapOrtho g x L 0
    have hwP : P y *ᵥ w = w := by
      simp only [w, Matrix.mulVec_smul, P_mulVec_mapOrtho hL 0]
    have hwnorm : ∑ k : Fin K, w k ^ 2 = 1 := by
      have h1 : ∀ k : Fin K, w k ^ 2 = (1 / lam ^ 2) * mapOrtho g x L 0 k ^ 2 := by
        intro k; simp only [w, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [h1, ← Finset.mul_sum]
      change (1 / lam ^ 2) * s = 1
      rw [hlam_sq, one_div_mul_cancel hs_pos.ne']
    have h0 : mapOrtho g x L 0 = lam • w := by
      ext k
      simp only [w, Pi.smul_apply, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have h1 : mapOrtho g x L 1 = lam • (J y *ᵥ w) := by
      rw [heq1, h0, Matrix.mulVec_smul]
    exact ⟨lam, w, hlam_pos.le, hwP, hwnorm, h0, h1⟩

/-! ### Section 2: Uniform `L²` boundedness from weak convergence via Banach–Steinhaus -/

lemma l2_integral_sq_eq_norm_sq {Ω : Set (Fin 2 → ℝ)} {u : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    ∫ x in Ω, u x ^ 2 ∂volume = ‖hu.toLp u‖ ^ 2 := by
  have hinner : inner ℝ (hu.toLp u) (hu.toLp u) = ∫ x in Ω, u x ^ 2 ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [← hinner, real_inner_self_eq_norm_sq]

lemma weaklyConvergesL2On_bounded {Ω : Set (Fin 2 → ℝ)} {u : ℕ → (Fin 2 → ℝ) → ℝ}
    {u₀ : (Fin 2 → ℝ) → ℝ} (hw : WeaklyConvergesL2On Ω u u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∫ x in Ω, u n x ^ 2 ∂volume ≤ C := by
  let μ : Measure (Fin 2 → ℝ) := volume.restrict Ω
  let T : ℕ → (Lp ℝ 2 μ →L[ℝ] ℝ) := fun n =>
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) ((hw.1 n).toLp (u n))
  have hpt : ∀ ψ : Lp ℝ 2 μ, ∃ Cψ : ℝ, ∀ n : ℕ, ‖T n ψ‖ ≤ Cψ := by
    intro ψ
    have hψ_mem : MemLp (ψ : (Fin 2 → ℝ) → ℝ) 2 μ := Lp.memLp ψ
    have htend : Tendsto (fun n => T n ψ) atTop (𝓝 (∫ x in Ω, u₀ x * ψ x ∂volume)) := by
      have hcongr : ∀ n, T n ψ = ∫ x in Ω, u n x * ψ x ∂volume := by
        intro n
        simp only [T, InnerProductSpace.toDual_apply_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hw.1 n).coeFn_toLp] with x hx
        simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [hcongr]
      exact hw.2.2 (ψ : (Fin 2 → ℝ) → ℝ) hψ_mem
    have htend_norm : Tendsto (fun n => ‖T n ψ‖) atTop (𝓝 ‖∫ x in Ω, u₀ x * ψ x ∂volume‖) :=
      htend.norm
    rw [Metric.tendsto_atTop] at htend_norm
    obtain ⟨N, hN⟩ := htend_norm 1 zero_lt_one
    let L0 : ℝ := ‖∫ x in Ω, u₀ x * ψ x ∂volume‖ + 1
    by_cases hN0 : N = 0
    · refine ⟨L0, fun n => ?_⟩
      have h1 := hN n (by omega)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    · refine ⟨max L0 ((Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0)
        (fun k => ‖T k ψ‖)), fun n => ?_⟩
      by_cases hn : n < N
      · exact le_trans (Finset.le_sup' (fun k => ‖T k ψ‖) (Finset.mem_range.mpr hn))
          (le_max_right _ _)
      · have h1 := hN n (by omega)
        rw [Real.dist_eq] at h1
        exact le_trans (by linarith [(abs_lt.mp h1).2]) (le_max_left _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨(max C' 0) ^ 2, sq_nonneg _, fun n => ?_⟩
  rw [l2_integral_sq_eq_norm_sq (hw.1 n)]
  have hnorm : ‖(hw.1 n).toLp (u n)‖ ≤ max C' 0 := by
    have heq : ‖T n‖ = ‖(hw.1 n).toLp (u n)‖ :=
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).norm_map _
    exact le_trans (heq ▸ hC' n) (le_max_left _ _)
  nlinarith [norm_nonneg ((hw.1 n).toLp (u n))]

/-! ### Section 3: 2D product bump mollifier -/

def bump1D (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t ^ 2)

lemma bump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma bump1D_continuous : Continuous bump1D := bump1D_contDiff.continuous
lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t := Real.smoothTransition.nonneg _
lemma bump1D_even (t : ℝ) : bump1D (-t) = bump1D t := by simp [bump1D]

lemma bump1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : bump1D t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  linarith

lemma bump1D_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : bump1D t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
  linarith

lemma tsupport_bump1D_subset : tsupport bump1D ⊆ Icc (-1 : ℝ) 1 := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  by_contra h
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  have habs : 1 ≤ |t| := by
    rcases h with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (bump1D_eq_zero_of_one_le_abs habs)

lemma bump1D_hasCompactSupport : HasCompactSupport bump1D :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans tsupport_bump1D_subset)

lemma bump1D_integrable : Integrable bump1D (volume : Measure ℝ) :=
  bump1D_continuous.integrable_of_hasCompactSupport bump1D_hasCompactSupport

lemma bump1D_integral_pos : 0 < ∫ t : ℝ, bump1D t := by
  have hind_int : Integrable (Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)))
      (volume : Measure ℝ) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hle : (∫ t : ℝ, Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) t) ≤
      ∫ t : ℝ, bump1D t := by
    refine integral_mono hind_int bump1D_integrable fun t => ?_
    by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
      have habs : |t| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
      rw [bump1D_eq_one_of_abs_le_half habs]
    · rw [Set.indicator_of_notMem ht]; exact bump1D_nonneg t
  have hval : ∫ t : ℝ, Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) t = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

def mol1D (t : ℝ) : ℝ := bump1D t / ∫ s : ℝ, bump1D s

lemma mol1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) mol1D := bump1D_contDiff.div_const _
lemma mol1D_nonneg (t : ℝ) : 0 ≤ mol1D t := div_nonneg (bump1D_nonneg t) bump1D_integral_pos.le
lemma mol1D_even (t : ℝ) : mol1D (-t) = mol1D t := by simp [mol1D, bump1D_even]
lemma mol1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : mol1D t = 0 := by
  simp [mol1D, bump1D_eq_zero_of_one_le_abs ht]

lemma mol1D_integral_eq_one : ∫ t : ℝ, mol1D t = 1 := by
  simp only [mol1D, integral_div]
  exact div_self bump1D_integral_pos.ne'

def mol2 (ε : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∏ j : Fin 2, (1 / ε) * mol1D (x j / ε)

lemma mol2_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mol2 ε) := by
  unfold mol2
  refine contDiff_prod fun j _ => contDiff_const.mul ?_
  exact mol1D_contDiff.comp ((contDiff_apply ℝ ℝ j).div_const ε)

lemma mol2_continuous (ε : ℝ) : Continuous (mol2 ε) := (mol2_contDiff ε).continuous

lemma mol2_nonneg {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) : 0 ≤ mol2 ε x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity) (mol1D_nonneg _)

lemma mol2_even (ε : ℝ) (x : Fin 2 → ℝ) : mol2 ε (-x) = mol2 ε x := by
  unfold mol2
  refine Finset.prod_congr rfl fun j _ => by simp [neg_div, mol1D_even]

lemma mol2_eq_zero_of_coord_ge {ε : ℝ} (hε : 0 < ε) {x : Fin 2 → ℝ}
    {j : Fin 2} (hj : ε ≤ |x j|) : mol2 ε x = 0 := by
  unfold mol2
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have h1 : 1 ≤ |x j / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact hj
  rw [mol1D_eq_zero_of_one_le_abs h1, mul_zero]

lemma mol2_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {x : Fin 2 → ℝ}
    (hx : ε ≤ ‖x‖) : mol2 ε x = 0 := by
  have hex : ∃ j : Fin 2, ε ≤ |x j| := by
    by_contra h
    push Not at h
    have hlt : ‖x‖ < ε := by
      rw [pi_norm_lt_iff hε]; intro j; simpa [Real.norm_eq_abs] using h j
    linarith
  rcases hex with ⟨j, hj⟩
  exact mol2_eq_zero_of_coord_ge hε hj

lemma tsupport_mol2_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mol2 ε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (mol2_eq_zero_of_norm_ge hε hgt.le)

lemma mol2_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mol2 ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    (subset_closure.trans (tsupport_mol2_subset hε))

lemma mol2_integral_eq_one {ε : ℝ} (hε : 0 < ε) : ∫ x : Fin 2 → ℝ, mol2 ε x = 1 := by
  unfold mol2
  have hpow := integral_fintype_prod_volume_eq_pow (ι := Fin 2)
    (fun t : ℝ => (1 / ε) * mol1D (t / ε))
  rw [hpow]
  have h1 : ∫ t : ℝ, (1 / ε) * mol1D (t / ε) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε,
      mol1D_integral_eq_one, mul_one, one_div_mul_cancel hε.ne']
  rw [h1, one_pow]

lemma mol2_memLp {ε : ℝ} (hε : 0 < ε) : MemLp (mol2 ε) 2 (volume : Measure (Fin 2 → ℝ)) :=
  (mol2_continuous ε).memLp_of_hasCompactSupport (mol2_hasCompactSupport hε)

lemma mol2_shift_contDiff (ε : ℝ) (x : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => mol2 ε (x - y)) :=
  (mol2_contDiff ε).comp (contDiff_const.sub contDiff_id)

lemma tsupport_mol2_shift_subset {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) :
    tsupport (fun y => mol2 ε (x - y)) ⊆ Metric.closedBall x ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hgt; push Not at hgt
  exact hy (mol2_eq_zero_of_norm_ge hε hgt.le)

lemma mol2_shift_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) :
    HasCompactSupport (fun y => mol2 ε (x - y)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
    (subset_closure.trans (tsupport_mol2_shift_subset hε x))

lemma mol2_shift_memLp {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) :
    MemLp (fun y => mol2 ε (x - y)) 2 (volume : Measure (Fin 2 → ℝ)) :=
  (mol2_shift_contDiff ε x).continuous.memLp_of_hasCompactSupport (mol2_shift_hasCompactSupport hε x)

def mollify (ε : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∫ y : Fin 2 → ℝ, u y * mol2 ε (x - y)

lemma mollify_eq_add (ε : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    mollify ε u x = ∫ z : Fin 2 → ℝ, u (x + z) * mol2 ε z := by
  unfold mollify
  have hev : (fun y : Fin 2 → ℝ => u y * mol2 ε (x - y)) =
      fun y => u y * mol2 ε (y - x) := by
    ext y; rw [← mol2_even ε (x - y), neg_sub]
  rw [hev]
  have htr := (integral_add_left_eq_self (fun y => u y * mol2 ε (y - x)) x (μ := volume)).symm
  simpa [add_sub_cancel_left] using htr

lemma mollify_congr_ae (ε : ℝ) {u v : (Fin 2 → ℝ) → ℝ}
    (h : u =ᵐ[volume] v) (x : Fin 2 → ℝ) :
    mollify ε u x = mollify ε v x := by
  unfold mollify
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy; rw [hy]

lemma mollify_sub {ε : ℝ} (hε : 0 < ε) {u v : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ)))
    (hv : MemLp v 2 (volume : Measure (Fin 2 → ℝ))) (x : Fin 2 → ℝ) :
    mollify ε (fun y => u y - v y) x = mollify ε u x - mollify ε v x := by
  unfold mollify
  have h1 : Integrable (fun y => u y * mol2 ε (x - y)) volume :=
    hu.integrable_mul (mol2_shift_memLp hε x)
  have h2 : Integrable (fun y => v y * mol2 ε (x - y)) volume :=
    hv.integrable_mul (mol2_shift_memLp hε x)
  simp_rw [sub_mul]
  exact integral_sub h1 h2

lemma continuous_mollify {ε : ℝ} (hε : 0 < ε)
    {u : (Fin 2 → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) :
    Continuous (mollify ε u) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := (mol2_continuous ε).bounded_above_of_compact_support (mol2_hasCompactSupport hε)
  have hM_le : ∀ z, mol2 ε z ≤ M := fun z => by
    have := hM z; rwa [Real.norm_eq_abs, abs_of_nonneg (mol2_nonneg hε z)] at this
  let K : Set (Fin 2 → ℝ) := Metric.closedBall x₀ (1 + ε)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hK_memLp : MemLp (Set.indicator K (fun _ => M)) 2 volume :=
    memLp_indicator_const 2 hK_meas M (Or.inr hK_fin.ne)
  have hbound_int : Integrable (fun y => |u y| * Set.indicator K (fun _ => M) y) volume :=
    hu.norm.integrable_mul hK_memLp
  refine continuousAt_of_dominated (bound := fun y => |u y| * Set.indicator K (fun _ => M) y)
    ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x => ?_
    exact hu.aestronglyMeasurable.mul (mol2_shift_contDiff ε x).continuous.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mol2_nonneg hε _)]
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left (hM_le _) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hdist : ε ≤ ‖x - y‖ := by
        have h1 : 1 + ε < dist y x₀ := by simpa [K, Metric.mem_closedBall] using hy
        have h2 : dist x x₀ < 1 := hx
        have h3 : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        rw [dist_comm y x] at h3
        simp only [dist_eq_norm] at h1 h2 h3
        linarith
      rw [mol2_eq_zero_of_norm_ge hε hdist, mul_zero]
  · refine Eventually.of_forall fun y => ?_
    exact continuousAt_const.mul
      ((mol2_continuous ε).continuousAt.comp (continuousAt_id.sub continuousAt_const))

lemma mollify_sq_le {ε : ℝ} (hε : 0 < ε)
    {u : (Fin 2 → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) (x : Fin 2 → ℝ) :
    (mollify ε u x) ^ 2 ≤ ∫ z : Fin 2 → ℝ, (u (x + z)) ^ 2 * mol2 ε z := by
  let c : ℝ := mollify ε u x
  have hshift_memLp : MemLp (fun z => u (x + z)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_left volume x)
  have hint_sq : Integrable (fun z => (u (x + z)) ^ 2 * mol2 ε z) volume := by
    obtain ⟨M, hM⟩ := (mol2_continuous ε).bounded_above_of_compact_support (mol2_hasCompactSupport hε)
    have hM_le : ∀ z, mol2 ε z ≤ M := fun z => by
      have := hM z; rwa [Real.norm_eq_abs, abs_of_nonneg (mol2_nonneg hε z)] at this
    have hsq : Integrable (fun z => (u (x + z)) ^ 2) volume := by
      simpa [sq, Pi.mul_def] using hshift_memLp.integrable_mul hshift_memLp
    refine Integrable.mono' (hsq.const_mul M)
      ((hshift_memLp.aestronglyMeasurable.pow 2).mul (mol2_continuous ε).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mol2_nonneg hε z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_le z) (sq_nonneg _)
  have hint_lin : Integrable (fun z => u (x + z) * mol2 ε z) volume :=
    hshift_memLp.integrable_mul (mol2_memLp hε)
  have hint_mol : Integrable (mol2 ε) volume :=
    (mol2_continuous ε).integrable_of_hasCompactSupport (mol2_hasCompactSupport hε)
  have hnonneg : 0 ≤ ∫ z : Fin 2 → ℝ, (u (x + z) - c) ^ 2 * mol2 ε z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (mol2_nonneg hε z)
  have hexpand : (fun z => (u (x + z) - c) ^ 2 * mol2 ε z) =
      fun z => ((u (x + z)) ^ 2 * mol2 ε z - 2 * c * (u (x + z) * mol2 ε z)) +
        c ^ 2 * mol2 ε z := by ext z; ring
  have hsub_int : Integrable (fun z => (u (x + z)) ^ 2 * mol2 ε z -
      2 * c * (u (x + z) * mol2 ε z)) volume :=
    hint_sq.sub (hint_lin.const_mul (2 * c))
  rw [hexpand, integral_add hsub_int (hint_mol.const_mul (c ^ 2)),
    integral_sub hint_sq (hint_lin.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, mol2_integral_eq_one hε, ← mollify_eq_add] at hnonneg
  change 0 ≤ (∫ z, (u (x + z)) ^ 2 * mol2 ε z) - 2 * c * c + c ^ 2 * 1 at hnonneg
  nlinarith

lemma eLpNorm_mollify_le {ε : ℝ} (hε : 0 < ε)
    {u : (Fin 2 → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) :
    eLpNorm (mollify ε u) 2 (volume : Measure (Fin 2 → ℝ)) ≤
      eLpNorm u 2 (volume : Measure (Fin 2 → ℝ)) := by
  let u' : (Fin 2 → ℝ) → ℝ := hu.aestronglyMeasurable.mk u
  have hu'_eq : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_memLp : MemLp u' 2 volume := hu.ae_eq hu'_eq
  have hm_eq : mollify ε u = mollify ε u' := funext fun x => mollify_congr_ae ε hu'_eq x
  rw [hm_eq, eLpNorm_congr_ae hu'_eq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsq_enorm : ∀ r : ℝ, ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
    rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  have hstep1 : ∀ x : Fin 2 → ℝ,
      ‖mollify ε u' x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ z : Fin 2 → ℝ, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (mol2 ε z) := by
    intro x
    have hsq := mollify_sq_le hε hu'_memLp x
    rw [hsq_enorm]
    have hshift_memLp : MemLp (fun z => u' (x + z)) 2 volume :=
      hu'_memLp.comp_measurePreserving (measurePreserving_add_left volume x)
    have hint_sq : Integrable (fun z => (u' (x + z)) ^ 2 * mol2 ε z) volume := by
      obtain ⟨M, hM⟩ := (mol2_continuous ε).bounded_above_of_compact_support (mol2_hasCompactSupport hε)
      have hM_le : ∀ z, mol2 ε z ≤ M := fun z => by
        have := hM z; rwa [Real.norm_eq_abs, abs_of_nonneg (mol2_nonneg hε z)] at this
      have hsq' : Integrable (fun z => (u' (x + z)) ^ 2) volume := by
        simpa [sq, Pi.mul_def] using hshift_memLp.integrable_mul hshift_memLp
      refine Integrable.mono' (hsq'.const_mul M)
        ((hshift_memLp.aestronglyMeasurable.pow 2).mul (mol2_continuous ε).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (mol2_nonneg hε z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le z) (sq_nonneg _)
    calc ENNReal.ofReal ((mollify ε u' x) ^ 2)
        ≤ ENNReal.ofReal (∫ z, (u' (x + z)) ^ 2 * mol2 ε z) := ENNReal.ofReal_le_ofReal hsq
      _ = ∫⁻ z, ENNReal.ofReal ((u' (x + z)) ^ 2 * mol2 ε z) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_sq
            (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (mol2_nonneg hε z))]
      _ = ∫⁻ z, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (mol2 ε z) := by
          refine lintegral_congr fun z => by rw [ENNReal.ofReal_mul (sq_nonneg _), hsq_enorm]
  have hmeas_prod : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      ‖u' (p.1 + p.2)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (mol2 ε p.2)) :=
    ((hu'_meas.comp (measurable_fst.add measurable_snd)).enorm.pow_const (2 : ℝ)).mul
      (ENNReal.measurable_ofReal.comp ((mol2_continuous ε).measurable.comp measurable_snd))
  calc ∫⁻ x, ‖mollify ε u' x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ∫⁻ z, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (mol2 ε z) := lintegral_mono hstep1
    _ = ∫⁻ z, ∫⁻ x, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (mol2 ε z) :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ z, (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (mol2 ε z) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; exact lintegral_add_right_eq_self (fun x => ‖u' x‖ₑ ^ (2 : ℝ)) z
    _ = (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ENNReal.ofReal (mol2 ε z) := by
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (mol2_continuous ε).measurable)
    _ = ∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ) := by
        have hint_mol : Integrable (mol2 ε) volume :=
          (mol2_continuous ε).integrable_of_hasCompactSupport (mol2_hasCompactSupport hε)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_mol (Eventually.of_forall (mol2_nonneg hε)),
          mol2_integral_eq_one hε, ENNReal.ofReal_one, mul_one]

lemma memLp_mollify {ε : ℝ} (hε : 0 < ε)
    {u : (Fin 2 → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) :
    MemLp (mollify ε u) 2 (volume : Measure (Fin 2 → ℝ)) :=
  ⟨(continuous_mollify hε hu).aestronglyMeasurable,
    lt_of_le_of_lt (eLpNorm_mollify_le hε hu) hu.eLpNorm_lt_top⟩

lemma integral_sq_mollify_le {ε : ℝ} (hε : 0 < ε)
    {u : (Fin 2 → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) :
    ∫ x : Fin 2 → ℝ, mollify ε u x ^ 2 ≤ ∫ x : Fin 2 → ℝ, u x ^ 2 := by
  have hm := memLp_mollify hε hu
  have h1 : ∫ x : Fin 2 → ℝ, mollify ε u x ^ 2 = (eLpNorm (mollify ε u) 2 volume).toReal ^ 2 := by
    have := l2_integral_sq_eq_norm_sq (Ω := Set.univ) (by simpa using hm)
    simp only [Measure.restrict_univ] at this
    rw [this, Lp.norm_toLp, Measure.restrict_univ]
  have h2 : ∫ x : Fin 2 → ℝ, u x ^ 2 = (eLpNorm u 2 volume).toReal ^ 2 := by
    have := l2_integral_sq_eq_norm_sq (Ω := Set.univ) (by simpa using hu)
    simp only [Measure.restrict_univ] at this
    rw [this, Lp.norm_toLp, Measure.restrict_univ]
  rw [h1, h2]
  have hle : (eLpNorm (mollify ε u) 2 volume).toReal ≤ (eLpNorm u 2 volume).toReal :=
    ENNReal.toReal_mono hu.eLpNorm_lt_top.ne (eLpNorm_mollify_le hε hu)
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (mollify ε u) 2 volume)]

lemma tendsto_eLpNorm_mollify_of_continuous_hasCompactSupport
    {g : (Fin 2 → ℝ) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun k : ℕ =>
      eLpNorm (fun x => mollify (1 / (k + 1 : ℝ)) g x - g x) 2 (volume : Measure (Fin 2 → ℝ)))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
  let K : Set (Fin 2 → ℝ) := Metric.closedBall 0 (max R 0 + 1)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hC_pos : 0 < (volume K).toReal ^ (1 / 2 : ℝ) + 1 := by positivity
  have hδ' : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * (volume K) ^ (1 / 2 : ℝ) ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      let η : ℝ := δ.toReal / ((volume K).toReal ^ (1 / 2 : ℝ) + 1)
      refine ⟨η, div_pos hδ_pos hC_pos, ?_⟩
      have hVK_eq : (volume K) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume K).toReal ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hK_fin.ne]
      rw [hVK_eq, ← ENNReal.ofReal_mul (div_pos hδ_pos hC_pos).le]
      calc ENNReal.ofReal (η * (volume K).toReal ^ (1 / 2 : ℝ))
          ≤ ENNReal.ofReal δ.toReal := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (volume K).toReal ^ (1 / 2 : ℝ) ≤ (volume K).toReal ^ (1 / 2 : ℝ) + 1 :=
              by linarith
            calc η * (volume K).toReal ^ (1 / 2 : ℝ)
                ≤ η * ((volume K).toReal ^ (1 / 2 : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hle (div_pos hδ_pos hC_pos).le
              _ = δ.toReal := div_mul_cancel₀ _ hC_pos.ne'
        _ = δ := ENNReal.ofReal_toReal htop
  rcases hδ' with ⟨η, hη, hη_le⟩
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr, huc_r⟩ := huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / r) 1)
  refine ⟨N, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_r : ε < r := by
    have hk1 : (1 / r : ℝ) < (k + 1 : ℝ) := by
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [le_max_left (1 / r) 1]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    rwa [div_lt_iff₀ hr, mul_comm] at hk1
  have hpw : ∀ x : Fin 2 → ℝ, ‖mollify ε g x - g x‖ ≤ Set.indicator K (fun _ => η) x := by
    intro x
    have hdiff : mollify ε g x - g x = ∫ z, (g (x + z) - g x) * mol2 ε z := by
      rw [mollify_eq_add]
      have h1 : Integrable (fun z => g (x + z) * mol2 ε z) volume := by
        have hgm : MemLp (fun z => g (x + z)) 2 volume :=
          (hg_cont.memLp_of_hasCompactSupport hg_supp).comp_measurePreserving
            (measurePreserving_add_left volume x)
        exact hgm.integrable_mul (mol2_memLp hε_pos)
      have h2 : Integrable (fun z => g x * mol2 ε z) volume :=
        ((mol2_continuous ε).integrable_of_hasCompactSupport (mol2_hasCompactSupport hε_pos)).const_mul _
      simp_rw [sub_mul]
      rw [integral_sub h1 h2, integral_const_mul, mol2_integral_eq_one hε_pos, mul_one]
    rw [hdiff]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hbd : ∀ z : Fin 2 → ℝ, ‖(g (x + z) - g x) * mol2 ε z‖ ≤ η * mol2 ε z := by
        intro z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mol2_nonneg hε_pos z)]
        by_cases hz : ‖z‖ < ε
        · have hdist : dist (x + z) x < r := by
            rw [dist_eq_norm, add_sub_cancel_left]; exact hz.trans hε_lt_r
          have hgz : |g (x + z) - g x| ≤ η := by simpa [Real.dist_eq] using (huc_r hdist).le
          exact mul_le_mul_of_nonneg_right hgz (mol2_nonneg hε_pos z)
        · push Not at hz; rw [mol2_eq_zero_of_norm_ge hε_pos hz, mul_zero, mul_zero]
      calc ‖∫ z, (g (x + z) - g x) * mol2 ε z‖
          ≤ ∫ z, ‖(g (x + z) - g x) * mol2 ε z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, η * mol2 ε z :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (((mol2_continuous ε).integrable_of_hasCompactSupport
                (mol2_hasCompactSupport hε_pos)).const_mul η)
              (Eventually.of_forall hbd)
        _ = η := by rw [integral_const_mul, mol2_integral_eq_one hε_pos, mul_one]
    · rw [Set.indicator_of_notMem hx]
      have hgt : max R 0 + 1 < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      have hε_le_one : ε ≤ 1 := by
        have hk1 : (1 : ℝ) < (k + 1 : ℝ) := by
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [le_max_right (1 / r) 1]
        exact (div_le_one (by positivity)).mpr hk1.le
      have hzero : ∀ z : Fin 2 → ℝ, (g (x + z) - g x) * mol2 ε z = 0 := by
        intro z
        by_cases hz : ‖z‖ < ε
        · have hx0 : g x = 0 := by
            by_contra hne
            have hmem : x ∈ Metric.closedBall 0 R := hR (subset_closure hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            linarith [le_max_left R 0]
          have hxz0 : g (x + z) = 0 := by
            by_contra hne
            have hmem : x + z ∈ Metric.closedBall 0 R := hR (subset_closure hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            have htri : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by
              calc ‖x‖ = ‖(x + z) + (-z)‖ := by simp
                _ ≤ ‖x + z‖ + ‖-z‖ := norm_add_le _ _
                _ = ‖x + z‖ + ‖z‖ := by rw [norm_neg]
            linarith [le_max_left R 0]
          simp [hx0, hxz0]
        · push Not at hz; rw [mol2_eq_zero_of_norm_ge hε_pos hz, mul_zero]
      simp [hzero]
  calc eLpNorm (fun x => mollify ε g x - g x) 2 volume
      ≤ eLpNorm (Set.indicator K (fun _ => η)) 2 volume := eLpNorm_mono_real hpw
    _ = ‖η‖ₑ * (volume K) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const hK_meas (by norm_num) ENNReal.ofNat_ne_top
    _ = ENNReal.ofReal η * (volume K) ^ (1 / 2 : ℝ) := by rw [Real.enorm_eq_ofReal hη.le]; simp
    _ ≤ δ := hη_le

lemma tendsto_eLpNorm_mollify {u : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume : Measure (Fin 2 → ℝ))) :
    Tendsto (fun k : ℕ =>
      eLpNorm (fun x => mollify (1 / (k + 1 : ℝ)) u x - u x) 2 (volume : Measure (Fin 2 → ℝ)))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hδ3 : δ / 3 ≠ 0 := by
    intro h; rw [ENNReal.div_eq_zero_iff] at h
    rcases h with h1 | h2
    · exact hδ.ne' h1
    · norm_num at h2
  obtain ⟨g, hg_supp, hug, hg_cont, hg_memLp⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ3
  have htend := tendsto_eLpNorm_mollify_of_continuous_hasCompactSupport hg_cont hg_supp
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend (δ / 3) (pos_iff_ne_zero.mpr hδ3)
  refine ⟨N, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hsplit : (fun x => mollify ε u x - u x) =
      (fun x => mollify ε (fun y => u y - g y) x) +
      ((fun x => mollify ε g x - g x) + (fun x => g x - u x)) := by
    ext x; simp only [Pi.add_apply, mollify_sub hε hu hg_memLp]; ring
  rw [hsplit]
  have hm1 : AEStronglyMeasurable (fun x => mollify ε (fun y => u y - g y) x) volume :=
    (continuous_mollify hε (hu.sub hg_memLp)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => mollify ε g x - g x) volume :=
    (continuous_mollify hε hg_memLp).aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x => g x - u x) volume :=
    hg_cont.aestronglyMeasurable.sub hu.aestronglyMeasurable
  have hle1 := eLpNorm_add_le hm1 (hm2.add hm3) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hle2 := eLpNorm_add_le hm2 hm3 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgu : eLpNorm (fun x => g x - u x) 2 volume = eLpNorm (u - g) 2 volume := by
    have : (fun x => g x - u x) = -(u - g) := by ext x; simp
    rw [this, eLpNorm_neg]
  have hmg : eLpNorm (fun x => mollify ε (fun y => u y - g y) x) 2 volume ≤
      eLpNorm (u - g) 2 volume := eLpNorm_mollify_le hε (hu.sub hg_memLp)
  have hsum3 : δ / 3 + (δ / 3 + δ / 3) = δ := by
    by_cases htop : δ = ⊤
    · simp [htop, ENNReal.top_div_of_ne_top]
    · calc δ / 3 + (δ / 3 + δ / 3)
          = (δ + (δ + δ)) / 3 := by rw [ENNReal.add_div, ENNReal.add_div]
        _ = δ * 3 / 3 := by
            congr 1; rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, mul_add, mul_add, mul_one]
        _ = δ := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  calc eLpNorm _ 2 volume
      ≤ eLpNorm (fun x => mollify ε (fun y => u y - g y) x) 2 volume +
          eLpNorm ((fun x => mollify ε g x - g x) + (fun x => g x - u x)) 2 volume := hle1
    _ ≤ eLpNorm (u - g) 2 volume +
          (eLpNorm (fun x => mollify ε g x - g x) 2 volume +
           eLpNorm (fun x => g x - u x) 2 volume) := add_le_add hmg hle2
    _ = eLpNorm (u - g) 2 volume +
          (eLpNorm (fun x => mollify ε g x - g x) 2 volume + eLpNorm (u - g) 2 volume) := by
        rw [hgu]
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hug (add_le_add (hN k hk) hug)
    _ = δ := hsum3

/-- Localized coordinate derivative of mollified `Ω.indicator u` when `closedBall x₀ ε ⊆ Ω`. -/
lemma hasDerivAt_mollify_update_on {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {ε : ℝ} (hε : 0 < ε) {u v : (Fin 2 → ℝ) → ℝ} {i : Fin 2}
    (hv : IsWeakDerivOn Ω u i v) {x : Fin 2 → ℝ} {t : ℝ}
    (hball : Metric.closedBall (Function.update x i t) ε ⊆ Ω) :
    HasDerivAt (fun s => mollify ε (Ω.indicator u) (Function.update x i s))
      (mollify ε (Ω.indicator v) (Function.update x i t)) t := by
  have huExt : MemLp (Ω.indicator u) 2 (volume : Measure (Fin 2 → ℝ)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hv.1
  let x₀ : Fin 2 → ℝ := Function.update x i t
  let g : (Fin 2 → ℝ) → ℝ := fun z => fderiv ℝ (mol2 ε) z (Pi.single i 1)
  have hg_cont : Continuous g :=
    (((mol2_contDiff ε).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg_zero_of_gt : ∀ z : Fin 2 → ℝ, ε < ‖z‖ → g z = 0 := by
    intro z hgt
    have hev : mol2 ε =ᶠ[𝓝 z] 0 := by
      have hopen : IsOpen (Metric.closedBall (0 : Fin 2 → ℝ) ε)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hmem : z ∈ (Metric.closedBall (0 : Fin 2 → ℝ) ε)ᶜ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgt
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hw' : ε < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact mol2_eq_zero_of_norm_ge hε hw'.le
    have hfd : fderiv ℝ (mol2 ε) z = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [g, hfd]
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hz (hg_zero_of_gt z hgt)
  obtain ⟨M', hM'⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  have hM'_le : ∀ z, |g z| ≤ M' := fun z => by simpa [Real.norm_eq_abs] using hM' z
  let K : Set (Fin 2 → ℝ) := Metric.closedBall x₀ (1 + ε)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hK_memLp : MemLp (Set.indicator K (fun _ => M')) 2 volume :=
    memLp_indicator_const 2 hK_meas M' (Or.inr hK_fin.ne)
  have hbound_int : Integrable (fun y => |Ω.indicator u y| * Set.indicator K (fun _ => M') y) volume :=
    huExt.norm.integrable_mul hK_memLp
  have hupd_eq : ∀ s : ℝ, Function.update x i s = Function.update x i 0 + s • Pi.single i 1 := by
    intro s; ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hdiff_kern : ∀ (y : Fin 2 → ℝ) (s : ℝ),
      HasDerivAt (fun r => mol2 ε (Function.update x i r - y))
        (g (Function.update x i s - y)) s := by
    intro y s
    have hline : HasDerivAt (fun r : ℝ => Function.update x i r - y) (Pi.single i (1 : ℝ)) s := by
      have : (fun r : ℝ => Function.update x i r - y) =
          fun r => (Function.update x i 0 - y) + r • Pi.single i (1 : ℝ) := by
        ext r j; rw [hupd_eq r]; simp [add_sub_right_comm]
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ))).const_add
        (Function.update x i 0 - y)
    have hfd : HasFDerivAt (mol2 ε) (fderiv ℝ (mol2 ε) (Function.update x i s - y))
        (Function.update x i s - y) :=
      ((mol2_contDiff ε).differentiable (by simp) _).hasFDerivAt
    change HasDerivAt (mol2 ε ∘ fun r => Function.update x i r - y)
      (g (Function.update x i s - y)) s
    exact hfd.comp_hasDerivAt s hline
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => Ω.indicator u y * mol2 ε (Function.update x i s - y))
    (F' := fun s y => Ω.indicator u y * g (Function.update x i s - y))
    (bound := fun y => |Ω.indicator u y| * Set.indicator K (fun _ => M') y)
    (s := Ioo (t - 1) (t + 1)) (x₀ := t) (μ := volume)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s =>
      huExt.aestronglyMeasurable.mul
        (mol2_shift_contDiff ε (Function.update x i s)).continuous.aestronglyMeasurable)
    (huExt.integrable_mul (mol2_shift_memLp hε x₀))
    (huExt.aestronglyMeasurable.mul
      (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_left (hM'_le _) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hdist_sx : ‖Function.update x i s - x₀‖ < 1 := by
          have : Function.update x i s - x₀ = (s - t) • Pi.single i (1 : ℝ) := by
            ext j; by_cases hj : j = i
            · subst hj; simp [x₀]
            · simp [x₀, hj]
          rw [this, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
          rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
        have hdist : ε < ‖Function.update x i s - y‖ := by
          have h1 : 1 + ε < dist y x₀ := by simpa [K, Metric.mem_closedBall] using hy
          have h2 : dist y x₀ ≤ dist y (Function.update x i s) + dist (Function.update x i s) x₀ :=
            dist_triangle _ _ _
          rw [dist_comm y (Function.update x i s)] at h2
          simp only [dist_eq_norm] at h1 h2
          linarith [h1, h2, hdist_sx]
        rw [hg_zero_of_gt _ hdist, abs_zero, mul_zero])
    hbound_int
    (Eventually.of_forall fun y s _ => (hdiff_kern y s).const_mul (Ω.indicator u y))
  have hval : (∫ y, Ω.indicator u y * g (x₀ - y)) = mollify ε (Ω.indicator v) x₀ := by
    let φ : (Fin 2 → ℝ) → ℝ := fun y => mol2 ε (x₀ - y)
    have hφ_supp_Ω : tsupport φ ⊆ Ω := (tsupport_mol2_shift_subset hε x₀).trans hball
    have hφ_fderiv : ∀ y, fderiv ℝ φ y (Pi.single i 1) = - g (x₀ - y) := by
      intro y
      have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => x₀ - y)
          (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y := by
        have := (hasFDerivAt_const (𝕜 := ℝ) x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
        simpa [Pi.sub_def] using this
      have h2 : HasFDerivAt (mol2 ε) (fderiv ℝ (mol2 ε) (x₀ - y)) (x₀ - y) :=
        ((mol2_contDiff ε).differentiable (by simp) _).hasFDerivAt
      have hcomp := (h2.comp y h1).fderiv
      change fderiv ℝ (mol2 ε ∘ fun y => x₀ - y) y (Pi.single i 1) = - g (x₀ - y)
      rw [hcomp]; simp [g]
    have hibp := hv.2.2 φ (mol2_shift_contDiff ε x₀) (mol2_shift_hasCompactSupport hε x₀) hφ_supp_Ω
    have h1 : ∫ y, Ω.indicator u y * g (x₀ - y) = ∫ y in Ω, u y * g (x₀ - y) ∂volume := by
      rw [← integral_indicator hΩ.measurableSet]
      congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [hy]
    have h2 : mollify ε (Ω.indicator v) x₀ = ∫ y in Ω, v y * φ y ∂volume := by
      unfold mollify
      rw [← integral_indicator hΩ.measurableSet]
      congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [hy, φ]
    have hneg : ∫ y in Ω, u y * fderiv ℝ φ y (Pi.single i 1) ∂volume =
        - ∫ y in Ω, u y * g (x₀ - y) ∂volume := by
      simp_rw [hφ_fderiv, mul_neg, integral_neg]
    rw [h1, h2]
    linarith
  change HasDerivAt (fun s => ∫ y, Ω.indicator u y * mol2 ε (Function.update x i s - y))
    (mollify ε (Ω.indicator v) x₀) t
  rw [← hval]
  exact hparam.2

/-! ### Section 4: 2D dyadic-square Poincaré inequality and local Rellich–Kondrachov -/

/-- Open axis-aligned square `(a₀, a₀ + L) × (a₁, a₁ + L)` in `Fin 2 → ℝ`. -/
def sqSet (a₀ a₁ L : ℝ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ Ioo a₀ (a₀ + L) ∧ x 1 ∈ Ioo a₁ (a₁ + L)}

/-- Closed axis-aligned square `[a₀, a₀ + L] × [a₁, a₁ + L]` in `Fin 2 → ℝ`. -/
def closedSq (a₀ a₁ L : ℝ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ Icc a₀ (a₀ + L) ∧ x 1 ∈ Icc a₁ (a₁ + L)}

lemma isOpen_sqSet (a₀ a₁ L : ℝ) : IsOpen (sqSet a₀ a₁ L) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

lemma measurableSet_sqSet (a₀ a₁ L : ℝ) : MeasurableSet (sqSet a₀ a₁ L) :=
  (isOpen_sqSet a₀ a₁ L).measurableSet

lemma isCompact_closedSq (a₀ a₁ L : ℝ) : IsCompact (closedSq a₀ a₁ L) := by
  have hclosed : IsClosed (closedSq a₀ a₁ L) :=
    (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage (continuous_apply 1))
  set R : ℝ := max (max |a₀| |a₀ + L|) (max |a₁| |a₁ + L|)
  have hsub : closedSq a₀ a₁ L ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    match i with
    | 0 =>
      have h1 : a₀ ≤ x 0 := hx.1.1
      have h2 : x 0 ≤ a₀ + L := hx.1.2
      have h3 : |x 0| ≤ max |a₀| |a₀ + L| := abs_le.mpr
        ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |a₀ + L|],
         by linarith [le_abs_self (a₀ + L), le_max_right |a₀| |a₀ + L|]⟩
      exact le_trans h3 (le_max_left _ _)
    | 1 =>
      have h1 : a₁ ≤ x 1 := hx.2.1
      have h2 : x 1 ≤ a₁ + L := hx.2.2
      have h3 : |x 1| ≤ max |a₁| |a₁ + L| := abs_le.mpr
        ⟨by linarith [neg_abs_le a₁, le_max_left |a₁| |a₁ + L|],
         by linarith [le_abs_self (a₁ + L), le_max_right |a₁| |a₁ + L|]⟩
      exact le_trans h3 (le_max_right _ _)
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) R).of_isClosed_subset hclosed hsub

lemma volume_sqSet {a₀ a₁ L : ℝ} (hL : 0 < L) :
    volume (sqSet a₀ a₁ L) = ENNReal.ofReal (L ^ 2) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hpre : sqSet a₀ a₁ L = e ⁻¹' (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L)) := by
    ext x; simp [sqSet, e]
  rw [hpre, hmp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp only [add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hL.le, sq]

lemma volume_sqSet_real {a₀ a₁ L : ℝ} (hL : 0 < L) :
    (volume (sqSet a₀ a₁ L)).toReal = L ^ 2 := by
  rw [volume_sqSet hL, ENNReal.toReal_ofReal (sq_nonneg L)]

lemma volume_sqSet_lt_top {a₀ a₁ L : ℝ} (hL : 0 < L) :
    volume (sqSet a₀ a₁ L) < ⊤ := by
  rw [volume_sqSet hL]; exact ENNReal.ofReal_lt_top

lemma setIntegral_sqSet_eq_iterated {a₀ a₁ L : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hf : IntegrableOn f (sqSet a₀ a₁ L) volume) :
    ∫ x in sqSet a₀ a₁ L, f x ∂volume =
      ∫ x₀ in Ioo a₀ (a₀ + L), ∫ x₁ in Ioo a₁ (a₁ + L), f ![x₀, x₁] ∂volume ∂volume := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hpre : sqSet a₀ a₁ L = e ⁻¹' (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L)) := by
    ext x; simp [sqSet, e]
  have hcomp : ∀ x : Fin 2 → ℝ, f x = (fun p : ℝ × ℝ => f ![p.1, p.2]) (e x) := by
    intro x; congr 1; ext i; match i with | 0 => rfl | 1 => rfl
  have h1 : ∫ x in sqSet a₀ a₁ L, f x ∂volume =
      ∫ p in Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L), f ![p.1, p.2] ∂volume := by
    rw [hpre]
    have hcongr : ∫ x in e ⁻¹' (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L)), f x ∂volume =
        ∫ x in e ⁻¹' (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L)),
          (fun p : ℝ × ℝ => f ![p.1, p.2]) (e x) ∂volume := by
      congr 1; exact funext hcomp
    rw [hcongr]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ => f ![p.1, p.2]) (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L))
  have hf_prod : Integrable (fun p : ℝ × ℝ => f ![p.1, p.2])
      ((volume.restrict (Ioo a₀ (a₀ + L))).prod (volume.restrict (Ioo a₁ (a₁ + L)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hpre] at hf
    have hcomp_fn : f = (fun p : ℝ × ℝ => f ![p.1, p.2]) ∘ e := funext hcomp
    rw [hcomp_fn] at hf
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hf
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hf_prod]

/-- Elementary 1D Cauchy–Schwarz for squared interval integral of a continuous function. -/
lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  have hint1 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t => f t ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have h1 : ∀ c : ℝ, 0 ≤ ∫ t in a..b, (f t - c) ^ 2 := fun c =>
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  by_cases hba : b - a = 0
  · have hEq : a = b := by linarith
    subst hEq; simp
  · have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
    set c : ℝ := (∫ t in a..b, f t) / (b - a)
    have h0 := h1 c
    have hexp : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
    have hmul : (b - a) * c = ∫ t in a..b, f t := mul_div_cancel₀ _ hpos.ne'
    nlinarith

/-- Smooth 2D Poincaré inequality on an open square `Q = sqSet a₀ a₁ L`:
`∫_Q (w - w̄_Q)² ≤ 2 L² ∫_Q (w₀² + w₁²)`. -/
lemma smooth_poincare_sqSet {a₀ a₁ L : ℝ} (hL : 0 < L)
    {w w₀ w₁ : (Fin 2 → ℝ) → ℝ}
    (hw : Continuous w) (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
    (hderiv0 : ∀ x ∈ closedSq a₀ a₁ L, ∀ t ∈ Icc a₀ (a₀ + L),
      HasDerivAt (fun s => w (Function.update x 0 s)) (w₀ (Function.update x 0 t)) t)
    (hderiv1 : ∀ x ∈ closedSq a₀ a₁ L, ∀ t ∈ Icc a₁ (a₁ + L),
      HasDerivAt (fun s => w (Function.update x 1 s)) (w₁ (Function.update x 1 t)) t) :
    let Q := sqSet a₀ a₁ L
    let avg := (∫ x in Q, w x ∂volume) / L ^ 2
    ∫ x in Q, (w x - avg) ^ 2 ∂volume ≤
      2 * L ^ 2 * ∫ x in Q, (w₀ x ^ 2 + w₁ x ^ 2) ∂volume := by
  intro Q avg
  have hQ_sub : Q ⊆ closedSq a₀ a₁ L := fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hQ_meas : MeasurableSet Q := measurableSet_sqSet a₀ a₁ L
  have hQ_vol : (volume Q).toReal = L ^ 2 := volume_sqSet_real hL
  have hQ_fin : volume Q < ⊤ := volume_sqSet_lt_top hL
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have hint_on : ∀ f : (Fin 2 → ℝ) → ℝ, Continuous f → IntegrableOn f Q volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedSq a₀ a₁ L)).mono_set hQ_sub
  -- Pointwise 1D FTC bound on Q × Q
  have hpt : ∀ x ∈ Q, ∀ y ∈ Q,
      (w x - w y) ^ 2 ≤
        2 * L * (∫ t in Ioo a₀ (a₀ + L), w₀ ![t, x 1] ^ 2 ∂volume) +
        2 * L * (∫ s in Ioo a₁ (a₁ + L), w₁ ![y 0, s] ^ 2 ∂volume) := by
    intro x hx y hy
    let m : Fin 2 → ℝ := ![y 0, x 1]
    have hm : m ∈ closedSq a₀ a₁ L := by
      refine ⟨?_, ?_⟩ <;> simp [m, hx.2.1.le, hx.2.2.le, hy.1.1.le, hy.1.2.le]
    have hsplit : (w x - w y) ^ 2 ≤ 2 * (w x - w m) ^ 2 + 2 * (w m - w y) ^ 2 := by
      nlinarith [sq_nonneg ((w x - w m) - (w m - w y))]
    -- Horizontal slice: from y 0 to x 0 at fixed height x 1
    have hhoriz : (w x - w m) ^ 2 ≤ L * ∫ t in Ioo a₀ (a₀ + L), w₀ ![t, x 1] ^ 2 ∂volume := by
      have hupd0 : ∀ s : ℝ, Function.update x 0 s = ![s, x 1] := by
        intro s; ext i; match i with | 0 => simp | 1 => simp
      have hftc : ∫ t in (y 0)..(x 0), w₀ ![t, x 1] = w x - w m := by
        have hhd : ∀ t ∈ uIcc (y 0) (x 0),
            HasDerivAt (fun s => w ![s, x 1]) (w₀ ![t, x 1]) t := by
          intro t ht
          have htI : t ∈ Icc a₀ (a₀ + L) := by
            rcases le_total (y 0) (x 0) with hle | hle
            · rw [uIcc_of_le hle] at ht; exact ⟨by linarith [hy.1.1, ht.1], by linarith [hx.1.2, ht.2]⟩
            · rw [uIcc_of_ge hle] at ht; exact ⟨by linarith [hx.1.1, ht.1], by linarith [hy.1.2, ht.2]⟩
          have hd := hderiv0 x (hQ_sub hx) t htI
          simpa only [hupd0] using hd
        have hcont0 : Continuous (fun t : ℝ => w₀ ![t, x 1]) :=
          hw₀.comp (continuous_pi fun i => match i with | 0 => continuous_id | 1 => continuous_const)
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont0.intervalIntegrable _ _)
        have hx_eq : ![x 0, x 1] = x := by ext i; match i with | 0 => simp | 1 => simp
        simpa only [hx_eq, m] using hres
      rw [← hftc]
      have hcont0 : Continuous (fun t : ℝ => w₀ ![t, x 1]) :=
        hw₀.comp (continuous_pi fun i => match i with | 0 => continuous_id | 1 => continuous_const)
      have hcs : (∫ t in (y 0)..(x 0), w₀ ![t, x 1]) ^ 2 ≤
          L * ∫ t in a₀..(a₀ + L), w₀ ![t, x 1] ^ 2 := by
        rcases le_total (y 0) (x 0) with hle | hle
        · have h1 := sq_intervalIntegral_le hle hcont0
          have hsub_int : ∫ t in (y 0)..(x 0), w₀ ![t, x 1] ^ 2 ≤
              ∫ t in a₀..(a₀ + L), w₀ ![t, x 1] ^ 2 := by
            rw [intervalIntegral.integral_of_le hle,
              intervalIntegral.integral_of_le (by linarith : a₀ ≤ a₀ + L)]
            refine setIntegral_mono_set ((hcont0.pow 2).integrableOn_Ioc)
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun t ht => ?_)
            exact ⟨by linarith [hy.1.1, ht.1], by linarith [hx.1.2, ht.2]⟩
          have hlen : x 0 - y 0 ≤ L := by linarith [hx.1.2, hy.1.1]
          have hnn : 0 ≤ ∫ t in (y 0)..(x 0), w₀ ![t, x 1] ^ 2 :=
            intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
          nlinarith
        · rw [intervalIntegral.integral_symm, neg_sq]
          have h1 := sq_intervalIntegral_le hle hcont0
          have hsub_int : ∫ t in (x 0)..(y 0), w₀ ![t, x 1] ^ 2 ≤
              ∫ t in a₀..(a₀ + L), w₀ ![t, x 1] ^ 2 := by
            rw [intervalIntegral.integral_of_le hle,
              intervalIntegral.integral_of_le (by linarith : a₀ ≤ a₀ + L)]
            refine setIntegral_mono_set ((hcont0.pow 2).integrableOn_Ioc)
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun t ht => ?_)
            exact ⟨by linarith [hx.1.1, ht.1], by linarith [hy.1.2, ht.2]⟩
          have hlen : y 0 - x 0 ≤ L := by linarith [hy.1.2, hx.1.1]
          have hnn : 0 ≤ ∫ t in (x 0)..(y 0), w₀ ![t, x 1] ^ 2 :=
            intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
          nlinarith
      rwa [intervalIntegral.integral_of_le (by linarith : a₀ ≤ a₀ + L),
        integral_Ioc_eq_integral_Ioo] at hcs
    -- Vertical slice: from y 1 to x 1 at fixed horizontal y 0
    have hvert : (w m - w y) ^ 2 ≤ L * ∫ s in Ioo a₁ (a₁ + L), w₁ ![y 0, s] ^ 2 ∂volume := by
      have hupd1 : ∀ s : ℝ, Function.update y 1 s = ![y 0, s] := by
        intro s; ext i; match i with | 0 => simp | 1 => simp
      have hftc : ∫ s in (y 1)..(x 1), w₁ ![y 0, s] = w m - w y := by
        have hhd : ∀ s ∈ uIcc (y 1) (x 1),
            HasDerivAt (fun r => w ![y 0, r]) (w₁ ![y 0, s]) s := by
          intro s hs
          have hsI : s ∈ Icc a₁ (a₁ + L) := by
            rcases le_total (y 1) (x 1) with hle | hle
            · rw [uIcc_of_le hle] at hs; exact ⟨by linarith [hy.2.1, hs.1], by linarith [hx.2.2, hs.2]⟩
            · rw [uIcc_of_ge hle] at hs; exact ⟨by linarith [hx.2.1, hs.1], by linarith [hy.2.2, hs.2]⟩
          have hd := hderiv1 y (hQ_sub hy) s hsI
          simpa only [hupd1] using hd
        have hcont1 : Continuous (fun s : ℝ => w₁ ![y 0, s]) :=
          hw₁.comp (continuous_pi fun i => match i with | 0 => continuous_const | 1 => continuous_id)
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont1.intervalIntegrable _ _)
        have hy_eq : ![y 0, y 1] = y := by ext i; match i with | 0 => simp | 1 => simp
        simpa only [hy_eq, m] using hres
      rw [← hftc]
      have hcont1 : Continuous (fun s : ℝ => w₁ ![y 0, s]) :=
        hw₁.comp (continuous_pi fun i => match i with | 0 => continuous_const | 1 => continuous_id)
      have hcs : (∫ s in (y 1)..(x 1), w₁ ![y 0, s]) ^ 2 ≤
          L * ∫ s in a₁..(a₁ + L), w₁ ![y 0, s] ^ 2 := by
        rcases le_total (y 1) (x 1) with hle | hle
        · have h1 := sq_intervalIntegral_le hle hcont1
          have hsub_int : ∫ s in (y 1)..(x 1), w₁ ![y 0, s] ^ 2 ≤
              ∫ s in a₁..(a₁ + L), w₁ ![y 0, s] ^ 2 := by
            rw [intervalIntegral.integral_of_le hle,
              intervalIntegral.integral_of_le (by linarith : a₁ ≤ a₁ + L)]
            refine setIntegral_mono_set ((hcont1.pow 2).integrableOn_Ioc)
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun s hs => ?_)
            exact ⟨by linarith [hy.2.1, hs.1], by linarith [hx.2.2, hs.2]⟩
          have hlen : x 1 - y 1 ≤ L := by linarith [hx.2.2, hy.2.1]
          have hnn : 0 ≤ ∫ s in (y 1)..(x 1), w₁ ![y 0, s] ^ 2 :=
            intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
          nlinarith
        · rw [intervalIntegral.integral_symm, neg_sq]
          have h1 := sq_intervalIntegral_le hle hcont1
          have hsub_int : ∫ s in (x 1)..(y 1), w₁ ![y 0, s] ^ 2 ≤
              ∫ s in a₁..(a₁ + L), w₁ ![y 0, s] ^ 2 := by
            rw [intervalIntegral.integral_of_le hle,
              intervalIntegral.integral_of_le (by linarith : a₁ ≤ a₁ + L)]
            refine setIntegral_mono_set ((hcont1.pow 2).integrableOn_Ioc)
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun s hs => ?_)
            exact ⟨by linarith [hx.2.1, hs.1], by linarith [hy.2.2, hs.2]⟩
          have hlen : y 1 - x 1 ≤ L := by linarith [hy.2.2, hx.2.1]
          have hnn : 0 ≤ ∫ s in (x 1)..(y 1), w₁ ![y 0, s] ^ 2 :=
            intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
          nlinarith
      rwa [intervalIntegral.integral_of_le (by linarith : a₁ ≤ a₁ + L),
        integral_Ioc_eq_integral_Ioo] at hcs
    nlinarith
  -- Integrate the pointwise bound over x ∈ Q and y ∈ Q
  let A : (Fin 2 → ℝ) → ℝ := fun x => ∫ t in Ioo a₀ (a₀ + L), w₀ ![t, x 1] ^ 2 ∂volume
  let B : (Fin 2 → ℝ) → ℝ := fun y => ∫ s in Ioo a₁ (a₁ + L), w₁ ![y 0, s] ^ 2 ∂volume
  have hw0_sq_int : IntegrableOn (fun x => w₀ x ^ 2) Q volume :=
    hint_on (fun x => w₀ x ^ 2) (hw₀.pow 2)
  have hw1_sq_int : IntegrableOn (fun x => w₁ x ^ 2) Q volume :=
    hint_on (fun x => w₁ x ^ 2) (hw₁.pow 2)
  have hw_sq_int : IntegrableOn (fun x => w x ^ 2) Q volume :=
    hint_on (fun x => w x ^ 2) (hw.pow 2)
  have hA_int : IntegrableOn A Q volume := by
    have hcontA : Continuous A := by
      let FA : ℝ → ℝ → ℝ := fun x₁ t => w₀ ![t, x₁] ^ 2
      have hcomp : Continuous (Function.uncurry FA) :=
        (hw₀.comp (continuous_pi fun i => match i with | 0 => continuous_snd | 1 => continuous_fst)).pow 2
      have hA_eq : A = fun x => ∫ t in a₀..(a₀ + L), FA (x 1) t := by
        ext x; simp only [A, FA]; rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      rw [hA_eq]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp a₀ (a₀ + L)).comp
        (continuous_apply 1)
    exact hint_on A hcontA
  have hB_int : IntegrableOn B Q volume := by
    have hcontB : Continuous B := by
      let FB : ℝ → ℝ → ℝ := fun y₀ s => w₁ ![y₀, s] ^ 2
      have hcomp : Continuous (Function.uncurry FB) :=
        (hw₁.comp (continuous_pi fun i => match i with | 0 => continuous_fst | 1 => continuous_snd)).pow 2
      have hB_eq : B = fun y => ∫ s in a₁..(a₁ + L), FB (y 0) s := by
        ext y; simp only [B, FB]; rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      rw [hB_eq]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp a₁ (a₁ + L)).comp
        (continuous_apply 0)
    exact hint_on B hcontB
  -- Compute ∫_Q A = L * ∫_Q w₀² and ∫_Q B = L * ∫_Q w₁²
  have hIntA : ∫ x in Q, A x ∂volume = L * ∫ x in Q, w₀ x ^ 2 ∂volume := by
    rw [setIntegral_sqSet_eq_iterated hA_int, setIntegral_sqSet_eq_iterated hw0_sq_int]
    have hconst : ∀ x₀ : ℝ,
        (∫ x₁ in Ioo a₁ (a₁ + L), A ![x₀, x₁] ∂volume) =
        ∫ x₁ in Ioo a₁ (a₁ + L), ∫ t in Ioo a₀ (a₀ + L), w₀ ![t, x₁] ^ 2 ∂volume ∂volume := by
      intro x₀; simp [A]
    simp_rw [hconst]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.toReal_ofReal hL.le]
    congr 1
    have hprod_int : Integrable (fun p : ℝ × ℝ => w₀ ![p.1, p.2] ^ 2)
        ((volume.restrict (Ioo a₀ (a₀ + L))).prod (volume.restrict (Ioo a₁ (a₁ + L)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      let e := MeasurableEquiv.finTwoArrow (α := ℝ)
      have hmp := volume_preserving_finTwoArrow ℝ
      have h1 := hw0_sq_int
      have hpre : Q = e ⁻¹' (Ioo a₀ (a₀ + L) ×ˢ Ioo a₁ (a₁ + L)) := by ext z; simp [Q, sqSet, e]
      have hcomp : (fun z => w₀ z ^ 2) = (fun p : ℝ × ℝ => w₀ ![p.1, p.2] ^ 2) ∘ e := by
        ext z; congr 2; ext i; match i with | 0 => rfl | 1 => rfl
      rw [hpre, hcomp] at h1
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp h1
    exact (integral_integral_swap hprod_int).symm
  have hIntB : ∫ y in Q, B y ∂volume = L * ∫ y in Q, w₁ y ^ 2 ∂volume := by
    rw [setIntegral_sqSet_eq_iterated hB_int, setIntegral_sqSet_eq_iterated hw1_sq_int]
    have hconst : ∀ x₀ : ℝ,
        (∫ x₁ in Ioo a₁ (a₁ + L), B ![x₀, x₁] ∂volume) =
        L * ∫ s in Ioo a₁ (a₁ + L), w₁ ![x₀, s] ^ 2 ∂volume := by
      intro x₀
      simp only [B, Matrix.cons_val_zero]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
        ENNReal.toReal_ofReal hL.le]
    simp_rw [hconst]
    rw [integral_const_mul]
  -- Integrate hpt over y ∈ Q first, then over x ∈ Q
  have hstep_y : ∀ x ∈ Q,
      ∫ y in Q, (w x - w y) ^ 2 ∂volume ≤
        2 * L ^ 3 * A x + 2 * L ^ 2 * ∫ y in Q, w₁ y ^ 2 ∂volume := by
    intro x hx
    have hconst_A : IntegrableOn (fun _ : Fin 2 → ℝ => 2 * L * A x) Q volume :=
      integrableOn_const (hs := hQ_fin.ne)
    have hB_mul : IntegrableOn (fun y => 2 * L * B y) Q volume := hB_int.const_mul (2 * L)
    have hle := setIntegral_mono_on
      (hint_on (fun y => (w x - w y) ^ 2) ((continuous_const.sub hw).pow 2))
      (hconst_A.add hB_mul) hQ_meas (fun y hy => hpt x hx y hy)
    dsimp only [Pi.add_apply] at hle
    rw [integral_add hconst_A hB_mul,
      setIntegral_const, smul_eq_mul, Measure.real, hQ_vol, integral_const_mul, hIntB] at hle
    linarith
  have hLHS_y : ∀ x : Fin 2 → ℝ,
      ∫ y in Q, (w x - w y) ^ 2 ∂volume =
        L ^ 2 * w x ^ 2 - 2 * w x * (∫ y in Q, w y ∂volume) + ∫ y in Q, w y ^ 2 ∂volume := by
    intro x
    have hc1 : IntegrableOn (fun _ : Fin 2 → ℝ => w x ^ 2) Q volume :=
      integrableOn_const (hs := hQ_fin.ne)
    have hlin : IntegrableOn (fun y => 2 * w x * w y) Q volume := (hint_on w hw).const_mul (2 * w x)
    have hsub1 : IntegrableOn (fun y => w x ^ 2 - 2 * w x * w y) Q volume := hc1.sub hlin
    have hexp : (fun y => (w x - w y) ^ 2) = fun y => (w x ^ 2 - 2 * w x * w y) + w y ^ 2 := by
      ext y; ring
    rw [hexp, integral_add hsub1 hw_sq_int, integral_sub hc1 hlin,
      setIntegral_const, smul_eq_mul, Measure.real, hQ_vol, integral_const_mul]
  have hI1 : IntegrableOn (fun x => L ^ 2 * w x ^ 2) Q volume := hw_sq_int.const_mul (L ^ 2)
  have hI2 : IntegrableOn (fun x => 2 * w x * ∫ y in Q, w y ∂volume) Q volume :=
    ((hint_on w hw).const_mul 2).mul_const _
  have hI3 : IntegrableOn (fun _ : Fin 2 → ℝ => ∫ y in Q, w y ^ 2 ∂volume) Q volume :=
    integrableOn_const (hs := hQ_fin.ne)
  have hR1 : IntegrableOn (fun x => 2 * L ^ 3 * A x) Q volume := hA_int.const_mul (2 * L ^ 3)
  have hR2 : IntegrableOn (fun _ : Fin 2 → ℝ => 2 * L ^ 2 * ∫ y in Q, w₁ y ^ 2 ∂volume) Q volume :=
    integrableOn_const (hs := hQ_fin.ne)
  have hstep_x :
      ∫ x in Q, (L ^ 2 * w x ^ 2 - 2 * w x * (∫ y in Q, w y ∂volume) + ∫ y in Q, w y ^ 2 ∂volume) ∂volume ≤
      ∫ x in Q, (2 * L ^ 3 * A x + 2 * L ^ 2 * ∫ y in Q, w₁ y ^ 2 ∂volume) ∂volume := by
    refine setIntegral_mono_on ((hI1.sub hI2).add hI3) (hR1.add hR2) hQ_meas fun x hx => ?_
    rw [← hLHS_y x]; exact hstep_y x hx
  -- Evaluate both sides of hstep_x
  have hLHS_eval :
      ∫ x in Q, (L ^ 2 * w x ^ 2 - 2 * w x * (∫ y in Q, w y ∂volume) + ∫ y in Q, w y ^ 2 ∂volume) ∂volume =
      2 * L ^ 2 * ∫ x in Q, (w x - avg) ^ 2 ∂volume := by
    have hI12 : IntegrableOn (fun x => L ^ 2 * w x ^ 2 - 2 * w x * ∫ y in Q, w y ∂volume) Q volume :=
      hI1.sub hI2
    rw [integral_add hI12 hI3, integral_sub hI1 hI2,
      integral_const_mul, integral_mul_const, setIntegral_const, smul_eq_mul, Measure.real, hQ_vol]
    have hc_avg : IntegrableOn (fun _ : Fin 2 → ℝ => avg ^ 2) Q volume :=
      integrableOn_const (hs := hQ_fin.ne)
    have hlin_avg : IntegrableOn (fun x => 2 * avg * w x) Q volume := (hint_on w hw).const_mul (2 * avg)
    have hws_avg : IntegrableOn (fun x => w x ^ 2 - 2 * avg * w x) Q volume := hw_sq_int.sub hlin_avg
    have hexp_var : (fun x => (w x - avg) ^ 2) = fun x => (w x ^ 2 - 2 * avg * w x) + avg ^ 2 := by
      ext x; ring
    rw [hexp_var, integral_add hws_avg hc_avg,
      integral_sub hw_sq_int hlin_avg,
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hQ_vol]
    have havg : L ^ 2 * avg = ∫ y in Q, w y ∂volume := mul_div_cancel₀ _ hL2_pos.ne'
    rw [integral_const_mul (2 * avg)]
    linear_combination 2 * (∫ y in Q, w y ∂volume) * havg - 2 * L ^ 2 * avg * havg
  have hRHS_eval :
      ∫ x in Q, (2 * L ^ 3 * A x + 2 * L ^ 2 * ∫ y in Q, w₁ y ^ 2 ∂volume) ∂volume =
      2 * L ^ 4 * ∫ x in Q, (w₀ x ^ 2 + w₁ x ^ 2) ∂volume := by
    rw [integral_add hR1 hR2, integral_const_mul, hIntA, setIntegral_const, smul_eq_mul,
      Measure.real, hQ_vol, integral_add hw0_sq_int hw1_sq_int]
    ring
  rw [hLHS_eval, hRHS_eval] at hstep_x
  have hgrad_nn : 0 ≤ ∫ x in Q, (w₀ x ^ 2 + w₁ x ^ 2) ∂volume :=
    setIntegral_nonneg hQ_meas fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hL4 : 2 * L ^ 4 * ∫ x in Q, (w₀ x ^ 2 + w₁ x ^ 2) ∂volume ≤
      2 * L ^ 2 * (2 * L ^ 2 * ∫ x in Q, (w₀ x ^ 2 + w₁ x ^ 2) ∂volume) := by
    have hpow : 0 ≤ 2 * L ^ 4 := by positivity
    nlinarith
  exact le_of_mul_le_mul_left (le_trans hstep_x hL4) (by positivity)

/-- Partition a square `Q = sqSet a₀ a₁ L` into `N × N` disjoint sub-squares of side `h = L / N`
covering `Q` up to a null set. -/
lemma integral_sqSet_eq_sum_subsquares {a₀ a₁ L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f (sqSet a₀ a₁ L) volume) :
    let h := L / (N : ℝ)
    ∫ x in sqSet a₀ a₁ L, f x ∂volume =
      ∑ p : Fin N, ∑ q : Fin N,
        ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, f x ∂volume := by
  intro h
  have hh : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
  let S : Fin N × Fin N → Set (Fin 2 → ℝ) :=
    fun pq => sqSet (a₀ + (pq.1 : ℝ) * h) (a₁ + (pq.2 : ℝ) * h) h
  have hS_meas : ∀ pq, MeasurableSet (S pq) := fun pq => measurableSet_sqSet _ _ _
  have hS_sub : ∀ pq, S pq ⊆ sqSet a₀ a₁ L := by
    intro ⟨p, q⟩ x hx
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hp1 : ((p : ℝ) + 1) * h ≤ L := by
      have hpN : ((p : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast p.isLt
      calc ((p : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpN hh.le
        _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
    have hq1 : ((q : ℝ) + 1) * h ≤ L := by
      have hqN : ((q : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast q.isLt
      calc ((q : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hqN hh.le
        _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
    refine ⟨⟨by nlinarith [hx.1.1], by linarith [hx.1.2]⟩,
            ⟨by nlinarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hS_disj : Pairwise (fun pq₁ pq₂ => Disjoint (S pq₁) (S pq₂)) := by
    intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases hp : p₁ = p₂
    · subst hp
      have hq : q₁ ≠ q₂ := fun hq => hne (by subst hq; rfl)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hq) with hlt | hlt
      · have hle : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [hx₁.2.2, hx₂.2.1]
      · have hle : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hlt
        nlinarith [hx₂.2.2, hx₁.2.1]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hp) with hlt | hlt
      · have hle : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [hx₁.1.2, hx₂.1.1]
      · have hle : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast hlt
        nlinarith [hx₂.1.2, hx₁.1.1]
  -- Measure of the union equals measure of sqSet a₀ a₁ L, so the difference is null
  have hU_sub : (⋃ pq : Fin N × Fin N, S pq) ⊆ sqSet a₀ a₁ L := Set.iUnion_subset hS_sub
  have hvol_U : volume (⋃ pq : Fin N × Fin N, S pq) = volume (sqSet a₀ a₁ L) := by
    rw [measure_iUnion hS_disj hS_meas]
    simp_rw [S, volume_sqSet hh]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [volume_sqSet hL]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [h, Nat.cast_mul]
    field_simp [hNne]
  have hdiff_zero : volume (sqSet a₀ a₁ L \ ⋃ pq, S pq) = 0 := by
    have hmeasU : MeasurableSet (⋃ pq, S pq) := MeasurableSet.iUnion hS_meas
    rw [measure_sdiff hU_sub hmeasU.nullMeasurableSet
      (lt_of_le_of_lt (measure_mono hU_sub) (volume_sqSet_lt_top hL)).ne, hvol_U, tsub_self]
  have hae_eq : (sqSet a₀ a₁ L : Set (Fin 2 → ℝ)) =ᵐ[volume] ⋃ pq, S pq := by
    rw [ae_eq_set]
    exact ⟨hdiff_zero, by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]⟩
  rw [setIntegral_congr_set hae_eq]
  rw [integral_iUnion_fintype hS_meas hS_disj (fun pq => hf.mono_set (hS_sub pq))]
  rw [Fintype.sum_prod_type]

/-- Dyadic-square Poincaré inequality for a weak `W^{1,2}` function on a compactly contained square. -/
lemma weak_dyadic_poincare {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {a₀ a₁ L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hsub : closedSq (a₀ - δ) (a₁ - δ) (L + 2 * δ) ⊆ Ω)
    {u v₀ v₁ : (Fin 2 → ℝ) → ℝ}
    (hv₀ : IsWeakDerivOn Ω u 0 v₀) (hv₁ : IsWeakDerivOn Ω u 1 v₁)
    {N : ℕ} (hN : 0 < N) :
    let h := L / (N : ℝ)
    ∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume ≤
      2 * h ^ 2 * (∫ x in Ω, v₀ x ^ 2 ∂volume + ∫ x in Ω, v₁ x ^ 2 ∂volume) +
      ∑ p : Fin N, ∑ q : Fin N,
        (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, u x ∂volume) ^ 2 := by
  intro h
  have hh : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
  have hQ_sub_Ω : sqSet a₀ a₁ L ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have huExt : MemLp (Ω.indicator u) 2 (volume : Measure (Fin 2 → ℝ)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hv₀.1
  have hv0Ext : MemLp (Ω.indicator v₀) 2 (volume : Measure (Fin 2 → ℝ)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hv₀.2.1
  have hv1Ext : MemLp (Ω.indicator v₁) 2 (volume : Measure (Fin 2 → ℝ)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hv₁.2.1
  -- For k large enough so ε_k = 1/(k+1) < δ, prove the bound for u_k = mollify ε_k (Ω.indicator u)
  let ε : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let uM : ℕ → (Fin 2 → ℝ) → ℝ := fun k => mollify (ε k) (Ω.indicator u)
  let v0M : ℕ → (Fin 2 → ℝ) → ℝ := fun k => mollify (ε k) (Ω.indicator v₀)
  let v1M : ℕ → (Fin 2 → ℝ) → ℝ := fun k => mollify (ε k) (Ω.indicator v₁)
  have hbound_k : ∀ k : ℕ, ε k < δ →
      ∫ x in sqSet a₀ a₁ L, uM k x ^ 2 ∂volume ≤
        2 * h ^ 2 * (∫ x in Ω, v₀ x ^ 2 ∂volume + ∫ x in Ω, v₁ x ^ 2 ∂volume) +
        ∑ p : Fin N, ∑ q : Fin N,
          (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume) ^ 2 := by
    intro k hkδ
    have hε : 0 < ε k := by positivity
    have hcont_u : Continuous (uM k) := continuous_mollify hε huExt
    have hcont_v0 : Continuous (v0M k) := continuous_mollify hε hv0Ext
    have hcont_v1 : Continuous (v1M k) := continuous_mollify hε hv1Ext
    have hQ_int : IntegrableOn (fun x => uM k x ^ 2) (sqSet a₀ a₁ L) volume :=
      ((hcont_u.pow 2).continuousOn.integrableOn_compact (isCompact_closedSq a₀ a₁ L)).mono_set
        (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
    rw [integral_sqSet_eq_sum_subsquares hL hN hQ_int]
    -- On each sub-square Q_{p,q}, apply smooth_poincare_sqSet
    have hsub_le : ∀ p q : Fin N,
        let Qpq := sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h
        ∫ x in Qpq, uM k x ^ 2 ∂volume ≤
          2 * h ^ 2 * ∫ x in Qpq, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume +
          (1 / h ^ 2) * (∫ x in Qpq, uM k x ∂volume) ^ 2 := by
      intro p q Qpq
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hp1 : ((p : ℝ) + 1) * h ≤ L := by
        have hpN : ((p : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast p.isLt
        calc ((p : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hpN hh.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
      have hq1 : ((q : ℝ) + 1) * h ≤ L := by
        have hqN : ((q : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast q.isLt
        calc ((q : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hqN hh.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
      have hball_in : ∀ z ∈ closedSq (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h,
          Metric.closedBall z (ε k) ⊆ Ω := by
        intro z hz y hy
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le] at hy
        have h0 := abs_le.mp (by simpa [Real.norm_eq_abs] using hy 0)
        have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hy 1)
        exact hsub ⟨⟨by nlinarith [hz.1.1, h0.1], by linarith [hz.1.2, h0.2]⟩,
                    ⟨by nlinarith [hz.2.1, h1.1], by linarith [hz.2.2, h1.2]⟩⟩
      have hpoinc := smooth_poincare_sqSet hh hcont_u hcont_v0 hcont_v1
        (fun x hx t ht => hasDerivAt_mollify_update_on hΩ hε hv₀
          (hball_in _ ⟨by simpa using ht, by simpa using hx.2⟩))
        (fun x hx t ht => hasDerivAt_mollify_update_on hΩ hε hv₁
          (hball_in _ ⟨by simpa using hx.1, by simpa using ht⟩))
      set avg := (∫ x in Qpq, uM k x ∂volume) / h ^ 2
      have hQpq_fin : volume Qpq < ⊤ := volume_sqSet_lt_top hh
      have hQpq_vol : (volume Qpq).toReal = h ^ 2 := volume_sqSet_real hh
      have hint_u : IntegrableOn (uM k) Qpq volume :=
        (hcont_u.continuousOn.integrableOn_compact (isCompact_closedSq _ _ _)).mono_set
          (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
      have hint_u2 : IntegrableOn (fun x => uM k x ^ 2) Qpq volume :=
        ((hcont_u.pow 2).continuousOn.integrableOn_compact (isCompact_closedSq _ _ _)).mono_set
          (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
      have hvar_eq : ∫ x in Qpq, (uM k x - avg) ^ 2 ∂volume =
          (∫ x in Qpq, uM k x ^ 2 ∂volume) - (1 / h ^ 2) * (∫ x in Qpq, uM k x ∂volume) ^ 2 := by
        have hlin : IntegrableOn (fun x => 2 * avg * uM k x) Qpq volume := hint_u.const_mul (2 * avg)
        have hc : IntegrableOn (fun _ : Fin 2 → ℝ => avg ^ 2) Qpq volume :=
          integrableOn_const (hs := hQpq_fin.ne)
        have hsub : IntegrableOn (fun x => uM k x ^ 2 - 2 * avg * uM k x) Qpq volume := hint_u2.sub hlin
        have hexp : (fun x => (uM k x - avg) ^ 2) = fun x => (uM k x ^ 2 - 2 * avg * uM k x) + avg ^ 2 := by
          ext x; ring
        rw [hexp, integral_add hsub hc, integral_sub hint_u2 hlin,
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hQpq_vol]
        have hh2ne : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
        simp only [avg]
        field_simp [hh2ne]
        ring
      linarith
    have hsum_step :
        ∑ p : Fin N, ∑ q : Fin N, ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ^ 2 ∂volume ≤
        2 * h ^ 2 * (∑ p : Fin N, ∑ q : Fin N,
          ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume) +
        ∑ p : Fin N, ∑ q : Fin N,
          (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume) ^ 2 := by
      have h1 : ∀ p : Fin N,
          ∑ q : Fin N, ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ^ 2 ∂volume ≤
          2 * h ^ 2 * (∑ q : Fin N,
            ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume) +
          ∑ q : Fin N,
            (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume) ^ 2 := by
        intro p
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun q _ => hsub_le p q
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => h1 p
    -- Recombine sum of sub-square gradient integrals into Q, then ≤ ∫ ℝ² ≤ ∫ Ω
    have hv_intQ : IntegrableOn (fun x => v0M k x ^ 2 + v1M k x ^ 2) (sqSet a₀ a₁ L) volume :=
      (((hcont_v0.pow 2).add (hcont_v1.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedSq a₀ a₁ L)).mono_set
        (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
    have hrecomb := integral_sqSet_eq_sum_subsquares hL hN hv_intQ
    change ∫ x in sqSet a₀ a₁ L, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume =
        ∑ p : Fin N, ∑ q : Fin N,
          ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume at hrecomb
    rw [← hrecomb] at hsum_step
    have hv0_int : Integrable (fun x => v0M k x ^ 2) volume := by
      have hm := memLp_mollify hε hv0Ext
      exact (hm.integrable_mul hm).congr (Eventually.of_forall fun _ => by simp only [v0M, Pi.mul_apply, sq])
    have hv1_int : Integrable (fun x => v1M k x ^ 2) volume := by
      have hm := memLp_mollify hε hv1Ext
      exact (hm.integrable_mul hm).congr (Eventually.of_forall fun _ => by simp only [v1M, Pi.mul_apply, sq])
    have hQ_le_univ : ∫ x in sqSet a₀ a₁ L, (v0M k x ^ 2 + v1M k x ^ 2) ∂volume ≤
        (∫ x : Fin 2 → ℝ, v0M k x ^ 2) + (∫ x : Fin 2 → ℝ, v1M k x ^ 2) := by
      rw [← integral_add hv0_int hv1_int]
      exact setIntegral_le_integral (hv0_int.add hv1_int)
        (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hmol_le0 : ∫ x : Fin 2 → ℝ, v0M k x ^ 2 ≤ ∫ x in Ω, v₀ x ^ 2 ∂volume := by
      calc ∫ x, v0M k x ^ 2 ≤ ∫ x, (Ω.indicator v₀ x) ^ 2 := integral_sq_mollify_le hε hv0Ext
        _ = ∫ x in Ω, v₀ x ^ 2 ∂volume := by
            rw [← integral_indicator hΩ.measurableSet]
            congr 1; ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    have hmol_le1 : ∫ x : Fin 2 → ℝ, v1M k x ^ 2 ≤ ∫ x in Ω, v₁ x ^ 2 ∂volume := by
      calc ∫ x, v1M k x ^ 2 ≤ ∫ x, (Ω.indicator v₁ x) ^ 2 := integral_sq_mollify_le hε hv1Ext
        _ = ∫ x in Ω, v₁ x ^ 2 ∂volume := by
            rw [← integral_indicator hΩ.measurableSet]
            congr 1; ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    change ∑ p : Fin N, ∑ q : Fin N,
        ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ^ 2 ∂volume ≤ _
    nlinarith [sq_nonneg h]
  -- Pass to the limit k → ∞ using tendsto_eLpNorm_mollify
  have htend_eLp := tendsto_eLpNorm_mollify huExt
  have htend_set_sq : ∀ S : Set (Fin 2 → ℝ), MeasurableSet S → S ⊆ Ω →
      Tendsto (fun k => ∫ x in S, (uM k x - u x) ^ 2 ∂volume) atTop (𝓝 0) := by
    intro S hS_meas hS_sub
    have hle : ∀ k, ∫ x in S, (uM k x - u x) ^ 2 ∂volume ≤
        (eLpNorm (fun x => uM k x - Ω.indicator u x) 2 volume).toReal ^ 2 := by
      intro k
      have hε : 0 < ε k := by positivity
      have hdiff_mem : MemLp (fun x => uM k x - Ω.indicator u x) 2 volume :=
        (memLp_mollify hε huExt).sub huExt
      have hsq_int : Integrable (fun x => (uM k x - Ω.indicator u x) ^ 2) volume :=
        (hdiff_mem.integrable_mul hdiff_mem).congr (Eventually.of_forall fun _ => by simp [sq])
      have h1 : ∫ x in S, (uM k x - u x) ^ 2 ∂volume =
          ∫ x in S, (uM k x - Ω.indicator u x) ^ 2 ∂volume := by
        refine setIntegral_congr_fun hS_meas fun x hx => by rw [Set.indicator_of_mem (hS_sub hx)]
      rw [h1]
      calc ∫ x in S, (uM k x - Ω.indicator u x) ^ 2 ∂volume
          ≤ ∫ x : Fin 2 → ℝ, (uM k x - Ω.indicator u x) ^ 2 :=
            setIntegral_le_integral hsq_int (Eventually.of_forall fun _ => sq_nonneg _)
        _ = (eLpNorm (fun x => uM k x - Ω.indicator u x) 2 volume).toReal ^ 2 := by
            have := l2_integral_sq_eq_norm_sq (Ω := Set.univ) (by simpa using hdiff_mem)
            simp only [Measure.restrict_univ] at this
            rw [this, Lp.norm_toLp, Measure.restrict_univ]
    refine squeeze_zero (fun k => setIntegral_nonneg hS_meas fun _ _ => sq_nonneg _) hle ?_
    have ht0 : Tendsto (fun k => (eLpNorm (fun x => uM k x - Ω.indicator u x) 2 volume).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp
      simpa [Function.comp_def, uM, ε] using h
    simpa using ht0.pow 2
  -- From ∫_S (uM k - u)² → 0, deduce ∫_S uM k ^ 2 → ∫_S u ^ 2 and ∫_S uM k → ∫_S u
  have htend_sq_Q : Tendsto (fun k => ∫ x in sqSet a₀ a₁ L, uM k x ^ 2 ∂volume) atTop
      (𝓝 (∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume)) := by
    have hdiff0 := htend_set_sq (sqSet a₀ a₁ L) (measurableSet_sqSet a₀ a₁ L) hQ_sub_Ω
    have huQ : MemLp u 2 (volume.restrict (sqSet a₀ a₁ L)) :=
      hv₀.1.mono_measure (Measure.restrict_mono hQ_sub_Ω le_rfl)
    have hcs : ∀ k, |∫ x in sqSet a₀ a₁ L, uM k x ^ 2 ∂volume - ∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume| ≤
        Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) *
          (Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) +
           2 * Real.sqrt (∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume)) := by
      intro k
      have hε : 0 < ε k := by positivity
      have huMk : MemLp (uM k) 2 (volume.restrict (sqSet a₀ a₁ L)) :=
        (memLp_mollify hε huExt).mono_measure Measure.restrict_le_self
      have hd : MemLp (fun x => uM k x - u x) 2 (volume.restrict (sqSet a₀ a₁ L)) := huMk.sub huQ
      have hint_d2 : IntegrableOn (fun x => (uM k x - u x) ^ 2) (sqSet a₀ a₁ L) volume :=
        integrableOn_sq_of_memLp hd
      have hint_u2 : IntegrableOn (fun x => u x ^ 2) (sqSet a₀ a₁ L) volume :=
        integrableOn_sq_of_memLp huQ
      have hint_du : IntegrableOn (fun x => (uM k x - u x) * u x) (sqSet a₀ a₁ L) volume :=
        integrableOn_mul_of_memLp hd huQ
      have halg : ∫ x in sqSet a₀ a₁ L, uM k x ^ 2 ∂volume - ∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume =
          ∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume +
          2 * ∫ x in sqSet a₀ a₁ L, (uM k x - u x) * u x ∂volume := by
        have hint_mk2 : IntegrableOn (fun x => uM k x ^ 2) (sqSet a₀ a₁ L) volume :=
          integrableOn_sq_of_memLp huMk
        rw [← integral_sub hint_mk2 hint_u2, ← integral_const_mul,
          ← integral_add hint_d2 (hint_du.const_mul 2)]
        congr 1; ext x; ring
      rw [halg]
      have hcs_in : |∫ x in sqSet a₀ a₁ L, (uM k x - u x) * u x ∂volume| ≤
          Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) *
          Real.sqrt (∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume) := by
        have hin := abs_real_inner_le_norm (hd.toLp (fun x => uM k x - u x)) (huQ.toLp u)
        have h1 : inner ℝ (hd.toLp (fun x => uM k x - u x)) (huQ.toLp u) =
            ∫ x in sqSet a₀ a₁ L, (uM k x - u x) * u x ∂volume := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hd.coeFn_toLp, huQ.coeFn_toLp] with x hx1 hx2
          simp only [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
        have h2 : ‖hd.toLp (fun x => uM k x - u x)‖ =
            Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) := by
          rw [l2_integral_sq_eq_norm_sq hd, Real.sqrt_sq (norm_nonneg _)]
        have h3 : ‖huQ.toLp u‖ = Real.sqrt (∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume) := by
          rw [l2_integral_sq_eq_norm_sq huQ, Real.sqrt_sq (norm_nonneg _)]
        rwa [h1, h2, h3] at hin
      have hnn : 0 ≤ ∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume :=
        setIntegral_nonneg (measurableSet_sqSet _ _ _) fun _ _ => sq_nonneg _
      have hsq_rt : Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) *
          Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) =
          ∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume := Real.mul_self_sqrt hnn
      have htri := abs_add_le (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume)
        (2 * ∫ x in sqSet a₀ a₁ L, (uM k x - u x) * u x ∂volume)
      rw [abs_of_nonneg hnn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      nlinarith
    rw [Metric.tendsto_atTop]
    intro η hη
    have ht_rhs : Tendsto (fun k =>
        Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) *
          (Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume) +
           2 * Real.sqrt (∫ x in sqSet a₀ a₁ L, u x ^ 2 ∂volume))) atTop (𝓝 0) := by
      have hrt : Tendsto (fun k => Real.sqrt (∫ x in sqSet a₀ a₁ L, (uM k x - u x) ^ 2 ∂volume))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hdiff0
      simpa using hrt.mul (hrt.add tendsto_const_nhds)
    rw [Metric.tendsto_atTop] at ht_rhs
    obtain ⟨K0, hK0⟩ := ht_rhs η hη
    refine ⟨K0, fun k hk => ?_⟩
    have h1 := hK0 k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hcs k) h1
  have htend_int_sub : ∀ p q : Fin N,
      Tendsto (fun k => ∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume)
        atTop (𝓝 (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, u x ∂volume)) := by
    intro p q
    let Qpq := sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h
    have : IsFiniteMeasure (volume.restrict Qpq) := ⟨by simpa using volume_sqSet_lt_top hh⟩
    have hQpq_sub : Qpq ⊆ Ω := fun x hx => by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hp1 : ((p : ℝ) + 1) * h ≤ L := by
        have hpN : ((p : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast p.isLt
        calc ((p : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hpN hh.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
      have hq1 : ((q : ℝ) + 1) * h ≤ L := by
        have hqN : ((q : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast q.isLt
        calc ((q : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hqN hh.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')
      exact hQ_sub_Ω ⟨⟨by nlinarith [hx.1.1], by linarith [hx.1.2]⟩,
                      ⟨by nlinarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hdiff0 := htend_set_sq Qpq (measurableSet_sqSet _ _ _) hQpq_sub
    have h1_mem : MemLp (fun _ : Fin 2 → ℝ => (1 : ℝ)) 2 (volume.restrict Qpq) :=
      memLp_const (1 : ℝ) (μ := volume.restrict Qpq)
    have hcs : ∀ k, |∫ x in Qpq, uM k x ∂volume - ∫ x in Qpq, u x ∂volume| ≤
        Real.sqrt (∫ x in Qpq, (uM k x - u x) ^ 2 ∂volume) * h := by
      intro k
      have hε : 0 < ε k := by positivity
      have huMk : MemLp (uM k) 2 (volume.restrict Qpq) :=
        (memLp_mollify hε huExt).mono_measure Measure.restrict_le_self
      have huQ : MemLp u 2 (volume.restrict Qpq) :=
        hv₀.1.mono_measure (Measure.restrict_mono hQpq_sub le_rfl)
      have hd : MemLp (fun x => uM k x - u x) 2 (volume.restrict Qpq) := huMk.sub huQ
      have hsub_eq : ∫ x in Qpq, uM k x ∂volume - ∫ x in Qpq, u x ∂volume =
          ∫ x in Qpq, (uM k x - u x) * 1 ∂volume := by
        simp only [mul_one]
        exact (integral_sub (huMk.integrable one_le_two) (huQ.integrable one_le_two)).symm
      rw [hsub_eq]
      have hin := abs_real_inner_le_norm (hd.toLp (fun x => uM k x - u x)) (h1_mem.toLp (fun _ => 1))
      have h1 : inner ℝ (hd.toLp (fun x => uM k x - u x)) (h1_mem.toLp (fun _ => 1)) =
          ∫ x in Qpq, (uM k x - u x) * 1 ∂volume := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hd.coeFn_toLp, h1_mem.coeFn_toLp] with x hx1 hx2
        simp only [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      have h2 : ‖hd.toLp (fun x => uM k x - u x)‖ =
          Real.sqrt (∫ x in Qpq, (uM k x - u x) ^ 2 ∂volume) := by
        rw [l2_integral_sq_eq_norm_sq hd, Real.sqrt_sq (norm_nonneg _)]
      have h3 : ‖h1_mem.toLp (fun _ => 1)‖ = h := by
        have := l2_integral_sq_eq_norm_sq h1_mem
        simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at this
        rw [show (volume Qpq).toReal = h ^ 2 from volume_sqSet_real hh] at this
        have hsq : ‖h1_mem.toLp (fun _ => 1)‖ ^ 2 = h ^ 2 := this.symm
        nlinarith [norm_nonneg (h1_mem.toLp (fun _ => 1))]
      rwa [h1, h2, h3] at hin
    rw [Metric.tendsto_atTop]
    intro η hη
    have ht_rhs : Tendsto (fun k => Real.sqrt (∫ x in Qpq, (uM k x - u x) ^ 2 ∂volume) * h)
        atTop (𝓝 0) := by
      have hrt : Tendsto (fun k => Real.sqrt (∫ x in Qpq, (uM k x - u x) ^ 2 ∂volume))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hdiff0
      simpa using hrt.mul tendsto_const_nhds
    rw [Metric.tendsto_atTop] at ht_rhs
    obtain ⟨K0, hK0⟩ := ht_rhs η hη
    refine ⟨K0, fun k hk => ?_⟩
    have h1 := hK0 k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hcs k) h1
  -- Conclude via le_of_tendsto_of_tendsto
  have htend_rhs : Tendsto (fun k =>
      2 * h ^ 2 * (∫ x in Ω, v₀ x ^ 2 ∂volume + ∫ x in Ω, v₁ x ^ 2 ∂volume) +
      ∑ p : Fin N, ∑ q : Fin N,
        (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume) ^ 2)
      atTop (𝓝 (2 * h ^ 2 * (∫ x in Ω, v₀ x ^ 2 ∂volume + ∫ x in Ω, v₁ x ^ 2 ∂volume) +
      ∑ p : Fin N, ∑ q : Fin N,
        (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, u x ∂volume) ^ 2)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_)
    exact tendsto_const_nhds.mul ((htend_int_sub p q).pow 2)
  have hev_le : ∀ᶠ k in atTop,
      ∫ x in sqSet a₀ a₁ L, uM k x ^ 2 ∂volume ≤
      2 * h ^ 2 * (∫ x in Ω, v₀ x ^ 2 ∂volume + ∫ x in Ω, v₁ x ^ 2 ∂volume) +
      ∑ p : Fin N, ∑ q : Fin N,
        (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h, uM k x ∂volume) ^ 2 := by
    obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [Filter.eventually_ge_atTop K0] with k hk
    refine hbound_k k ?_
    have hk' : 1 / δ < (k + 1 : ℝ) := by
      have : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    simp only [ε]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    rwa [div_lt_iff₀ hδ, mul_comm] at hk'
  exact le_of_tendsto_of_tendsto htend_sq_Q htend_rhs hev_le

/-- Local Rellich–Kondrachov: a weakly convergent sequence in `W^{1,2}(Ω)` converges strongly in
`L²(Q)` on every compactly contained open square `Q Subset Ω`. -/
lemma rellich_on_square {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {a₀ a₁ L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hsub : closedSq (a₀ - δ) (a₁ - δ) (L + 2 * δ) ⊆ Ω)
    {u : ℕ → (Fin 2 → ℝ) → ℝ} {v₀ v₁ : ℕ → (Fin 2 → ℝ) → ℝ}
    {u₀ w₀ w₁ : (Fin 2 → ℝ) → ℝ}
    (hv₀ : ∀ n, IsWeakDerivOn Ω (u n) 0 (v₀ n))
    (hv₁ : ∀ n, IsWeakDerivOn Ω (u n) 1 (v₁ n))
    (hw₀ : IsWeakDerivOn Ω u₀ 0 w₀)
    (hw₁ : IsWeakDerivOn Ω u₀ 1 w₁)
    (hu_weak : WeaklyConvergesL2On Ω u u₀)
    (hv₀_weak : WeaklyConvergesL2On Ω v₀ w₀)
    (hv₁_weak : WeaklyConvergesL2On Ω v₁ w₁) :
    Tendsto (fun n => ∫ x in sqSet a₀ a₁ L, (u n x - u₀ x) ^ 2 ∂volume) atTop (𝓝 0) := by
  have hQ_sub_Ω : sqSet a₀ a₁ L ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := weaklyConvergesL2On_bounded hv₀_weak
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := weaklyConvergesL2On_bounded hv₁_weak
  set D₀ : ℝ := ∫ x in Ω, w₀ x ^ 2 ∂volume
  set D₁ : ℝ := ∫ x in Ω, w₁ x ^ 2 ∂volume
  have hD₀_nn : 0 ≤ D₀ := setIntegral_nonneg hΩ.measurableSet fun _ _ => sq_nonneg _
  have hD₁_nn : 0 ≤ D₁ := setIntegral_nonneg hΩ.measurableSet fun _ _ => sq_nonneg _
  set M : ℝ := 2 * (C₀ + D₀ + C₁ + D₁) + 1
  have hM_pos : 0 < M := by linarith
  -- Uniform bound on gradient of (u n - u₀)
  have hgrad_bd : ∀ n,
      ∫ x in Ω, (v₀ n x - w₀ x) ^ 2 ∂volume + ∫ x in Ω, (v₁ n x - w₁ x) ^ 2 ∂volume ≤ M := by
    intro n
    have hb0 : ∫ x in Ω, (v₀ n x - w₀ x) ^ 2 ∂volume ≤ 2 * (C₀ + D₀) := by
      have hi_v : IntegrableOn (fun x => v₀ n x ^ 2) Ω volume := integrableOn_sq_of_memLp (hv₀ n).2.1
      have hi_w : IntegrableOn (fun x => w₀ x ^ 2) Ω volume := integrableOn_sq_of_memLp hw₀.2.1
      have hi_d : IntegrableOn (fun x => (v₀ n x - w₀ x) ^ 2) Ω volume :=
        integrableOn_sq_of_memLp ((hv₀ n).2.1.sub hw₀.2.1)
      have hmono : ∫ x in Ω, (v₀ n x - w₀ x) ^ 2 ∂volume ≤
          ∫ x in Ω, (2 * v₀ n x ^ 2 + 2 * w₀ x ^ 2) ∂volume :=
        setIntegral_mono_on hi_d ((hi_v.const_mul 2).add (hi_w.const_mul 2)) hΩ.measurableSet
          fun x _ => by nlinarith [sq_nonneg (v₀ n x + w₀ x)]
      rw [integral_add (hi_v.const_mul 2) (hi_w.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
      linarith [hC₀ n]
    have hb1 : ∫ x in Ω, (v₁ n x - w₁ x) ^ 2 ∂volume ≤ 2 * (C₁ + D₁) := by
      have hi_v : IntegrableOn (fun x => v₁ n x ^ 2) Ω volume := integrableOn_sq_of_memLp (hv₁ n).2.1
      have hi_w : IntegrableOn (fun x => w₁ x ^ 2) Ω volume := integrableOn_sq_of_memLp hw₁.2.1
      have hi_d : IntegrableOn (fun x => (v₁ n x - w₁ x) ^ 2) Ω volume :=
        integrableOn_sq_of_memLp ((hv₁ n).2.1.sub hw₁.2.1)
      have hmono : ∫ x in Ω, (v₁ n x - w₁ x) ^ 2 ∂volume ≤
          ∫ x in Ω, (2 * v₁ n x ^ 2 + 2 * w₁ x ^ 2) ∂volume :=
        setIntegral_mono_on hi_d ((hi_v.const_mul 2).add (hi_w.const_mul 2)) hΩ.measurableSet
          fun x _ => by nlinarith [sq_nonneg (v₁ n x + w₁ x)]
      rw [integral_add (hi_v.const_mul 2) (hi_w.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
      linarith [hC₁ n]
    linarith
  -- Weak derivatives of (u n - u₀)
  have hdiff_wd : ∀ n (i : Fin 2) (vi wi : (Fin 2 → ℝ) → ℝ),
      IsWeakDerivOn Ω (u n) i vi → IsWeakDerivOn Ω u₀ i wi →
      IsWeakDerivOn Ω (fun x => u n x - u₀ x) i (fun x => vi x - wi x) := by
    intro n i vi wi h1 h2
    refine ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, fun φ hφ_sm hφ_supp hφ_Ω => ?_⟩
    have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
      (hφ_sm.continuous.memLp_of_hasCompactSupport hφ_supp).mono_measure Measure.restrict_le_self
    have hdφ_supp : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
      intro x hx
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        filter_upwards [hopen.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      exact hx (by simp [hfd])
    have hdφ_mem : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 (volume.restrict Ω) :=
      ((((hφ_sm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        hdφ_supp)).mono_measure Measure.restrict_le_self
    simp_rw [sub_mul]
    rw [integral_sub (integrableOn_mul_of_memLp h1.1 hdφ_mem) (integrableOn_mul_of_memLp h2.1 hdφ_mem),
      integral_sub (integrableOn_mul_of_memLp h1.2.1 hφ_mem) (integrableOn_mul_of_memLp h2.2.1 hφ_mem),
      h1.2.2 φ hφ_sm hφ_supp hφ_Ω, h2.2.2 φ hφ_sm hφ_supp hφ_Ω]
    ring
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose N so that 2 * (L/N)² * M < η / 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.sqrt (4 * L ^ 2 * M / η)) 1)
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  set h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL (Nat.cast_pos.mpr hN_pos)
  have hfirst : 2 * h ^ 2 * M < η / 2 := by
    have h1 : Real.sqrt (4 * L ^ 2 * M / η) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have h2 : 4 * L ^ 2 * M / η < (N : ℝ) ^ 2 := by
      have hnn : 0 ≤ 4 * L ^ 2 * M / η := by positivity
      have := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg (4 * L ^ 2 * M / η)]
    have h3 : 4 * L ^ 2 * M < η * (N : ℝ) ^ 2 := by linarith [(div_lt_iff₀ hη).mp h2]
    have hN2 : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN_pos)
    have heq : 2 * h ^ 2 * M = (2 * L ^ 2 * M) / (N : ℝ) ^ 2 := by simp only [h]; ring
    rw [heq, div_lt_iff₀ hN2]
    linarith
  -- Each sub-square average of (u n - u₀) tends to 0 by weak L² convergence
  have htend_avg : Tendsto (fun n =>
      ∑ p : Fin N, ∑ q : Fin N,
        (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h,
          (u n x - u₀ x) ∂volume) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _p : Fin N, ∑ _q : Fin N, (1 / h ^ 2) * (0 : ℝ) ^ 2 := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
    refine tendsto_const_nhds.mul (Tendsto.pow ?_ 2)
    let Qpq := sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h
    have hQpq_sub : Qpq ⊆ Ω := fun x hx => by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hp1 : ((p : ℝ) + 1) * h ≤ L := by
        have hpN : ((p : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast p.isLt
        calc ((p : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) := mul_le_mul_of_nonneg_right hpN hh_pos.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN_pos.ne')
      have hq1 : ((q : ℝ) + 1) * h ≤ L := by
        have hqN : ((q : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast q.isLt
        calc ((q : ℝ) + 1) * h ≤ (N : ℝ) * (L / (N : ℝ)) := mul_le_mul_of_nonneg_right hqN hh_pos.le
          _ = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN_pos.ne')
      exact hQ_sub_Ω ⟨⟨by nlinarith [hx.1.1], by linarith [hx.1.2]⟩,
                      ⟨by nlinarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hQpq_fin : volume Qpq < ⊤ := volume_sqSet_lt_top hh_pos
    have hind_mem : MemLp (Qpq.indicator (fun _ => (1 : ℝ))) 2 (volume.restrict Ω) :=
      memLp_indicator_const 2 (measurableSet_sqSet _ _ _) (1 : ℝ)
        (Or.inr (lt_of_le_of_lt (Measure.restrict_apply_le Ω Qpq) hQpq_fin).ne)
    have hwk := hu_weak.2.2 (Qpq.indicator (fun _ => (1 : ℝ))) hind_mem
    have hsub_t : Tendsto (fun n =>
        (∫ x in Ω, u n x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume) -
        (∫ x in Ω, u₀ x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume)) atTop (𝓝 0) := by
      simpa [sub_self] using
        hwk.sub (tendsto_const_nhds (x := ∫ x in Ω, u₀ x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume))
    have hcongr : ∀ n,
        ∫ x in Qpq, (u n x - u₀ x) ∂volume =
        (∫ x in Ω, u n x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume) -
        (∫ x in Ω, u₀ x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume) := by
      intro n
      have h1 : ∀ w : (Fin 2 → ℝ) → ℝ,
          ∫ x in Ω, w x * Qpq.indicator (fun _ => (1 : ℝ)) x ∂volume = ∫ x in Qpq, w x ∂volume := by
        intro w
        have hfn : (fun x => w x * Qpq.indicator (fun _ => (1 : ℝ)) x) = Qpq.indicator w := by
          ext x; by_cases hx : x ∈ Qpq <;> simp [hx]
        rw [hfn, setIntegral_indicator (measurableSet_sqSet _ _ _), Set.inter_eq_right.mpr hQpq_sub]
      rw [h1 (u n), h1 u₀]
      have : IsFiniteMeasure (volume.restrict Qpq) := ⟨by simpa using hQpq_fin⟩
      have hun_Q : IntegrableOn (u n) Qpq volume :=
        ((hu_weak.1 n).mono_measure (Measure.restrict_mono hQpq_sub le_rfl)).integrable one_le_two
      have hu0_Q : IntegrableOn u₀ Qpq volume :=
        (hu_weak.2.1.mono_measure (Measure.restrict_mono hQpq_sub le_rfl)).integrable one_le_two
      exact integral_sub hun_Q hu0_Q
    change Tendsto (fun n => ∫ x in Qpq, (u n x - u₀ x) ∂volume) atTop (𝓝 0)
    simp_rw [hcongr]
    exact hsub_t
  rw [Metric.tendsto_atTop] at htend_avg
  obtain ⟨N₁, hN₁⟩ := htend_avg (η / 2) (by linarith)
  refine ⟨N₁, fun n hn => ?_⟩
  have hpoinc := weak_dyadic_poincare hΩ hL hδ hsub
    (hdiff_wd n 0 (v₀ n) w₀ (hv₀ n) hw₀) (hdiff_wd n 1 (v₁ n) w₁ (hv₁ n) hw₁) hN_pos
  have hnn : 0 ≤ ∫ x in sqSet a₀ a₁ L, (u n x - u₀ x) ^ 2 ∂volume :=
    setIntegral_nonneg (measurableSet_sqSet _ _ _) fun _ _ => sq_nonneg _
  have h2 := hN₁ n hn
  have havg_nn : 0 ≤ ∑ p : Fin N, ∑ q : Fin N,
      (1 / h ^ 2) * (∫ x in sqSet (a₀ + (p : ℝ) * h) (a₁ + (q : ℝ) * h) h,
        (u n x - u₀ x) ∂volume) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hgd := hgrad_bd n
  nlinarith [sq_nonneg h]

/-! ### Section 5: Smooth matrix Lipschitz bound, target membership, and weak-times-strong limits -/

lemma contDiff_lipschitzOn_compact {K : ℕ} {𝒩 : Set (Fin K → ℝ)} (h𝒩 : IsCompact 𝒩)
    {A : (Fin K → ℝ) → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y₁ ∈ 𝒩, ∀ y₂ ∈ 𝒩, |A y₁ - A y₂| ≤ L * ‖y₁ - y₂‖ := by
  obtain ⟨R, hR⟩ := h𝒩.isBounded.subset_closedBall (0 : Fin K → ℝ)
  let B : Set (Fin K → ℝ) := Metric.closedBall 0 (max R 1)
  have hB_sub : 𝒩 ⊆ B := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hB_comp : IsCompact B := isCompact_closedBall 0 (max R 1)
  have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
  have hfd_cont : Continuous (fun y => ‖fderiv ℝ A y‖) :=
    (hA.continuous_fderiv (by simp)).norm
  obtain ⟨y₀, _, hy₀⟩ := hB_comp.exists_isMaxOn hB_ne hfd_cont.continuousOn
  set L : ℝ := ‖fderiv ℝ A y₀‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hlip : LipschitzOnWith ⟨L, hL_nn⟩ A B :=
    (convex_closedBall (0 : Fin K → ℝ) (max R 1)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y _ => hA.differentiable (by simp) y)
      (fun y hy => by exact_mod_cast hy₀ hy)
  refine ⟨L, hL_nn, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  have h1 := hlip.dist_le_mul y₁ (hB_sub hy₁) y₂ (hB_sub hy₂)
  rw [Real.dist_eq, dist_eq_norm] at h1
  exact h1

lemma ae_mem_target_on_square {K : ℕ} {Ω : Set (Fin 2 → ℝ)} (_hΩ : IsOpen Ω)
    {a₀ a₁ L δ : ℝ} (hL : 0 < L) (_hδ : 0 < δ)
    (hsub : closedSq (a₀ - δ) (a₁ - δ) (L + 2 * δ) ⊆ Ω)
    {𝒩 : Set (Fin K → ℝ)} (h𝒩 : IsCompact 𝒩)
    {f : ℕ → (Fin 2 → ℝ) → (Fin K → ℝ)} {f₀ : (Fin 2 → ℝ) → (Fin K → ℝ)}
    (hf_in : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), f n x ∈ 𝒩)
    (hf_strong : ∀ k : Fin K,
      Tendsto (fun n => ∫ x in sqSet a₀ a₁ L, (f n x k - f₀ x k) ^ 2 ∂volume) atTop (𝓝 0))
    (hf_mem : ∀ n k, MemLp (fun x => f n x k) 2 (volume.restrict Ω))
    (hf₀_mem : ∀ k, MemLp (fun x => f₀ x k) 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict (sqSet a₀ a₁ L)), f₀ x ∈ 𝒩 := by
  let Q := sqSet a₀ a₁ L
  have hQ_sub : Q ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hQ_res_le : volume.restrict Q ≤ volume.restrict Ω := Measure.restrict_mono hQ_sub le_rfl
  have hQ_meas : MeasurableSet Q := measurableSet_sqSet a₀ a₁ L
  have hQ_pos : 0 < volume Q := by rw [volume_sqSet hL]; exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)
  have h𝒩_ne : 𝒩.Nonempty := by
    have hae0 : ∀ᵐ x ∂(volume.restrict Q), f 0 x ∈ 𝒩 := ae_mono hQ_res_le (hf_in 0)
    have hne : (volume.restrict Q) ≠ 0 := by
      intro h0
      have : (volume.restrict Q) Set.univ = 0 := by rw [h0]; simp
      simp only [Measure.restrict_apply_univ] at this
      exact hQ_pos.ne' this
    have : NeZero (volume.restrict Q) := ⟨hne⟩
    obtain ⟨x, hx⟩ := hae0.exists
    exact ⟨f 0 x, hx⟩
  have hf₀_vec_meas : AEStronglyMeasurable f₀ (volume.restrict Q) :=
    aestronglyMeasurable_fin_pi fun k => ((hf₀_mem k).aestronglyMeasurable).mono_measure hQ_res_le
  have hd_meas : AEStronglyMeasurable (fun x => Metric.infDist (f₀ x) 𝒩 ^ 2) (volume.restrict Q) :=
    ((Metric.continuous_infDist_pt 𝒩).comp_aestronglyMeasurable hf₀_vec_meas).pow 2
  have hpw : ∀ n, ∀ᵐ x ∂(volume.restrict Q),
      Metric.infDist (f₀ x) 𝒩 ^ 2 ≤ ∑ k : Fin K, (f n x k - f₀ x k) ^ 2 := by
    intro n
    filter_upwards [ae_mono hQ_res_le (hf_in n)] with x hx
    have h1 : Metric.infDist (f₀ x) 𝒩 ≤ dist (f₀ x) (f n x) := Metric.infDist_le_dist_of_mem hx
    have h2 : dist (f₀ x) (f n x) ^ 2 ≤ ∑ k : Fin K, (f n x k - f₀ x k) ^ 2 := by
      rw [dist_comm, dist_eq_norm]
      by_cases hK : K = 0
      · subst hK
        have hzero : f n x - f₀ x = 0 := by ext i; exact Fin.elim0 i
        simp [hzero]
      · have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
        rw [Pi.norm_def]
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun k : Fin K => ‖(f n x - f₀ x) k‖₊)
        rw [hk₀]
        have hsq : ((‖(f n x - f₀ x) k₀‖₊ : ℝ)) ^ 2 = (f n x k₀ - f₀ x k₀) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        rw [hsq]
        exact Finset.single_le_sum (f := fun k => (f n x k - f₀ x k) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ k₀)
    nlinarith [Metric.infDist_nonneg (x := f₀ x) (s := 𝒩), dist_nonneg (x := f₀ x) (y := f n x)]
  have hdiff_int : ∀ n (k : Fin K), IntegrableOn (fun x => (f n x k - f₀ x k) ^ 2) Q volume := by
    intro n k
    exact integrableOn_sq_of_memLp
      (((hf_mem n k).mono_measure hQ_res_le).sub ((hf₀_mem k).mono_measure hQ_res_le))
  have hsum_int : ∀ n, IntegrableOn (fun x => ∑ k : Fin K, (f n x k - f₀ x k) ^ 2) Q volume :=
    fun n => integrable_finsetSum Finset.univ fun k _ => hdiff_int n k
  have hd_int : IntegrableOn (fun x => Metric.infDist (f₀ x) 𝒩 ^ 2) Q volume := by
    refine (hsum_int 0).mono' hd_meas ?_
    filter_upwards [hpw 0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hle_n : ∀ n, ∫ x in Q, Metric.infDist (f₀ x) 𝒩 ^ 2 ∂volume ≤
      ∑ k : Fin K, ∫ x in Q, (f n x k - f₀ x k) ^ 2 ∂volume := by
    intro n
    rw [← integral_finsetSum Finset.univ fun k _ => hdiff_int n k]
    exact integral_mono_ae hd_int (hsum_int n) (hpw n)
  have hsum_tend : Tendsto (fun n => ∑ k : Fin K, ∫ x in Q, (f n x k - f₀ x k) ^ 2 ∂volume)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ => hf_strong k
  have hd_le0 : ∫ x in Q, Metric.infDist (f₀ x) 𝒩 ^ 2 ∂volume ≤ 0 :=
    ge_of_tendsto hsum_tend (Eventually.of_forall hle_n)
  have hd_ge0 : 0 ≤ ∫ x in Q, Metric.infDist (f₀ x) 𝒩 ^ 2 ∂volume :=
    setIntegral_nonneg hQ_meas fun _ _ => sq_nonneg _
  have hd_eq0 : ∫ x in Q, Metric.infDist (f₀ x) 𝒩 ^ 2 ∂volume = 0 := le_antisymm hd_le0 hd_ge0
  have hae_sq0 : (fun x => Metric.infDist (f₀ x) 𝒩 ^ 2) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hd_int).mp hd_eq0
  filter_upwards [hae_sq0] with x hx
  have h0 : Metric.infDist (f₀ x) 𝒩 = 0 := sq_eq_zero_iff.mp hx
  exact (h𝒩.isClosed.mem_iff_infDist_zero h𝒩_ne).mpr h0

/-- On any compactly contained open square `Q Subset Ω`, if `f_n → f_0` strongly in `L²(Q)` with
`f_n ∈ 𝒩` a.e., `v_n ⇀ v_0` weakly in `L²(Ω)`, `A` is smooth, and `ψ` is bounded measurable on `Q`,
then `∫_Q (A (f_n x) *ᵥ v_n x) k * ψ x → ∫_Q (A (f_0 x) *ᵥ v_0 x) k * ψ x`. -/
lemma tendsto_integral_matMul_on_square {K : ℕ} {Ω : Set (Fin 2 → ℝ)} (_hΩ : IsOpen Ω)
    {a₀ a₁ L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hsub : closedSq (a₀ - δ) (a₁ - δ) (L + 2 * δ) ⊆ Ω)
    {𝒩 : Set (Fin K → ℝ)} (h𝒩 : IsCompact 𝒩)
    {A : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    (hA : ∀ a b : Fin K, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y a b))
    {f : ℕ → (Fin 2 → ℝ) → (Fin K → ℝ)} {f₀ : (Fin 2 → ℝ) → (Fin K → ℝ)}
    (hf_in : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), f n x ∈ 𝒩)
    (hf₀_in : ∀ᵐ x ∂(volume.restrict (sqSet a₀ a₁ L)), f₀ x ∈ 𝒩)
    (hf_strong : ∀ k : Fin K,
      Tendsto (fun n => ∫ x in sqSet a₀ a₁ L, (f n x k - f₀ x k) ^ 2 ∂volume) atTop (𝓝 0))
    (hf_meas : ∀ n k, AEStronglyMeasurable (fun x => f n x k) (volume.restrict Ω))
    (hf₀_meas : ∀ k, AEStronglyMeasurable (fun x => f₀ x k) (volume.restrict Ω))
    {v : ℕ → (Fin 2 → ℝ) → (Fin K → ℝ)} {v₀ : (Fin 2 → ℝ) → (Fin K → ℝ)}
    (hv_weak : ∀ l : Fin K, WeaklyConvergesL2On Ω (fun n x => v n x l) (fun x => v₀ x l))
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (sqSet a₀ a₁ L)))
    {Bψ : ℝ} (hψ_bd : ∀ x ∈ sqSet a₀ a₁ L, |ψ x| ≤ Bψ) (k : Fin K) :
    Tendsto (fun n => ∫ x in sqSet a₀ a₁ L, (A (f n x) *ᵥ v n x) k * ψ x ∂volume) atTop
      (𝓝 (∫ x in sqSet a₀ a₁ L, (A (f₀ x) *ᵥ v₀ x) k * ψ x ∂volume)) := by
  let Q := sqSet a₀ a₁ L
  have hQ_sub : Q ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hQ_meas : MeasurableSet Q := measurableSet_sqSet a₀ a₁ L
  have hQ_fin : volume Q < ⊤ := volume_sqSet_lt_top hL
  have hBψ_nn : 0 ≤ Bψ := by
    have hpt0 : ![a₀ + L / 2, a₁ + L / 2] ∈ Q := by
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    exact le_trans (abs_nonneg _) (hψ_bd _ hpt0)
  -- Expand matrix-vector product into finite sum over l : Fin K
  have hdecomp : ∀ (y : (Fin 2 → ℝ) → (Fin K → ℝ)) (w : (Fin 2 → ℝ) → (Fin K → ℝ))
      (hy_in : ∀ᵐ x ∂(volume.restrict Q), y x ∈ 𝒩)
      (hy_meas : ∀ m, AEStronglyMeasurable (fun x => y x m) (volume.restrict Q))
      (hw_mem : ∀ l, MemLp (fun x => w x l) 2 (volume.restrict Q)),
      ∫ x in Q, (A (y x) *ᵥ w x) k * ψ x ∂volume =
        ∑ l : Fin K, ∫ x in Q, A (y x) k l * w x l * ψ x ∂volume := by
    intro y w hy_in hy_meas hw_mem
    have hsum_fn : (fun x => (A (y x) *ᵥ w x) k * ψ x) =
        fun x => ∑ l : Fin K, A (y x) k l * w x l * ψ x := by
      ext x; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [hsum_fn]
    refine integral_finsetSum Finset.univ fun l _ => ?_
    -- Show A (y x) k l * ψ x is bounded and AEStronglyMeasurable, hence MemLp 2 on Q
    have hA_cont : Continuous (fun z => |A z k l|) := (hA k l).continuous.abs
    have hA_bd : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ z ∈ 𝒩, |A z k l| ≤ MA := by
      by_cases hne : 𝒩.Nonempty
      · obtain ⟨z₀, _, hz₀⟩ := h𝒩.exists_isMaxOn hne hA_cont.continuousOn
        exact ⟨|A z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
    obtain ⟨MA, hMA_nn, hMA⟩ := hA_bd
    have hy_vec : AEStronglyMeasurable y (volume.restrict Q) := aestronglyMeasurable_fin_pi hy_meas
    have hAψ_meas : AEStronglyMeasurable (fun x => A (y x) k l * ψ x) (volume.restrict Q) :=
      ((hA k l).continuous.comp_aestronglyMeasurable hy_vec).mul hψ_meas
    have hAψ_mem : MemLp (fun x => A (y x) k l * ψ x) 2 (volume.restrict Q) := by
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_fin⟩
      refine MemLp.of_bound hAψ_meas (MA * Bψ) ?_
      filter_upwards [hy_in, ae_restrict_mem hQ_meas] with x hxN hxQ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMA _ hxN) (hψ_bd x hxQ) (abs_nonneg _) hMA_nn
    have hmul := (hw_mem l).integrable_mul hAψ_mem
    refine hmul.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hQ_res_le : volume.restrict Q ≤ volume.restrict Ω := Measure.restrict_mono hQ_sub le_rfl
  have hrew_n : ∀ n, ∫ x in Q, (A (f n x) *ᵥ v n x) k * ψ x ∂volume =
      ∑ l : Fin K, ∫ x in Q, A (f n x) k l * v n x l * ψ x ∂volume := fun n =>
    hdecomp (f n) (v n) (ae_mono hQ_res_le (hf_in n))
      (fun m => (hf_meas n m).mono_measure hQ_res_le)
      (fun l => ((hv_weak l).1 n).mono_measure hQ_res_le)
  have hrew_0 : ∫ x in Q, (A (f₀ x) *ᵥ v₀ x) k * ψ x ∂volume =
      ∑ l : Fin K, ∫ x in Q, A (f₀ x) k l * v₀ x l * ψ x ∂volume :=
    hdecomp f₀ v₀ hf₀_in (fun m => (hf₀_meas m).mono_measure hQ_res_le)
      (fun l => (hv_weak l).2.1.mono_measure hQ_res_le)
  change Tendsto (fun n => ∫ x in Q, (A (f n x) *ᵥ v n x) k * ψ x ∂volume) atTop
      (𝓝 (∫ x in Q, (A (f₀ x) *ᵥ v₀ x) k * ψ x ∂volume))
  simp_rw [hrew_n]
  rw [hrew_0]
  refine tendsto_finsetSum _ fun l _ => ?_
  -- For fixed l : Fin K, split A (f n) * v n * ψ - A (f₀) * v₀ * ψ into
  --   (A (f n) - A (f₀)) * v n * ψ  +  v n * (A (f₀) * ψ) - v₀ * (A (f₀) * ψ)
  obtain ⟨Lip, hLip_nn, hLip⟩ := contDiff_lipschitzOn_compact h𝒩 (hA k l)
  obtain ⟨Cv, hCv_nn, hCv⟩ := weaklyConvergesL2On_bounded (hv_weak l)
  -- Part A: ∫_Q v n * (A (f₀) * ψ) → ∫_Q v₀ * (A (f₀) * ψ) by weak L² convergence
  have hpartA : Tendsto (fun n => ∫ x in Q, A (f₀ x) k l * v n x l * ψ x ∂volume) atTop
      (𝓝 (∫ x in Q, A (f₀ x) k l * v₀ x l * ψ x ∂volume)) := by
    let φ : (Fin 2 → ℝ) → ℝ := Q.indicator (fun x => A (f₀ x) k l * ψ x)
    have hA_bd : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ z ∈ 𝒩, |A z k l| ≤ MA := by
      by_cases hne : 𝒩.Nonempty
      · obtain ⟨z₀, _, hz₀⟩ := h𝒩.exists_isMaxOn hne (hA k l).continuous.abs.continuousOn
        exact ⟨|A z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
    obtain ⟨MA, hMA_nn, hMA⟩ := hA_bd
    have hf₀_vec : AEStronglyMeasurable f₀ (volume.restrict Q) :=
      aestronglyMeasurable_fin_pi fun m => (hf₀_meas m).mono_measure hQ_res_le
    have hAψ_memQ : MemLp (fun x => A (f₀ x) k l * ψ x) 2 (volume.restrict Q) := by
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_fin⟩
      refine MemLp.of_bound
        (((hA k l).continuous.comp_aestronglyMeasurable hf₀_vec).mul hψ_meas) (MA * Bψ) ?_
      filter_upwards [hf₀_in, ae_restrict_mem hQ_meas] with x hxN hxQ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMA _ hxN) (hψ_bd x hxQ) (abs_nonneg _) hMA_nn
    have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
      ((memLp_indicator_iff_restrict hQ_meas).mpr hAψ_memQ).mono_measure Measure.restrict_le_self
    have hwk := (hv_weak l).2.2 φ hφ_mem
    have hrew : ∀ w : (Fin 2 → ℝ) → ℝ,
        ∫ x in Ω, w x * φ x ∂volume = ∫ x in Q, A (f₀ x) k l * w x * ψ x ∂volume := by
      intro w
      have hfn : (fun x => w x * φ x) = Q.indicator (fun x => A (f₀ x) k l * w x * ψ x) := by
        ext x; by_cases hx : x ∈ Q <;> simp [φ, hx]; ring
      rw [hfn, setIntegral_indicator hQ_meas, Set.inter_eq_right.mpr hQ_sub]
    simpa only [hrew] using hwk
  -- Part B: ∫_Q (A (f n) - A (f₀)) * v n * ψ → 0 by Lipschitz + Cauchy–Schwarz
  have hpartB : Tendsto (fun n =>
      (∫ x in Q, A (f n x) k l * v n x l * ψ x ∂volume) -
      (∫ x in Q, A (f₀ x) k l * v n x l * ψ x ∂volume)) atTop (𝓝 0) := by
    have hbound : ∀ n,
        |(∫ x in Q, A (f n x) k l * v n x l * ψ x ∂volume) -
         (∫ x in Q, A (f₀ x) k l * v n x l * ψ x ∂volume)| ≤
        Lip * Bψ * Real.sqrt Cv *
          Real.sqrt (∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume) := by
      intro n
      have hA_bd : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ z ∈ 𝒩, |A z k l| ≤ MA := by
        by_cases hne : 𝒩.Nonempty
        · obtain ⟨z₀, _, hz₀⟩ := h𝒩.exists_isMaxOn hne (hA k l).continuous.abs.continuousOn
          exact ⟨|A z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
      obtain ⟨MA, hMA_nn, hMA⟩ := hA_bd
      have hvnQ : MemLp (fun x => v n x l) 2 (volume.restrict Q) :=
        ((hv_weak l).1 n).mono_measure hQ_res_le
      have hfn_vec : AEStronglyMeasurable (f n) (volume.restrict Q) :=
        aestronglyMeasurable_fin_pi fun m => (hf_meas n m).mono_measure hQ_res_le
      have hf₀_vec : AEStronglyMeasurable f₀ (volume.restrict Q) :=
        aestronglyMeasurable_fin_pi fun m => (hf₀_meas m).mono_measure hQ_res_le
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_fin⟩
      have hAn_mem : MemLp (fun x => A (f n x) k l * ψ x) 2 (volume.restrict Q) := by
        refine MemLp.of_bound (((hA k l).continuous.comp_aestronglyMeasurable hfn_vec).mul hψ_meas)
          (MA * Bψ) ?_
        filter_upwards [ae_mono hQ_res_le (hf_in n), ae_restrict_mem hQ_meas] with x hxN hxQ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMA _ hxN) (hψ_bd x hxQ) (abs_nonneg _) hMA_nn
      have hA0_mem : MemLp (fun x => A (f₀ x) k l * ψ x) 2 (volume.restrict Q) := by
        refine MemLp.of_bound (((hA k l).continuous.comp_aestronglyMeasurable hf₀_vec).mul hψ_meas)
          (MA * Bψ) ?_
        filter_upwards [hf₀_in, ae_restrict_mem hQ_meas] with x hxN hxQ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMA _ hxN) (hψ_bd x hxQ) (abs_nonneg _) hMA_nn
      have hint1 : IntegrableOn (fun x => A (f n x) k l * v n x l * ψ x) Q volume :=
        (hvnQ.integrable_mul hAn_mem).congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
      have hint2 : IntegrableOn (fun x => A (f₀ x) k l * v n x l * ψ x) Q volume :=
        (hvnQ.integrable_mul hA0_mem).congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
      rw [← integral_sub hint1 hint2]
      have hdiff_mem : MemLp (fun x => (A (f n x) k l - A (f₀ x) k l) * ψ x) 2 (volume.restrict Q) := by
        have : (fun x => (A (f n x) k l - A (f₀ x) k l) * ψ x) =
            fun x => A (f n x) k l * ψ x - A (f₀ x) k l * ψ x := by ext x; ring
        rw [this]; exact hAn_mem.sub hA0_mem
      have heq_in : ∫ x in Q, (A (f n x) k l * v n x l * ψ x - A (f₀ x) k l * v n x l * ψ x) ∂volume =
          inner ℝ (hdiff_mem.toLp _) (hvnQ.toLp _) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_mem.coeFn_toLp, hvnQ.coeFn_toLp] with x hx1 hx2
        simp only [hx1, hx2, RCLike.inner_apply, conj_trivial]; ring
      rw [heq_in]
      have hcs := abs_real_inner_le_norm (hdiff_mem.toLp _) (hvnQ.toLp _)
      have hnorm_v : ‖hvnQ.toLp _‖ ≤ Real.sqrt Cv := by
        have hsq : ‖hvnQ.toLp _‖ ^ 2 ≤ Cv := by
          rw [← l2_integral_sq_eq_norm_sq hvnQ]
          have hi_v : IntegrableOn (fun x => v n x l ^ 2) Ω volume :=
            integrableOn_sq_of_memLp ((hv_weak l).1 n)
          exact le_trans (setIntegral_mono_set hi_v (Eventually.of_forall fun _ => sq_nonneg _)
            hQ_sub.eventuallyLE) (hCv n)
        have h1 : ‖hvnQ.toLp _‖ ≤ Real.sqrt (‖hvnQ.toLp _‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
        exact le_trans h1 (Real.sqrt_le_sqrt hsq)
      -- Bound ‖hdiff_mem.toLp‖² ≤ (Lip * Bψ)² * ∑_m ∫_Q (f n x m - f₀ x m)²
      have hnorm_d : ‖hdiff_mem.toLp _‖ ≤
          Lip * Bψ * Real.sqrt (∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume) := by
        have hsq : ‖hdiff_mem.toLp _‖ ^ 2 ≤
            (Lip * Bψ) ^ 2 * (∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume) := by
          rw [← l2_integral_sq_eq_norm_sq hdiff_mem]
          have hf_diff_int : ∀ m : Fin K,
              IntegrableOn (fun x => (f n x m - f₀ x m) ^ 2) Q volume := by
            intro m
            obtain ⟨R, hR⟩ := h𝒩.isBounded.subset_closedBall (0 : Fin K → ℝ)
            refine (integrableOn_const (C := (2 * max R 0) ^ 2) (hs := hQ_fin.ne)).mono'
              (((hf_meas n m).mono_measure hQ_res_le).sub ((hf₀_meas m).mono_measure hQ_res_le) |>.pow 2) ?_
            filter_upwards [ae_mono hQ_res_le (hf_in n), hf₀_in] with x hx1 hx2
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : ‖f n x‖ ≤ max R 0 := by
              have := Metric.mem_closedBall.mp (hR hx1); rw [dist_zero_right] at this
              exact le_trans this (le_max_left R 0)
            have h2 : ‖f₀ x‖ ≤ max R 0 := by
              have := Metric.mem_closedBall.mp (hR hx2); rw [dist_zero_right] at this
              exact le_trans this (le_max_left R 0)
            have h1m : |f n x m| ≤ max R 0 := by
              have := norm_le_pi_norm (f n x) m; rw [Real.norm_eq_abs] at this; linarith
            have h2m : |f₀ x m| ≤ max R 0 := by
              have := norm_le_pi_norm (f₀ x) m; rw [Real.norm_eq_abs] at this; linarith
            have habs : |f n x m - f₀ x m| ≤ 2 * max R 0 :=
              le_trans (abs_sub _ _) (by linarith)
            nlinarith [sq_abs (f n x m - f₀ x m), abs_nonneg (f n x m - f₀ x m)]
          have hsum_int : IntegrableOn (fun x => ∑ m : Fin K, (f n x m - f₀ x m) ^ 2) Q volume :=
            integrable_finsetSum Finset.univ fun m _ => hf_diff_int m
          have hle_int : ∫ x in Q, ((A (f n x) k l - A (f₀ x) k l) * ψ x) ^ 2 ∂volume ≤
              ∫ x in Q, (Lip * Bψ) ^ 2 * (∑ m : Fin K, (f n x m - f₀ x m) ^ 2) ∂volume := by
            refine integral_mono_ae (integrableOn_sq_of_memLp hdiff_mem)
              (hsum_int.const_mul _) ?_
            filter_upwards [ae_mono hQ_res_le (hf_in n), hf₀_in, ae_restrict_mem hQ_meas] with x hx1 hx2 hxQ
            have hlip_x : |A (f n x) k l - A (f₀ x) k l| ≤ Lip * ‖f n x - f₀ x‖ := hLip _ hx1 _ hx2
            have hψ_x : |ψ x| ≤ Bψ := hψ_bd x hxQ
            have hnorm_sq : ‖f n x - f₀ x‖ ^ 2 ≤ ∑ m : Fin K, (f n x m - f₀ x m) ^ 2 := by
              by_cases hK : K = 0
              · subst hK; have h0 : f n x - f₀ x = 0 := by ext i; exact Fin.elim0 i
                simp [h0]
              · have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
                rw [Pi.norm_def]
                obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
                  (fun m : Fin K => ‖(f n x - f₀ x) m‖₊)
                rw [hm₀]
                have : ((‖(f n x - f₀ x) m₀‖₊ : ℝ)) ^ 2 = (f n x m₀ - f₀ x m₀) ^ 2 := by
                  simp [Real.norm_eq_abs, sq_abs]
                rw [this]
                exact Finset.single_le_sum (f := fun m => (f n x m - f₀ x m) ^ 2)
                  (fun m _ => sq_nonneg _) (Finset.mem_univ m₀)
            have hprod_le : |(A (f n x) k l - A (f₀ x) k l) * ψ x| ≤ Lip * Bψ * ‖f n x - f₀ x‖ := by
              rw [abs_mul]
              calc |A (f n x) k l - A (f₀ x) k l| * |ψ x|
                  ≤ (Lip * ‖f n x - f₀ x‖) * Bψ :=
                    mul_le_mul hlip_x hψ_x (abs_nonneg _) (mul_nonneg hLip_nn (norm_nonneg _))
                _ = Lip * Bψ * ‖f n x - f₀ x‖ := by ring
            have hsq1 : ((A (f n x) k l - A (f₀ x) k l) * ψ x) ^ 2 ≤
                (Lip * Bψ) ^ 2 * ‖f n x - f₀ x‖ ^ 2 := by
              have hnn : 0 ≤ Lip * Bψ * ‖f n x - f₀ x‖ := by positivity
              have := sq_abs ((A (f n x) k l - A (f₀ x) k l) * ψ x)
              nlinarith [abs_nonneg ((A (f n x) k l - A (f₀ x) k l) * ψ x)]
            exact le_trans hsq1 (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _))
          rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ => hf_diff_int m] at hle_int
          exact hle_int
        have h1 : ‖hdiff_mem.toLp _‖ = Real.sqrt (‖hdiff_mem.toLp _‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        rw [h1]
        have h2 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hLip_nn hBψ_nn)] at h2
        exact h2
      have hmul_le := mul_le_mul hnorm_d hnorm_v (norm_nonneg _) (by positivity)
      linarith
    rw [Metric.tendsto_atTop]
    intro η hη
    have ht_rhs : Tendsto (fun n =>
        Lip * Bψ * Real.sqrt Cv *
          Real.sqrt (∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume)) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun n => ∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun m _ => hf_strong m
      have hrt0 : Tendsto (fun n => Real.sqrt (∑ m : Fin K, ∫ x in Q, (f n x m - f₀ x m) ^ 2 ∂volume))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum0
      simpa using tendsto_const_nhds.mul hrt0
    rw [Metric.tendsto_atTop] at ht_rhs
    obtain ⟨N₀, hN₀⟩ := ht_rhs η hη
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hbound n) h1
  have hcomb := hpartA.add hpartB
  simp only [add_zero] at hcomb
  refine hcomb.congr fun n => by ring

/-! ### Section 6: Metric continuity on a square and main local conformality theorem -/

lemma metric_g00_pos_on {Ω : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn Ω g) {x : Fin 2 → ℝ} (hx : x ∈ Ω) : 0 < g x 0 0 := by
  have hne : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  simpa [Fin.sum_univ_two] using hg.2.2 x hx (Pi.single 0 1) hne

lemma metricDet_pos_on {Ω : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn Ω g) {x : Fin 2 → ℝ} (hx : x ∈ Ω) : 0 < metricDet g x := by
  have h00 := metric_g00_pos_on hg hx
  have hsym := hg.2.1 x hx 0 1
  have hne : ![-(g x 0 1), g x 0 0] ≠ (0 : Fin 2 → ℝ) := by
    intro h0; have := congrFun h0 1; simp at this; linarith
  have hpos := hg.2.2 x hx ![-(g x 0 1), g x 0 0] hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hpos
  have hfact : g x 0 0 * -(g x 1 0) * -(g x 1 0) + g x 1 0 * -(g x 1 0) * g x 0 0 +
      (g x 1 0 * g x 0 0 * -(g x 1 0) + g x 1 1 * g x 0 0 * g x 0 0) =
      g x 0 0 * metricDet g x := by
    simp only [metricDet, hsym]; ring
  rw [hfact] at hpos
  exact (mul_pos_iff_of_pos_left h00).mp hpos

lemma ae_zero_of_integral_mul_bdd {Q : Set (Fin 2 → ℝ)} (_hQ_meas : MeasurableSet Q)
    {w : (Fin 2 → ℝ) → ℝ} (hw : IntegrableOn w Q volume)
    (hzero : ∀ ψ : (Fin 2 → ℝ) → ℝ, AEStronglyMeasurable ψ (volume.restrict Q) →
      (∀ x ∈ Q, |ψ x| ≤ 1) → ∫ x in Q, w x * ψ x ∂volume = 0) :
    ∀ᵐ x ∂(volume.restrict Q), w x = 0 := by
  let w' : (Fin 2 → ℝ) → ℝ := hw.aestronglyMeasurable.mk w
  have hw'_eq : w =ᵐ[volume.restrict Q] w' := hw.aestronglyMeasurable.ae_eq_mk
  have hw'_meas : Measurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let ψ : (Fin 2 → ℝ) → ℝ := fun x => if 0 ≤ w' x then 1 else -1
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict Q) :=
    (Measurable.ite (measurableSet_le measurable_const hw'_meas) measurable_const
      measurable_const).aestronglyMeasurable
  have hψ_bd : ∀ x ∈ Q, |ψ x| ≤ 1 := fun x _ => by
    simp only [ψ]; split_ifs <;> norm_num
  have h0 := hzero ψ hψ_meas hψ_bd
  have habs_eq : (fun x => w x * ψ x) =ᵐ[volume.restrict Q] fun x => |w x| := by
    filter_upwards [hw'_eq] with x hx
    rw [hx]
    simp only [ψ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hint_abs0 : ∫ x in Q, |w x| ∂volume = 0 := by
    rw [← integral_congr_ae habs_eq]; exact h0
  have hae_abs0 : (fun x => |w x|) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) hw.abs).mp hint_abs0
  filter_upwards [hae_abs0] with x hx
  exact abs_eq_zero.mp hx

lemma conformality_on_square {K : ℕ} {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {a₀ a₁ L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hsub : closedSq (a₀ - δ) (a₁ - δ) (L + 2 * δ) ⊆ Ω)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn Ω g)
    {𝒩 : Set (Fin K → ℝ)} {P J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ}
    (hT : IsOrientedSurfaceTarget 𝒩 P J)
    {f : ℕ → (Fin 2 → ℝ) → (Fin K → ℝ)}
    {df : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin K → ℝ)}
    {f₀ : (Fin 2 → ℝ) → (Fin K → ℝ)}
    {df₀ : (Fin 2 → ℝ) → Fin 2 → (Fin K → ℝ)}
    (hwd_n : ∀ n i k, IsWeakDerivOn Ω (fun x => f n x k) i (fun x => df n x i k))
    (hwd_0 : ∀ i k, IsWeakDerivOn Ω (fun x => f₀ x k) i (fun x => df₀ x i k))
    (hf_weak : ∀ k, WeaklyConvergesL2On Ω (fun n x => f n x k) (fun x => f₀ x k))
    (hdf_weak : ∀ i k, WeaklyConvergesL2On Ω (fun n x => df n x i k) (fun x => df₀ x i k))
    (hf_geom : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      f n x ∈ 𝒩 ∧
      (∀ i : Fin 2, P (f n x) *ᵥ df n x i = df n x i) ∧
      0 ≤ jacMap g J x (f n x) (df n x))
    (hdist_int : ∀ n, IntegrableOn
      (fun x => distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) Ω volume)
    (hdist_tend : Tendsto (fun n =>
      ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict (sqSet a₀ a₁ L)),
      f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x) := by
  let Q := sqSet a₀ a₁ L
  have hQ_meas : MeasurableSet Q := measurableSet_sqSet a₀ a₁ L
  have hQ_fin : volume Q < ⊤ := volume_sqSet_lt_top hL
  have hQ_sub : Q ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hQ_cl_sub : closedSq a₀ a₁ L ⊆ Ω := fun x hx =>
    hsub ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hQ_res_le : volume.restrict Q ≤ volume.restrict Ω := Measure.restrict_mono hQ_sub le_rfl
  -- Step 1: Rellich–Kondrachov gives strong L² convergence of f n to f₀ on Q
  have hf_strong : ∀ k : Fin K,
      Tendsto (fun n => ∫ x in Q, (f n x k - f₀ x k) ^ 2 ∂volume) atTop (𝓝 0) := fun k =>
    rellich_on_square hΩ hL hδ hsub (fun n => hwd_n n 0 k) (fun n => hwd_n n 1 k)
      (hwd_0 0 k) (hwd_0 1 k) (hf_weak k) (hdf_weak 0 k) (hdf_weak 1 k)
  -- Step 2: f₀ x ∈ 𝒩 a.e. on Q
  have hf₀_in : ∀ᵐ x ∂(volume.restrict Q), f₀ x ∈ 𝒩 :=
    ae_mem_target_on_square hΩ hL hδ hsub hT.1
      (fun n => (hf_geom n).mono fun _ h => h.1) hf_strong
      (fun n k => (hf_weak k).1 n) (fun k => (hf_weak k).2.1)
  -- Step 3: Tangency P (f₀ x) *ᵥ df₀ x i = df₀ x i a.e. on Q
  have htang : ∀ i : Fin 2, ∀ k : Fin K,
      ∀ᵐ x ∂(volume.restrict Q), (P (f₀ x) *ᵥ df₀ x i) k = df₀ x i k := by
    intro i k
    have hdiff_zero : ∀ᵐ x ∂(volume.restrict Q), (P (f₀ x) *ᵥ df₀ x i) k - df₀ x i k = 0 := by
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_fin⟩
      have hP_int : IntegrableOn (fun x => (P (f₀ x) *ᵥ df₀ x i) k) Q volume := by
        have hfn : (fun x => (P (f₀ x) *ᵥ df₀ x i) k) =
            fun x => ∑ l : Fin K, P (f₀ x) k l * df₀ x i l := by
          ext x; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        refine integrable_finsetSum Finset.univ fun l _ => ?_
        have hP_bd : ∃ MP : ℝ, 0 ≤ MP ∧ ∀ z ∈ 𝒩, |P z k l| ≤ MP := by
          by_cases hne : 𝒩.Nonempty
          · obtain ⟨z₀, _, hz₀⟩ := hT.1.exists_isMaxOn hne (hT.2.1 k l).continuous.abs.continuousOn
            exact ⟨|P z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
        obtain ⟨MP, _hMP_nn, hMP⟩ := hP_bd
        have hf₀_vec : AEStronglyMeasurable f₀ (volume.restrict Q) :=
          aestronglyMeasurable_fin_pi fun m => ((hf_weak m).2.1.aestronglyMeasurable).mono_measure hQ_res_le
        have hP_mem : MemLp (fun x => P (f₀ x) k l) 2 (volume.restrict Q) :=
          MemLp.of_bound ((hT.2.1 k l).continuous.comp_aestronglyMeasurable hf₀_vec) MP
            (hf₀_in.mono fun x hx => by simpa [Real.norm_eq_abs] using hMP _ hx)
        exact integrableOn_mul_of_memLp hP_mem ((hdf_weak i l).2.1.mono_measure hQ_res_le)
      have hdf_int : IntegrableOn (fun x => df₀ x i k) Q volume :=
        ((hdf_weak i k).2.1.mono_measure hQ_res_le).integrable one_le_two
      refine ae_zero_of_integral_mul_bdd hQ_meas (hP_int.sub hdf_int) fun ψ hψ_meas hψ_bd => ?_
      have ht1 := tendsto_integral_matMul_on_square hΩ hL hδ hsub hT.1 hT.2.1
        (fun n => (hf_geom n).mono fun _ h => h.1) hf₀_in hf_strong
        (fun n m => ((hf_weak m).1 n).aestronglyMeasurable)
        (fun m => (hf_weak m).2.1.aestronglyMeasurable)
        (fun l => hdf_weak i l) hψ_meas hψ_bd k
      have hψ_mem : MemLp (Q.indicator ψ) 2 (volume.restrict Ω) := by
        have hψQ : MemLp ψ 2 (volume.restrict Q) :=
          MemLp.of_bound hψ_meas 1 ((ae_restrict_mem hQ_meas).mono fun x hx => by
            simpa [Real.norm_eq_abs] using hψ_bd x hx)
        exact ((memLp_indicator_iff_restrict hQ_meas).mpr hψQ).mono_measure Measure.restrict_le_self
      have ht2 : Tendsto (fun n => ∫ x in Q, df n x i k * ψ x ∂volume) atTop
          (𝓝 (∫ x in Q, df₀ x i k * ψ x ∂volume)) := by
        have hwk := (hdf_weak i k).2.2 (Q.indicator ψ) hψ_mem
        have hrew : ∀ w : (Fin 2 → ℝ) → ℝ,
            ∫ x in Ω, w x * Q.indicator ψ x ∂volume = ∫ x in Q, w x * ψ x ∂volume := by
          intro w
          have hfn : (fun x => w x * Q.indicator ψ x) = Q.indicator (fun x => w x * ψ x) := by
            ext x; by_cases hx : x ∈ Q <;> simp [hx]
          rw [hfn, setIntegral_indicator hQ_meas, Set.inter_eq_right.mpr hQ_sub]
        simpa only [hrew] using hwk
      have heq_n : ∀ n, ∫ x in Q, (P (f n x) *ᵥ df n x i) k * ψ x ∂volume =
          ∫ x in Q, df n x i k * ψ x ∂volume := by
        intro n
        refine integral_congr_ae ?_
        filter_upwards [ae_mono hQ_res_le (hf_geom n)] with x hx
        rw [hx.2.1 i]
      have hlim_eq : ∫ x in Q, (P (f₀ x) *ᵥ df₀ x i) k * ψ x ∂volume =
          ∫ x in Q, df₀ x i k * ψ x ∂volume :=
        tendsto_nhds_unique ht1 (ht2.congr fun n => (heq_n n).symm)
      have hψQ_bd : ∀ x ∈ Q, ‖ψ x‖ ≤ 1 := fun x hx => by simpa [Real.norm_eq_abs] using hψ_bd x hx
      have hi1 : IntegrableOn (fun x => (P (f₀ x) *ᵥ df₀ x i) k * ψ x) Q volume := by
        refine (hP_int.abs.const_mul 1).mono'
          (hP_int.aestronglyMeasurable.mul hψ_meas) ?_
        filter_upwards [ae_restrict_mem hQ_meas] with x hx
        rw [norm_mul, one_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bd x hx)
      have hi2 : IntegrableOn (fun x => df₀ x i k * ψ x) Q volume := by
        refine (hdf_int.abs.const_mul 1).mono'
          (hdf_int.aestronglyMeasurable.mul hψ_meas) ?_
        filter_upwards [ae_restrict_mem hQ_meas] with x hx
        rw [norm_mul, one_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bd x hx)
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2, hlim_eq, sub_self]
    filter_upwards [hdiff_zero] with x hx
    exact sub_eq_zero.mp hx
  -- Step 4: Continuity & positive lower bound of metric frame and √det g on closedSq a₀ a₁ L
  have hD_cont : ContinuousOn (metricDet g) Ω :=
    (((hg.1 0 0).continuousOn).mul ((hg.1 1 1).continuousOn)).sub
      (((hg.1 0 1).continuousOn).mul ((hg.1 1 0).continuousOn))
  have hsD_cont : ContinuousOn (fun x => Real.sqrt (metricDet g x)) (closedSq a₀ a₁ L) :=
    (Real.continuous_sqrt.comp_continuousOn (hD_cont.mono hQ_cl_sub))
  have hQ_cl_ne : (closedSq a₀ a₁ L).Nonempty := ⟨![a₀, a₁], by simp [closedSq, hL.le]⟩
  obtain ⟨xg, hxg_mem, hxg_min⟩ := (isCompact_closedSq a₀ a₁ L).exists_isMinOn hQ_cl_ne hsD_cont
  set cg : ℝ := Real.sqrt (metricDet g xg)
  have hcg_pos : 0 < cg := Real.sqrt_pos.mpr (metricDet_pos_on hg (hQ_cl_sub hxg_mem))
  have hcg_le : ∀ x ∈ Q, cg ≤ Real.sqrt (metricDet g x) := fun x hx =>
    hxg_min ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  -- Continuity and boundedness of frame coefficients on closedSq a₀ a₁ L
  have hg00_cont : ContinuousOn (fun x => g x 0 0) (closedSq a₀ a₁ L) :=
    (hg.1 0 0).continuousOn.mono hQ_cl_sub
  have hg01_cont : ContinuousOn (fun x => g x 0 1) (closedSq a₀ a₁ L) :=
    (hg.1 0 1).continuousOn.mono hQ_cl_sub
  have he00_cont : ContinuousOn (fun x => orthoBasis0 g x 0) (closedSq a₀ a₁ L) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hg00_cont) fun x hx => ?_
    exact (Real.sqrt_pos.mpr (metric_g00_pos_on hg (hQ_cl_sub hx))).ne'
  have he10_cont : ContinuousOn (fun x => orthoBasis1 g x 0) (closedSq a₀ a₁ L) := by
    refine hg01_cont.neg.div
      (Real.continuous_sqrt.comp_continuousOn (hg00_cont.mul (hD_cont.mono hQ_cl_sub))) fun x hx => ?_
    exact (Real.sqrt_pos.mpr (mul_pos (metric_g00_pos_on hg (hQ_cl_sub hx))
      (metricDet_pos_on hg (hQ_cl_sub hx)))).ne'
  have he11_cont : ContinuousOn (fun x => orthoBasis1 g x 1) (closedSq a₀ a₁ L) := by
    refine (Real.continuous_sqrt.comp_continuousOn hg00_cont).div hsD_cont fun x hx => ?_
    exact (Real.sqrt_pos.mpr (metricDet_pos_on hg (hQ_cl_sub hx))).ne'
  have hframe_bd : ∀ (e : (Fin 2 → ℝ) → ℝ), ContinuousOn e (closedSq a₀ a₁ L) →
      ∃ Be : ℝ, 0 ≤ Be ∧ ∀ x ∈ Q, |e x| ≤ Be := fun e he => by
    obtain ⟨xe, _, hxe⟩ := (isCompact_closedSq a₀ a₁ L).exists_isMaxOn hQ_cl_ne he.abs
    exact ⟨|e xe|, abs_nonneg _, fun x hx => hxe ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩⟩
  obtain ⟨Be00, hBe00_nn, hBe00⟩ := hframe_bd _ he00_cont
  obtain ⟨Be10, hBe10_nn, hBe10⟩ := hframe_bd _ he10_cont
  obtain ⟨Be11, hBe11_nn, hBe11⟩ := hframe_bd _ he11_cont
  -- Step 5: Conformal defect vector defectVec g J x (f₀ x) (df₀ x) = 0 a.e. on Q
  have hdef_zero : ∀ k : Fin K,
      ∀ᵐ x ∂(volume.restrict Q), defectVec g J x (f₀ x) (df₀ x) k = 0 := by
    intro k
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_fin⟩
    have hmo0 : ∀ (x : Fin 2 → ℝ) (L : Fin 2 → Fin K → ℝ) (m : Fin K),
        mapOrtho g x L 0 m = orthoBasis0 g x 0 * L 0 m := by
      intro x L m; simp [mapOrtho, orthoBasis0]
    have hmo1 : ∀ (x : Fin 2 → ℝ) (L : Fin 2 → Fin K → ℝ) (m : Fin K),
        mapOrtho g x L 1 m = orthoBasis1 g x 0 * L 0 m + orthoBasis1 g x 1 * L 1 m := by
      intro x L m; simp [mapOrtho]
    have hdef_eq : ∀ (x : Fin 2 → ℝ) (y : Fin K → ℝ) (L : Fin 2 → Fin K → ℝ),
        defectVec g J x y L k =
        orthoBasis1 g x 0 * L 0 k + orthoBasis1 g x 1 * L 1 k -
        orthoBasis0 g x 0 * (J y *ᵥ L 0) k := by
      intro x y L
      have hJlin : (J y *ᵥ mapOrtho g x L 0) k = orthoBasis0 g x 0 * (J y *ᵥ L 0) k := by
        have hvec : mapOrtho g x L 0 = orthoBasis0 g x 0 • L 0 := by
          ext m; simp [hmo0]
        rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      simp only [defectVec, hmo1, hJlin]
    have hdef0_int : IntegrableOn (fun x => defectVec g J x (f₀ x) (df₀ x) k) Q volume := by
      simp_rw [hdef_eq]
      have h10 : IntegrableOn (fun x => orthoBasis1 g x 0 * df₀ x 0 k) Q volume := by
        have hm : MemLp (fun x => orthoBasis1 g x 0) 2 (volume.restrict Q) :=
          MemLp.of_bound ((he10_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas)
            Be10 ((ae_restrict_mem hQ_meas).mono fun x hx => by simpa [Real.norm_eq_abs] using hBe10 x hx)
        exact integrableOn_mul_of_memLp hm ((hdf_weak 0 k).2.1.mono_measure hQ_res_le)
      have h11 : IntegrableOn (fun x => orthoBasis1 g x 1 * df₀ x 1 k) Q volume := by
        have hm : MemLp (fun x => orthoBasis1 g x 1) 2 (volume.restrict Q) :=
          MemLp.of_bound ((he11_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas)
            Be11 ((ae_restrict_mem hQ_meas).mono fun x hx => by simpa [Real.norm_eq_abs] using hBe11 x hx)
        exact integrableOn_mul_of_memLp hm ((hdf_weak 1 k).2.1.mono_measure hQ_res_le)
      have h00 : IntegrableOn (fun x => orthoBasis0 g x 0 * (J (f₀ x) *ᵥ df₀ x 0) k) Q volume := by
        have hfn : (fun x => orthoBasis0 g x 0 * (J (f₀ x) *ᵥ df₀ x 0) k) =
            fun x => ∑ l : Fin K, (orthoBasis0 g x 0 * J (f₀ x) k l) * df₀ x 0 l := by
          ext x; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hfn]
        refine integrable_finsetSum Finset.univ fun l _ => ?_
        have hJ_bd : ∃ MJ : ℝ, 0 ≤ MJ ∧ ∀ z ∈ 𝒩, |J z k l| ≤ MJ := by
          by_cases hne : 𝒩.Nonempty
          · obtain ⟨z₀, _, hz₀⟩ := hT.1.exists_isMaxOn hne (hT.2.2.1 k l).continuous.abs.continuousOn
            exact ⟨|J z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
        obtain ⟨MJ, _hMJ_nn, hMJ⟩ := hJ_bd
        have hf₀_vec : AEStronglyMeasurable f₀ (volume.restrict Q) :=
          aestronglyMeasurable_fin_pi fun m => ((hf_weak m).2.1.aestronglyMeasurable).mono_measure hQ_res_le
        have hm : MemLp (fun x => orthoBasis0 g x 0 * J (f₀ x) k l) 2 (volume.restrict Q) := by
          refine MemLp.of_bound
            (((he00_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul
              ((hT.2.2.1 k l).continuous.comp_aestronglyMeasurable hf₀_vec))
            (Be00 * MJ) ?_
          filter_upwards [hf₀_in, ae_restrict_mem hQ_meas] with x hxN hxQ
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hBe00 x hxQ) (hMJ _ hxN) (abs_nonneg _) hBe00_nn
        exact integrableOn_mul_of_memLp hm ((hdf_weak 0 l).2.1.mono_measure hQ_res_le)
      exact (h10.add h11).sub h00
    refine ae_zero_of_integral_mul_bdd hQ_meas hdef0_int fun ψ hψ_meas hψ_bd => ?_
    -- Show ∫_Q defectVec_n * ψ → ∫_Q defectVec_0 * ψ
    have ht_weak : Tendsto (fun n => ∫ x in Q, defectVec g J x (f n x) (df n x) k * ψ x ∂volume)
        atTop (𝓝 (∫ x in Q, defectVec g J x (f₀ x) (df₀ x) k * ψ x ∂volume)) := by
      have hterm1 : Tendsto (fun n => ∫ x in Q, df n x 0 k * (orthoBasis1 g x 0 * ψ x) ∂volume)
          atTop (𝓝 (∫ x in Q, df₀ x 0 k * (orthoBasis1 g x 0 * ψ x) ∂volume)) := by
        have hm : MemLp (Q.indicator (fun x => orthoBasis1 g x 0 * ψ x)) 2 (volume.restrict Ω) := by
          have hQ_m : MemLp (fun x => orthoBasis1 g x 0 * ψ x) 2 (volume.restrict Q) :=
            MemLp.of_bound
              (((he10_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul hψ_meas)
              (Be10 * 1) ((ae_restrict_mem hQ_meas).mono fun x hx => by
                rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hBe10 x hx) (hψ_bd x hx) (abs_nonneg _) hBe10_nn)
          exact ((memLp_indicator_iff_restrict hQ_meas).mpr hQ_m).mono_measure Measure.restrict_le_self
        have hwk := (hdf_weak 0 k).2.2 _ hm
        have hrew : ∀ w : (Fin 2 → ℝ) → ℝ,
            ∫ x in Ω, w x * Q.indicator (fun x => orthoBasis1 g x 0 * ψ x) x ∂volume =
            ∫ x in Q, w x * (orthoBasis1 g x 0 * ψ x) ∂volume := by
          intro w
          have : (fun x => w x * Q.indicator (fun x => orthoBasis1 g x 0 * ψ x) x) =
              Q.indicator (fun x => w x * (orthoBasis1 g x 0 * ψ x)) := by
            ext x; by_cases hx : x ∈ Q <;> simp [hx]
          rw [this, setIntegral_indicator hQ_meas, Set.inter_eq_right.mpr hQ_sub]
        simpa only [hrew] using hwk
      have hterm2 : Tendsto (fun n => ∫ x in Q, df n x 1 k * (orthoBasis1 g x 1 * ψ x) ∂volume)
          atTop (𝓝 (∫ x in Q, df₀ x 1 k * (orthoBasis1 g x 1 * ψ x) ∂volume)) := by
        have hm : MemLp (Q.indicator (fun x => orthoBasis1 g x 1 * ψ x)) 2 (volume.restrict Ω) := by
          have hQ_m : MemLp (fun x => orthoBasis1 g x 1 * ψ x) 2 (volume.restrict Q) :=
            MemLp.of_bound
              (((he11_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul hψ_meas)
              (Be11 * 1) ((ae_restrict_mem hQ_meas).mono fun x hx => by
                rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hBe11 x hx) (hψ_bd x hx) (abs_nonneg _) hBe11_nn)
          exact ((memLp_indicator_iff_restrict hQ_meas).mpr hQ_m).mono_measure Measure.restrict_le_self
        have hwk := (hdf_weak 1 k).2.2 _ hm
        have hrew : ∀ w : (Fin 2 → ℝ) → ℝ,
            ∫ x in Ω, w x * Q.indicator (fun x => orthoBasis1 g x 1 * ψ x) x ∂volume =
            ∫ x in Q, w x * (orthoBasis1 g x 1 * ψ x) ∂volume := by
          intro w
          have : (fun x => w x * Q.indicator (fun x => orthoBasis1 g x 1 * ψ x) x) =
              Q.indicator (fun x => w x * (orthoBasis1 g x 1 * ψ x)) := by
            ext x; by_cases hx : x ∈ Q <;> simp [hx]
          rw [this, setIntegral_indicator hQ_meas, Set.inter_eq_right.mpr hQ_sub]
        simpa only [hrew] using hwk
      have hterm3 : Tendsto (fun n => ∫ x in Q, (J (f n x) *ᵥ df n x 0) k * (orthoBasis0 g x 0 * ψ x) ∂volume)
          atTop (𝓝 (∫ x in Q, (J (f₀ x) *ᵥ df₀ x 0) k * (orthoBasis0 g x 0 * ψ x) ∂volume)) := by
        have hψ0_meas : AEStronglyMeasurable (fun x => orthoBasis0 g x 0 * ψ x) (volume.restrict Q) :=
          ((he00_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul hψ_meas
        refine tendsto_integral_matMul_on_square hΩ hL hδ hsub hT.1 hT.2.2.1
          (fun n => (hf_geom n).mono fun _ h => h.1) hf₀_in hf_strong
          (fun n m => ((hf_weak m).1 n).aestronglyMeasurable)
          (fun m => (hf_weak m).2.1.aestronglyMeasurable)
          (fun l => hdf_weak 0 l) hψ0_meas (Bψ := Be00) (fun x hx => by
            rw [abs_mul]; exact le_trans (mul_le_mul (hBe00 x hx) (hψ_bd x hx) (abs_nonneg _) hBe00_nn) (by linarith)) k
      have hsplit : ∀ (y : (Fin 2 → ℝ) → (Fin K → ℝ)) (L : (Fin 2 → ℝ) → Fin 2 → Fin K → ℝ)
          (hy_in : ∀ᵐ x ∂(volume.restrict Q), y x ∈ 𝒩)
          (hy_meas : ∀ m, AEStronglyMeasurable (fun x => y x m) (volume.restrict Q))
          (hL_mem : ∀ i l, MemLp (fun x => L x i l) 2 (volume.restrict Q)),
          ∫ x in Q, defectVec g J x (y x) (L x) k * ψ x ∂volume =
          (∫ x in Q, L x 0 k * (orthoBasis1 g x 0 * ψ x) ∂volume) +
          (∫ x in Q, L x 1 k * (orthoBasis1 g x 1 * ψ x) ∂volume) -
          (∫ x in Q, (J (y x) *ᵥ L x 0) k * (orthoBasis0 g x 0 * ψ x) ∂volume) := by
        intro y L hy_in hy_meas hL_mem
        have hi1 : IntegrableOn (fun x => L x 0 k * (orthoBasis1 g x 0 * ψ x)) Q volume :=
          integrableOn_mul_of_memLp (hL_mem 0 k) (MemLp.of_bound
            (((he10_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul hψ_meas)
            Be10 ((ae_restrict_mem hQ_meas).mono fun x hx => by
              rw [Real.norm_eq_abs, abs_mul]; exact le_trans (mul_le_mul (hBe10 x hx) (hψ_bd x hx) (abs_nonneg _) hBe10_nn) (by linarith)))
        have hi2 : IntegrableOn (fun x => L x 1 k * (orthoBasis1 g x 1 * ψ x)) Q volume :=
          integrableOn_mul_of_memLp (hL_mem 1 k) (MemLp.of_bound
            (((he11_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul hψ_meas)
            Be11 ((ae_restrict_mem hQ_meas).mono fun x hx => by
              rw [Real.norm_eq_abs, abs_mul]; exact le_trans (mul_le_mul (hBe11 x hx) (hψ_bd x hx) (abs_nonneg _) hBe11_nn) (by linarith)))
        have hi3 : IntegrableOn (fun x => (J (y x) *ᵥ L x 0) k * (orthoBasis0 g x 0 * ψ x)) Q volume := by
          have hfn : (fun x => (J (y x) *ᵥ L x 0) k * (orthoBasis0 g x 0 * ψ x)) =
              fun x => ∑ l : Fin K, L x 0 l * (J (y x) k l * orthoBasis0 g x 0 * ψ x) := by
            ext x; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hfn]
          refine integrable_finsetSum Finset.univ fun l _ => ?_
          have hJ_bd : ∃ MJ : ℝ, 0 ≤ MJ ∧ ∀ z ∈ 𝒩, |J z k l| ≤ MJ := by
            by_cases hne : 𝒩.Nonempty
            · obtain ⟨z₀, _, hz₀⟩ := hT.1.exists_isMaxOn hne (hT.2.2.1 k l).continuous.abs.continuousOn
              exact ⟨|J z₀ k l|, abs_nonneg _, fun z hz => hz₀ hz⟩
            · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz => by simp [hne] at hz⟩
          obtain ⟨MJ, hMJ_nn, hMJ⟩ := hJ_bd
          have hy_vec : AEStronglyMeasurable y (volume.restrict Q) := aestronglyMeasurable_fin_pi hy_meas
          exact integrableOn_mul_of_memLp (hL_mem 0 l) (MemLp.of_bound
            ((((hT.2.2.1 k l).continuous.comp_aestronglyMeasurable hy_vec).mul
              ((he00_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas)).mul hψ_meas)
            (MJ * Be00) (by
              filter_upwards [hy_in, ae_restrict_mem hQ_meas] with x hxN hxQ
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have h1 := mul_le_mul (hMJ _ hxN) (hBe00 x hxQ) (abs_nonneg _) hMJ_nn
              have h2 := mul_le_mul h1 (hψ_bd x hxQ) (abs_nonneg _) (mul_nonneg hMJ_nn hBe00_nn)
              linarith))
        have hi12 : IntegrableOn (fun x => L x 0 k * (orthoBasis1 g x 0 * ψ x) +
            L x 1 k * (orthoBasis1 g x 1 * ψ x)) Q volume := hi1.add hi2
        rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3]
        congr 1; ext x; rw [hdef_eq]; ring
      have hrew_n : ∀ n, ∫ x in Q, defectVec g J x (f n x) (df n x) k * ψ x ∂volume =
          (∫ x in Q, df n x 0 k * (orthoBasis1 g x 0 * ψ x) ∂volume) +
          (∫ x in Q, df n x 1 k * (orthoBasis1 g x 1 * ψ x) ∂volume) -
          (∫ x in Q, (J (f n x) *ᵥ df n x 0) k * (orthoBasis0 g x 0 * ψ x) ∂volume) := fun n =>
        hsplit (f n) (df n) (ae_mono hQ_res_le ((hf_geom n).mono fun _ h => h.1))
          (fun m => ((hf_weak m).1 n).aestronglyMeasurable.mono_measure hQ_res_le)
          (fun i l => ((hdf_weak i l).1 n).mono_measure hQ_res_le)
      have hrew_0 : ∫ x in Q, defectVec g J x (f₀ x) (df₀ x) k * ψ x ∂volume =
          (∫ x in Q, df₀ x 0 k * (orthoBasis1 g x 0 * ψ x) ∂volume) +
          (∫ x in Q, df₀ x 1 k * (orthoBasis1 g x 1 * ψ x) ∂volume) -
          (∫ x in Q, (J (f₀ x) *ᵥ df₀ x 0) k * (orthoBasis0 g x 0 * ψ x) ∂volume) :=
        hsplit f₀ df₀ hf₀_in
          (fun m => (hf_weak m).2.1.aestronglyMeasurable.mono_measure hQ_res_le)
          (fun i l => (hdf_weak i l).2.1.mono_measure hQ_res_le)
      simp_rw [hrew_n]
      rw [hrew_0]
      exact (hterm1.add hterm2).sub hterm3
    -- Show ∫_Q defectVec_n * ψ → 0 from ∫_Ω distSqCO2 * √det g → 0
    have ht_zero : Tendsto (fun n => ∫ x in Q, defectVec g J x (f n x) (df n x) k * ψ x ∂volume)
        atTop (𝓝 0) := by
      have hbound : ∀ n,
          |∫ x in Q, defectVec g J x (f n x) (df n x) k * ψ x ∂volume| ≤
          L * Real.sqrt ((2 / cg) *
            ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume) := by
        intro n
        -- defectVec_n k is in L²(Q)
        have hdn_mem : MemLp (fun x => defectVec g J x (f n x) (df n x) k) 2 (volume.restrict Q) := by
          have hfn_vec : AEStronglyMeasurable (f n) (volume.restrict Q) :=
            aestronglyMeasurable_fin_pi fun m => ((hf_weak m).1 n).aestronglyMeasurable.mono_measure hQ_res_le
          have hmeas : AEStronglyMeasurable (fun x => defectVec g J x (f n x) (df n x) k) (volume.restrict Q) := by
            simp_rw [hdef_eq]
            refine ((((he10_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul
              (((hdf_weak 0 k).1 n).aestronglyMeasurable.mono_measure hQ_res_le)).add
              (((he11_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul
              (((hdf_weak 1 k).1 n).aestronglyMeasurable.mono_measure hQ_res_le))).sub ?_
            have hJ0 : (fun x => orthoBasis0 g x 0 * (J (f n x) *ᵥ df n x 0) k) =
                fun x => ∑ l : Fin K, orthoBasis0 g x 0 * J (f n x) k l * df n x 0 l := by
              ext x; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hJ0]
            have hsum_m := Finset.aestronglyMeasurable_sum Finset.univ fun (l : Fin K) _ =>
              (((he00_cont.mono (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)).aestronglyMeasurable hQ_meas).mul
                ((hT.2.2.1 k l).continuous.comp_aestronglyMeasurable hfn_vec)).mul
                (((hdf_weak 0 l).1 n).aestronglyMeasurable.mono_measure hQ_res_le)
            exact hsum_m.congr (Eventually.of_forall fun x => by simp)
          -- Bound by (2 / cg) * distSqCO2 * √det g which is integrable on Q!
          have hsq_int : IntegrableOn (fun x => defectVec g J x (f n x) (df n x) k ^ 2) Q volume := by
            refine (((hdist_int n).mono_set hQ_sub).const_mul (2 / cg)).mono' (hmeas.pow 2) ?_
            filter_upwards [ae_mono hQ_res_le (hf_geom n), ae_restrict_mem hQ_meas] with x hx hxQ
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h2d := two_mul_distSqCO2_eq_defect_sq (g := g) (x := x) hT hx.1 hx.2.1
            have hk_le : defectVec g J x (f n x) (df n x) k ^ 2 ≤ 2 * distSqCO2 g J x (f n x) (df n x) := by
              rw [h2d]; exact Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ k)
            have hdist_nn : 0 ≤ distSqCO2 g J x (f n x) (df n x) := by
              have : 0 ≤ 2 * distSqCO2 g J x (f n x) (df n x) := by
                rw [h2d]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
              linarith
            have hcg_x := hcg_le x hxQ
            have hmul : cg * (2 * distSqCO2 g J x (f n x) (df n x)) ≤
                2 * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) := by
              nlinarith
            have hdiv : 2 * distSqCO2 g J x (f n x) (df n x) ≤
                (2 / cg) * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) := by
              have h1 := (le_div_iff₀ hcg_pos).mpr (by linarith : (2 * distSqCO2 g J x (f n x) (df n x)) * cg ≤
                2 * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)))
              linarith [show 2 * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) / cg =
                (2 / cg) * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) by ring]
            exact le_trans hk_le hdiv
          exact (memLp_two_iff_integrable_sq hmeas).mpr hsq_int
        have hψ_memQ : MemLp ψ 2 (volume.restrict Q) :=
          MemLp.of_bound hψ_meas 1 ((ae_restrict_mem hQ_meas).mono fun x hx => by
            simpa [Real.norm_eq_abs] using hψ_bd x hx)
        have hin := abs_real_inner_le_norm (hdn_mem.toLp _) (hψ_memQ.toLp _)
        have h1 : inner ℝ (hdn_mem.toLp _) (hψ_memQ.toLp _) =
            ∫ x in Q, defectVec g J x (f n x) (df n x) k * ψ x ∂volume := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hdn_mem.coeFn_toLp, hψ_memQ.coeFn_toLp] with x hx1 hx2
          simp only [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hψ_norm : ‖hψ_memQ.toLp _‖ ≤ L := by
          have hsq : ‖hψ_memQ.toLp _‖ ^ 2 ≤ L ^ 2 := by
            rw [← l2_integral_sq_eq_norm_sq hψ_memQ]
            calc ∫ x in Q, ψ x ^ 2 ∂volume
                ≤ ∫ _ in Q, (1 : ℝ) ∂volume := by
                  refine setIntegral_mono_on (integrableOn_sq_of_memLp hψ_memQ)
                    (integrableOn_const (hs := hQ_fin.ne)) hQ_meas fun x hx => ?_
                  nlinarith [sq_abs (ψ x), abs_nonneg (ψ x), hψ_bd x hx]
              _ = L ^ 2 := by
                  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_sqSet_real hL]
          nlinarith [norm_nonneg (hψ_memQ.toLp _)]
        have hdn_norm : ‖hdn_mem.toLp _‖ ≤
            Real.sqrt ((2 / cg) *
              ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume) := by
          have hsq : ‖hdn_mem.toLp _‖ ^ 2 ≤
              (2 / cg) * ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume := by
            rw [← l2_integral_sq_eq_norm_sq hdn_mem]
            have hle1 : ∫ x in Q, defectVec g J x (f n x) (df n x) k ^ 2 ∂volume ≤
                ∫ x in Q, (2 / cg) * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) ∂volume := by
              refine integral_mono_ae (integrableOn_sq_of_memLp hdn_mem)
                (((hdist_int n).mono_set hQ_sub).const_mul (2 / cg)) ?_
              filter_upwards [ae_mono hQ_res_le (hf_geom n), ae_restrict_mem hQ_meas] with x hx hxQ
              have h2d := two_mul_distSqCO2_eq_defect_sq (g := g) (x := x) hT hx.1 hx.2.1
              have hk_le : defectVec g J x (f n x) (df n x) k ^ 2 ≤ 2 * distSqCO2 g J x (f n x) (df n x) := by
                rw [h2d]; exact Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ k)
              have hdist_nn : 0 ≤ distSqCO2 g J x (f n x) (df n x) := by
                have : 0 ≤ 2 * distSqCO2 g J x (f n x) (df n x) := by
                  rw [h2d]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
                linarith
              have hcg_x := hcg_le x hxQ
              have hdiv : 2 * distSqCO2 g J x (f n x) (df n x) ≤
                  (2 / cg) * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) := by
                have h2 := (le_div_iff₀ hcg_pos).mpr (by nlinarith : (2 * distSqCO2 g J x (f n x) (df n x)) * cg ≤
                  2 * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)))
                linarith [show 2 * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) / cg =
                  (2 / cg) * (distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) by ring]
              exact le_trans hk_le hdiv
            rw [integral_const_mul] at hle1
            have hnonneg_Ω : ∀ᵐ x ∂(volume.restrict Ω),
                0 ≤ distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) := by
              filter_upwards [hf_geom n] with x hx
              have h2d := two_mul_distSqCO2_eq_defect_sq (g := g) (x := x) hT hx.1 hx.2.1
              have hdist_nn : 0 ≤ distSqCO2 g J x (f n x) (df n x) := by
                have : 0 ≤ 2 * distSqCO2 g J x (f n x) (df n x) := by
                  rw [h2d]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
                linarith
              exact mul_nonneg hdist_nn (Real.sqrt_nonneg _)
            have hle2 : ∫ x in Q, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume ≤
                ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume :=
              setIntegral_mono_set (hdist_int n) hnonneg_Ω hQ_sub.eventuallyLE
            exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 (by positivity))
          rw [← Real.sqrt_sq (norm_nonneg (hdn_mem.toLp _))]
          exact Real.sqrt_le_sqrt hsq
        rw [h1] at hin
        have hmul := mul_le_mul hdn_norm hψ_norm (norm_nonneg _) (Real.sqrt_nonneg _)
        linarith
      rw [Metric.tendsto_atTop]
      intro η hη
      have ht_rhs : Tendsto (fun n => L * Real.sqrt ((2 / cg) *
          ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (2 / cg) *
            ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume)
            atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hdist_tend
        have h2 : Tendsto (fun n => Real.sqrt ((2 / cg) *
            ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume))
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
        simpa using tendsto_const_nhds.mul h2
      rw [Metric.tendsto_atTop] at ht_rhs
      obtain ⟨N₀, hN₀⟩ := ht_rhs η hη
      refine ⟨N₀, fun n hn => ?_⟩
      have h1 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hbound n) h1
    exact tendsto_nhds_unique ht_weak ht_zero
  -- Combine Steps 2, 3, 5 via isInCO2_of_defect_zero
  have htang_all : ∀ᵐ x ∂(volume.restrict Q), ∀ i : Fin 2, P (f₀ x) *ᵥ df₀ x i = df₀ x i := by
    rw [ae_all_iff]
    intro i
    have hk : ∀ᵐ x ∂(volume.restrict Q), ∀ k : Fin K, (P (f₀ x) *ᵥ df₀ x i) k = df₀ x i k :=
      ae_all_iff.mpr (htang i)
    filter_upwards [hk] with x hx
    ext k; exact hx k
  have hdef_all : ∀ᵐ x ∂(volume.restrict Q), ∀ k : Fin K, defectVec g J x (f₀ x) (df₀ x) k = 0 :=
    ae_all_iff.mpr hdef_zero
  filter_upwards [hf₀_in, htang_all, hdef_all] with x hxN hxT hxD
  exact ⟨hxN, isInCO2_of_defect_zero hT hxN hxT hxD⟩

/-! ### Section 7: Covering an open set `Ω ⊆ ℝ²` by countably many compactly contained rational squares -/

lemma open_eq_iUnion_rational_squares {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) :
    Ω = ⋃ (t : {q : ℚ × ℚ × ℚ // (0 : ℝ) < (q.2.2 : ℝ) ∧
        closedSq ((q.1 : ℝ) - (q.2.2 : ℝ) / 2) ((q.2.1 : ℝ) - (q.2.2 : ℝ) / 2)
          (2 * (q.2.2 : ℝ)) ⊆ Ω}),
      sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ) := by
  ext x
  constructor
  · intro hx
    rw [Metric.isOpen_iff] at hΩ
    obtain ⟨r, hr, hball⟩ := hΩ x hx
    obtain ⟨L_q, hL_pos_q, hL_lt⟩ := exists_rat_btwn (show (0 : ℝ) < r / 4 by linarith)
    obtain ⟨q₀, hq₀_lt, hq₀_gt⟩ := exists_rat_btwn (show x 0 - (L_q : ℝ) < x 0 by linarith)
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (show x 1 - (L_q : ℝ) < x 1 by linarith)
    have hsub : closedSq ((q₀ : ℝ) - (L_q : ℝ) / 2) ((q₁ : ℝ) - (L_q : ℝ) / 2) (2 * (L_q : ℝ)) ⊆ Ω := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i
      rw [Real.norm_eq_abs, abs_lt, Pi.sub_apply]
      match i with
      | 0 => constructor <;> linarith [hy.1.1, hy.1.2]
      | 1 => constructor <;> linarith [hy.2.1, hy.2.2]
    refine Set.mem_iUnion.mpr ⟨⟨(q₀, q₁, L_q), hL_pos_q, hsub⟩, ?_⟩
    exact ⟨⟨hq₀_gt, by linarith⟩, ⟨hq₁_gt, by linarith⟩⟩
  · intro hx
    obtain ⟨⟨⟨q₀, q₁, L_q⟩, hL_pos, hsub⟩, hmem⟩ := Set.mem_iUnion.mp hx
    exact hsub ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩,
                ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩

end

end OMA.Mo363410Proof

open OMA.S_mo_363410 OMA.Mo363410Proof MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_363410.main := by
  intro K Ω g 𝒩 P J f df f₀ df₀ hΩ hg hT hwd_n hwd_0 hf_weak hdf_weak hf_geom hdist_int hdist_tend
  let Idx := {q : ℚ × ℚ × ℚ // (0 : ℝ) < (q.2.2 : ℝ) ∧
      closedSq ((q.1 : ℝ) - (q.2.2 : ℝ) / 2) ((q.2.1 : ℝ) - (q.2.2 : ℝ) / 2)
        (2 * (q.2.2 : ℝ)) ⊆ Ω}
  have hcov : Ω = ⋃ t : Idx, sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ) :=
    open_eq_iUnion_rational_squares hΩ
  have hsq_ok : ∀ t : Idx,
      ∀ᵐ x ∂(volume.restrict (sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ))),
        f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x) := by
    intro ⟨⟨q₀, q₁, L_q⟩, hL_pos, hsub⟩
    have hδ_pos : 0 < (L_q : ℝ) / 2 := by linarith
    have hsub' : closedSq ((q₀ : ℝ) - (L_q : ℝ) / 2) ((q₁ : ℝ) - (L_q : ℝ) / 2)
        ((L_q : ℝ) + 2 * ((L_q : ℝ) / 2)) ⊆ Ω := by
      simpa [show (L_q : ℝ) + 2 * ((L_q : ℝ) / 2) = 2 * (L_q : ℝ) by ring] using hsub
    exact conformality_on_square hΩ hL_pos hδ_pos hsub' hg hT hwd_n hwd_0 hf_weak hdf_weak
      hf_geom hdist_int hdist_tend
  rw [hcov]
  rw [ae_restrict_iff' (MeasurableSet.iUnion fun t => measurableSet_sqSet _ _ _)]
  have hbad_zero : volume (⋃ t : Idx,
      {x ∈ sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ) |
        ¬ (f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x))}) = 0 := by
    refine measure_iUnion_null fun t => ?_
    have ht := hsq_ok t
    rw [ae_restrict_iff' (measurableSet_sqSet _ _ _), ae_iff] at ht
    have hset : {x | x ∈ sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ) ∧
        ¬ (f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x))} =
        {a | ¬ (a ∈ sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ) →
          f₀ a ∈ 𝒩 ∧ IsInCO2 g P J a (f₀ a) (df₀ a))} := by
      ext x; simp [Classical.not_imp]
    rw [hset]; exact ht
  rw [ae_iff]
  refine measure_mono_null ?_ hbad_zero
  intro x hx
  have hx' : x ∈ (⋃ t : Idx, sqSet (t.1.1 : ℝ) (t.1.2.1 : ℝ) (t.1.2.2 : ℝ)) ∧
      ¬ (f₀ x ∈ 𝒩 ∧ IsInCO2 g P J x (f₀ x) (df₀ x)) :=
    Classical.not_imp.mp hx
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx'.1
  exact Set.mem_iUnion.mpr ⟨t, ht, hx'.2⟩


