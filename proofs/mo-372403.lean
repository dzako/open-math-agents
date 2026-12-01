import OMAStatements.S_mo_372403
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory Set Filter
open scoped NNReal Topology Matrix

namespace OMA.P_mo_372403

private def D₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
private def B₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

private lemma B₀_subset_D₀ : B₀ ⊆ D₀ := fun _ hp => le_of_lt (α := ℝ) hp

private lemma norm_sq_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_euclidean2]

private lemma mem_closedBall_iff_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    have h1 : ‖x‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg x]
    simpa [norm_sq_euclidean2] using h1
  · intro hx
    rw [norm_euclidean2]
    exact Real.sqrt_le_one.mpr hx

private lemma mem_ball_iff_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  constructor
  · intro hx
    have h1 : ‖x‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg x]
    simpa [norm_sq_euclidean2] using h1
  · intro hx
    rw [norm_euclidean2]
    calc Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hx
      _ = 1 := Real.sqrt_one

private lemma so2_mul_transpose {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : R * Rᵀ = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR
  rcases hR with ⟨h00, h01, hsq⟩
  rw [h01] at hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← h00, h01] <;> linarith

private lemma so2_transpose_mul {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : Rᵀ * R = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR
  rcases hR with ⟨h00, h01, hsq⟩
  rw [h01] at hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← h00, h01] <;> linarith

private lemma so2_det {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : R.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2

private lemma so2_transpose_mem {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR ⊢
  rcases hR with ⟨h00, h01, hsq⟩
  refine ⟨h00, by simp [h01], ?_⟩
  simpa [h01] using hsq

/-- For `R ∈ SO(2)`, `R.toEuclideanLin` preserves Euclidean norm. -/
private lemma norm_toEuclideanLin_of_mem_SO2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖R.toEuclideanLin x‖ = ‖x‖ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR
  rcases hR with ⟨h00, h01, hsq⟩
  rw [norm_euclidean2, norm_euclidean2]
  congr 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  rw [← h00, h01]
  rw [h01] at hsq
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsq

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin 2)` induced by `R ∈ SO(2)`. -/
private noncomputable def so2LinearIsometryEquiv {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := R.toEuclideanLin
  invFun := Rᵀ.toEuclideanLin
  map_add' := R.toEuclideanLin.map_add
  map_smul' := R.toEuclideanLin.map_smul
  left_inv x := by
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, so2_transpose_mul hR, Matrix.one_mulVec]
  right_inv x := by
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, so2_mul_transpose hR, Matrix.one_mulVec]
  norm_map' := norm_toEuclideanLin_of_mem_SO2 hR

private lemma so2LinearIsometryEquiv_apply {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    so2LinearIsometryEquiv hR x = R.toEuclideanLin x := rfl

private lemma so2LinearIsometryEquiv_symm_apply {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (so2LinearIsometryEquiv hR).symm x = Rᵀ.toEuclideanLin x := rfl

private lemma so2_isValidDiskMap_left {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    OMA.S_mo_372403.IsValidDiskMap A B A.toEuclideanLin := by
  let e := so2LinearIsometryEquiv hA
  refine ⟨⟨1, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    have hd : dist (A.toEuclideanLin x) (A.toEuclideanLin y) = dist x y := e.isometry.dist_eq x y
    rw [hd]
  · ext y
    simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [norm_toEuclideanLin_of_mem_SO2 hA]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [e.symm.norm_map] using hy
  · refine Filter.Eventually.of_forall fun x => Or.inl ?_
    exact A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  · refine (ae_restrict_iff' measurableSet_closedBall).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    refine ⟨e.symm y, ⟨?_, e.apply_symm_apply y⟩, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      simpa [e.symm.norm_map] using hy
    · rintro x ⟨_, hux⟩
      have : e x = y := hux
      rw [← this, e.symm_apply_apply]

private lemma so2_isValidDiskMap_right {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    OMA.S_mo_372403.IsValidDiskMap A B B.toEuclideanLin := by
  have h := so2_isValidDiskMap_left (A := B) (B := A) hB
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  filter_upwards [h.2.2.1] with x hx
  exact hx.symm

/-- Existence of a unit vector in `ker (A - B)` when `rank (A - B) = 1`. -/
private lemma exists_unit_ker_sub {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hrank : (A - B).rank = 1) :
    ∃ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 ∧ A *ᵥ v = B *ᵥ v := by
  have hkr := LinearMap.finrank_range_add_finrank_ker (A - B).mulVecLin
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hr : Module.finrank ℝ (LinearMap.range (A - B).mulVecLin) = 1 := hrank
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (A - B).mulVecLin) := by omega
  have hker_ne : LinearMap.ker (A - B).mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv₀_eq : A *ᵥ v₀ = B *ᵥ v₀ := by
    have h0 : (A - B) *ᵥ v₀ = 0 := hv₀_mem
    rw [Matrix.sub_mulVec, sub_eq_zero] at h0
    exact h0
  have hsq_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
    by_contra hle
    have hle' : v₀ 0 ^ 2 + v₀ 1 ^ 2 ≤ 0 := not_lt.mp hle
    have h0 : v₀ 0 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1)]
    have h1 : v₀ 1 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1)]
    apply hv₀_ne
    ext i
    fin_cases i <;> assumption
  let r := Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  refine ⟨r⁻¹ • v₀, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hrsq : r ^ 2 = v₀ 0 ^ 2 + v₀ 1 ^ 2 := Real.sq_sqrt hsq_pos.le
    field_simp [hr_pos.ne']
    nlinarith
  · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hv₀_eq]

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h1 using 1
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub h0
  simpa only [sub_zero] using hsub

/-- Horizontal-slice integration: if `f, g` are continuous on `D₀`, horizontally Lipschitz,
and satisfy `∂₁f = lam, ∂₁g = 0` a.e. on `B₀`, then `f(t, c) = f(0, c) + lam * t` and
`g(t, c) = g(0, c)` everywhere on `D₀`. -/
private lemma horiz_structure_on_disk
    {f g : ℝ × ℝ → ℝ} {lam : ℝ} {K : ℝ≥0}
    (hf_cont : ContinuousOn f D₀) (hg_cont : ContinuousOn g D₀)
    (hf_lip : ∀ c a b, (∀ t ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun t => f (t, c)) (uIcc a b))
    (hg_lip : ∀ c a b, (∀ t ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun t => g (t, c)) (uIcc a b))
    (hGood_ae : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p ∈ B₀ →
      HasDerivAt (fun s => f (s, p.2)) lam p.1 ∧ HasDerivAt (fun s => g (s, p.2)) 0 p.1) :
    ∀ p ∈ D₀, f p = f (0, p.2) + lam * p.1 ∧ g p = g (0, p.2) := by
  have hGood_horiz_ae : ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), (t, c) ∈ B₀ →
      HasDerivAt (fun s => f (s, c)) lam t ∧ HasDerivAt (fun s => g (s, c)) 0 t := by
    have hswap : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), (p.2, p.1) ∈ B₀ →
        HasDerivAt (fun s => f (s, p.1)) lam p.2 ∧ HasDerivAt (fun s => g (s, p.1)) 0 p.2 := by
      simpa [Prod.swap] using Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGood_ae
    exact Measure.ae_ae_of_ae_prod hswap
  have h_good_c : ∀ c : ℝ,
      (∀ᵐ t ∂(volume : Measure ℝ), (t, c) ∈ B₀ →
        HasDerivAt (fun s => f (s, c)) lam t ∧ HasDerivAt (fun s => g (s, c)) 0 t) →
      ∀ t : ℝ, (t, c) ∈ B₀ → f (t, c) = f (0, c) + lam * t ∧ g (t, c) = g (0, c) := by
    intro c hc t htB₀
    have hmem_B₀ : ∀ s ∈ uIcc 0 t, (s, c) ∈ B₀ := by
      intro s hs
      have hs_sq : s ^ 2 ≤ t ^ 2 := by
        rw [mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      change s ^ 2 + c ^ 2 < 1
      change t ^ 2 + c ^ 2 < 1 at htB₀
      linarith
    have hmem_D₀ : ∀ s ∈ uIcc 0 t, (s, c) ∈ D₀ := fun s hs => B₀_subset_D₀ (hmem_B₀ s hs)
    have hf_ac : AbsolutelyContinuousOnInterval (fun s => f (s, c)) 0 t :=
      (hf_lip c 0 t hmem_D₀).absolutelyContinuousOnInterval
    have hlin_ac : AbsolutelyContinuousOnInterval (fun s => lam * s) 0 t := by
      have hlip : LipschitzOnWith ⟨|lam|, abs_nonneg lam⟩ (fun s => lam * s) (uIcc 0 t) := by
        intro x _ y _
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          ENNReal.ofReal_mul (abs_nonneg lam), ENNReal.ofReal_eq_coe_nnreal (abs_nonneg lam)]
        rfl
      exact hlip.absolutelyContinuousOnInterval
    have hsub_ac : AbsolutelyContinuousOnInterval (fun s => f (s, c) - lam * s) 0 t :=
      hf_ac.sub hlin_ac
    have hsub_zero : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIcc 0 t →
        HasDerivAt (fun s => f (s, c) - lam * s) 0 s := by
      filter_upwards [hc] with s hs hsI
      have hd1 := (hs (hmem_B₀ s hsI)).1
      have hd2 : HasDerivAt (fun s => lam * s) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      have hd3 := hd1.sub hd2
      rw [sub_self] at hd3
      exact hd3
    obtain ⟨Cf, hCf⟩ := hsub_ac.const_of_ae_hasDerivAt_zero hsub_zero
    have hf_eq : f (t, c) = f (0, c) + lam * t := by
      have h0 : f (0, c) - lam * 0 = Cf := hCf 0 left_mem_uIcc
      have ht : f (t, c) - lam * t = Cf := hCf t right_mem_uIcc
      linarith
    have hg_ac : AbsolutelyContinuousOnInterval (fun s => g (s, c)) 0 t :=
      (hg_lip c 0 t hmem_D₀).absolutelyContinuousOnInterval
    have hg_zero : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIcc 0 t →
        HasDerivAt (fun s => g (s, c)) 0 s := by
      filter_upwards [hc] with s hs hsI
      exact (hs (hmem_B₀ s hsI)).2
    obtain ⟨Cg, hCg⟩ := hg_ac.const_of_ae_hasDerivAt_zero hg_zero
    have hg_eq : g (t, c) = g (0, c) := by
      have h0 := hCg 0 left_mem_uIcc
      have ht := hCg t right_mem_uIcc
      linarith
    exact ⟨hf_eq, hg_eq⟩
  have h_on_B₀ : ∀ p ∈ B₀, f p = f (0, p.2) + lam * p.1 ∧ g p = g (0, p.2) := by
    rintro ⟨t, c⟩ hB0
    have hopen : IsOpen {c' : ℝ | t ^ 2 + c' ^ 2 < 1} :=
      isOpen_lt (continuous_const.add (continuous_id.pow 2)) continuous_const
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen c hB0
    let GoodC : Set ℝ := {c' : ℝ | ∀ᵐ s ∂(volume : Measure ℝ), (s, c') ∈ B₀ →
      HasDerivAt (fun x => f (x, c')) lam s ∧ HasDerivAt (fun x => g (x, c')) 0 s}
    have hpick : ∀ n : ℕ, ∃ c' : ℝ, |c' - c| < min δ (1 / ((n : ℝ) + 1)) ∧ c' ∈ GoodC := by
      intro n
      set ε := min δ (1 / ((n : ℝ) + 1))
      have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
      have hpos_vol : 0 < volume (Ioo (c - ε) (c + ε)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hnonempty : (Ioo (c - ε) (c + ε) ∩ GoodC).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Ioo (c - ε) (c + ε) ⊆ GoodCᶜ := fun x hx hxG => by
          have : x ∈ (∅ : Set ℝ) := hemp ▸ ⟨hx, hxG⟩; exact this
        exact hpos_vol.ne' (measure_mono_null hsub (ae_iff.mp hGood_horiz_ae))
      obtain ⟨c', hcI, hcG⟩ := hnonempty
      refine ⟨c', abs_lt.mpr ⟨by linarith [hcI.1], by linarith [hcI.2]⟩, hcG⟩
    choose cs hcs_dist hcs_good using hpick
    have hcs_lim : Tendsto cs atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 : |cs n - c| < 1 / ((n : ℝ) + 1) :=
        lt_of_lt_of_le (hcs_dist n) (min_le_right _ _)
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    have hcs_mem : ∀ n, (t, cs n) ∈ B₀ := fun n => by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le (hcs_dist n) (min_le_left _ _)
    have hcs_eq : ∀ n, f (t, cs n) = f (0, cs n) + lam * t ∧ g (t, cs n) = g (0, cs n) :=
      fun n => h_good_c (cs n) (hcs_good n) t (hcs_mem n)
    have hmem_0 : ∀ n, (0, cs n) ∈ D₀ := fun n => by
      have := hcs_mem n; change t ^ 2 + cs n ^ 2 < 1 at this
      change (0 : ℝ) ^ 2 + cs n ^ 2 ≤ 1; nlinarith
    have h0D : (0, c) ∈ D₀ := by
      change t ^ 2 + c ^ 2 < 1 at hB0; change (0 : ℝ) ^ 2 + c ^ 2 ≤ 1; nlinarith
    have htD : (t, c) ∈ D₀ := B₀_subset_D₀ hB0
    have hlim_t : Tendsto (fun n => (t, cs n)) atTop (𝓝[D₀] (t, c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hcs_lim) (Eventually.of_forall fun n => B₀_subset_D₀ (hcs_mem n))
    have hlim_0 : Tendsto (fun n => (0, cs n)) atTop (𝓝[D₀] (0, c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hcs_lim) (Eventually.of_forall hmem_0)
    constructor
    · exact tendsto_nhds_unique ((hf_cont (t, c) htD).tendsto.comp hlim_t)
        ((((hf_cont (0, c) h0D).tendsto.comp hlim_0).add (tendsto_const_nhds (x := lam * t))).congr
          fun n => (hcs_eq n).1.symm)
    · exact tendsto_nhds_unique ((hg_cont (t, c) htD).tendsto.comp hlim_t)
        (((hg_cont (0, c) h0D).tendsto.comp hlim_0).congr fun n => (hcs_eq n).2.symm)
  rintro ⟨t, c⟩ hD0
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_lim : Tendsto r atTop (𝓝 1) := tendsto_one_sub_inv_add_two
  have hr_lt : ∀ n, r n < 1 := fun n => by
    simp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hr_pos : ∀ n, 0 < r n := fun n => by
    simp only [r]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hmem_B : ∀ n, (r n * t, r n * c) ∈ B₀ := fun n => by
    change (r n * t) ^ 2 + (r n * c) ^ 2 < 1
    change t ^ 2 + c ^ 2 ≤ 1 at hD0
    have hsq : r n ^ 2 < 1 := by nlinarith [hr_pos n, hr_lt n]
    nlinarith [sq_nonneg t, sq_nonneg c]
  have hmem_0 : ∀ n, (0, r n * c) ∈ D₀ := fun n => by
    have := hmem_B n; change (r n * t) ^ 2 + (r n * c) ^ 2 < 1 at this
    change (0 : ℝ) ^ 2 + (r n * c) ^ 2 ≤ 1; nlinarith
  have h0D : (0, c) ∈ D₀ := by
    change t ^ 2 + c ^ 2 ≤ 1 at hD0; change (0 : ℝ) ^ 2 + c ^ 2 ≤ 1; nlinarith
  have hlim_p : Tendsto (fun n => (r n * t, r n * c)) atTop (𝓝[D₀] (t, c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hr_lim.mul_const t).prodMk_nhds (hr_lim.mul_const c))
      (Eventually.of_forall fun n => B₀_subset_D₀ (hmem_B n))
  have hlim_0 : Tendsto (fun n => (0, r n * c)) atTop (𝓝[D₀] (0, c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds (hr_lim.mul_const c))
      (Eventually.of_forall hmem_0)
  have hlam_lim : Tendsto (fun n => lam * (r n * t)) atTop (𝓝 (lam * t)) := by
    simpa using (tendsto_const_nhds (x := lam)).mul (hr_lim.mul_const t)
  constructor
  · exact tendsto_nhds_unique ((hf_cont (t, c) hD0).tendsto.comp hlim_p)
      ((((hf_cont (0, c) h0D).tendsto.comp hlim_0).add hlam_lim).congr
        fun n => (h_on_B₀ _ (hmem_B n)).1.symm)
  · exact tendsto_nhds_unique ((hg_cont (t, c) hD0).tendsto.comp hlim_p)
      (((hg_cont (0, c) h0D).tendsto.comp hlim_0).congr
        fun n => (h_on_B₀ _ (hmem_B n)).2.symm)

/-- Vertical-slice monotonicity: if `g(t, c) = g(0, c)` on `D₀` and `∂₂g ≥ m > 0` a.e. on `B₀`,
then `c ↦ g(0, c)` is strictly increasing on `[-1, 1]`. -/
private lemma strictMono_gamma2_on_Icc
    {g : ℝ × ℝ → ℝ} {m : ℝ} {K : ℝ≥0} (hm_pos : 0 < m)
    (hg_cont : ContinuousOn g D₀)
    (hg_lip_vert : ∀ t a b, (∀ c ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun c => g (t, c)) (uIcc a b))
    (hg_horiz : ∀ p ∈ D₀, g p = g (0, p.2))
    (hGood_vert : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p ∈ B₀ →
      ∃ d, m ≤ d ∧ HasDerivAt (fun s => g (p.1, s)) d p.2) :
    StrictMonoOn (fun c => g (0, c)) (Icc (-1) 1) := by
  let γ₂ : ℝ → ℝ := fun c => g (0, c)
  have hγ₂_cont : ContinuousOn γ₂ (Icc (-1) 1) := by
    refine hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro c hc; change (0 : ℝ) ^ 2 + c ^ 2 ≤ 1; rw [mem_Icc] at hc; nlinarith
  have hGood_t : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ c ∂(volume : Measure ℝ), (t, c) ∈ B₀ →
      ∃ d, m ≤ d ∧ HasDerivAt (fun s => g (t, s)) d c :=
    Measure.ae_ae_of_ae_prod hGood_vert
  have hmono_open : ∀ c₁ c₂, -1 < c₁ → c₁ ≤ c₂ → c₂ < 1 →
      m * (c₂ - c₁) ≤ γ₂ c₂ - γ₂ c₁ := by
    intro c₁ c₂ hc₁ hle hc₂
    have hmax_lt : max (c₁ ^ 2) (c₂ ^ 2) < 1 := max_lt (by nlinarith) (by nlinarith)
    let δ : ℝ := Real.sqrt (1 - max (c₁ ^ 2) (c₂ ^ 2))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
    let GoodT : Set ℝ := {t : ℝ | ∀ᵐ c ∂(volume : Measure ℝ), (t, c) ∈ B₀ →
      ∃ d, m ≤ d ∧ HasDerivAt (fun s => g (t, s)) d c}
    have hpos_vol : 0 < volume (Ioo (-δ) δ) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnonempty : (Ioo (-δ) δ ∩ GoodT).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ioo (-δ) δ ⊆ GoodTᶜ := fun x hx hxG => by
        have : x ∈ (∅ : Set ℝ) := hemp ▸ ⟨hx, hxG⟩; exact this
      exact hpos_vol.ne' (measure_mono_null hsub (ae_iff.mp hGood_t))
    obtain ⟨t₀, ht₀I, ht₀G⟩ := hnonempty
    have ht₀_sq : t₀ ^ 2 < 1 - max (c₁ ^ 2) (c₂ ^ 2) := by
      have habs : |t₀| < δ := abs_lt.mpr ht₀I
      have h1 : t₀ ^ 2 < δ ^ 2 := by nlinarith [abs_nonneg t₀, sq_abs t₀]
      rwa [Real.sq_sqrt (by linarith)] at h1
    have hmem_B : ∀ c ∈ Icc c₁ c₂, (t₀, c) ∈ B₀ := by
      intro c hc
      change t₀ ^ 2 + c ^ 2 < 1
      have hc_sq : c ^ 2 ≤ max (c₁ ^ 2) (c₂ ^ 2) := by
        rcases le_or_gt c 0 with hcn | hcp
        · exact le_trans (by nlinarith [hc.1]) (le_max_left _ _)
        · exact le_trans (by nlinarith [hc.2]) (le_max_right _ _)
      linarith
    have hmem_D : ∀ c ∈ uIcc c₁ c₂, (t₀, c) ∈ D₀ := by
      rw [uIcc_of_le hle]; exact fun c hc => B₀_subset_D₀ (hmem_B c hc)
    have hgt₀_ac : AbsolutelyContinuousOnInterval (fun c => g (t₀, c)) c₁ c₂ :=
      (hg_lip_vert t₀ c₁ c₂ hmem_D).absolutelyContinuousOnInterval
    have hftc := hgt₀_ac.integral_deriv_eq_sub
    have hgt₀_eq : ∀ c ∈ Icc c₁ c₂, g (t₀, c) = γ₂ c :=
      fun c hc => hg_horiz (t₀, c) (B₀_subset_D₀ (hmem_B c hc))
    have hmono_int : (∫ _ in c₁..c₂, m) ≤ ∫ c in c₁..c₂, deriv (fun s => g (t₀, s)) c := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hgt₀_ac.intervalIntegrable_deriv.1) ?_
      change ∀ᵐ c ∂(volume.restrict (Ioc c₁ c₂)), m ≤ deriv (fun s => g (t₀, s)) c
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ht₀G] with c hc hcIoc
      obtain ⟨d, hmd, hdg⟩ := hc (hmem_B c (Ioc_subset_Icc_self hcIoc))
      rwa [hdg.deriv]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hftc,
      hgt₀_eq c₂ (right_mem_Icc.mpr hle), hgt₀_eq c₁ (left_mem_Icc.mpr hle)] at hmono_int
    exact hmono_int
  intro c₁ hc₁ c₂ hc₂ hlt
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_lim : Tendsto r atTop (𝓝 1) := tendsto_one_sub_inv_add_two
  have hr_pos : ∀ n, 0 < r n := fun n => by
    simp only [r]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hr_lt : ∀ n, r n < 1 := fun n => by
    simp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hstep : ∀ n, m * (r n * c₂ - r n * c₁) ≤ γ₂ (r n * c₂) - γ₂ (r n * c₁) := fun n =>
    hmono_open (r n * c₁) (r n * c₂)
      (by nlinarith [hc₁.1, hc₁.2, hr_pos n, hr_lt n])
      (by nlinarith [hlt, hr_pos n])
      (by nlinarith [hc₂.1, hc₂.2, hr_pos n, hr_lt n])
  have hlim_l : Tendsto (fun n => m * (r n * c₂ - r n * c₁)) atTop (𝓝 (m * (c₂ - c₁))) := by
    simpa using tendsto_const_nhds.mul ((hr_lim.mul_const c₂).sub (hr_lim.mul_const c₁))
  have hlim_r : Tendsto (fun n => γ₂ (r n * c₂) - γ₂ (r n * c₁)) atTop (𝓝 (γ₂ c₂ - γ₂ c₁)) := by
    have h1 : Tendsto (fun n => γ₂ (r n * c₂)) atTop (𝓝 (γ₂ c₂)) :=
      (hγ₂_cont c₂ hc₂).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hr_lim.mul_const c₂)
          (Eventually.of_forall fun n => ⟨by nlinarith [hc₂.1, hc₂.2, hr_pos n, hr_lt n],
            by nlinarith [hc₂.1, hc₂.2, hr_pos n, hr_lt n]⟩))
    have h2 : Tendsto (fun n => γ₂ (r n * c₁)) atTop (𝓝 (γ₂ c₁)) :=
      (hγ₂_cont c₁ hc₁).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hr_lim.mul_const c₁)
          (Eventually.of_forall fun n => ⟨by nlinarith [hc₁.1, hc₁.2, hr_pos n, hr_lt n],
            by nlinarith [hc₁.1, hc₁.2, hr_pos n, hr_lt n]⟩))
    exact h1.sub h2
  have hle_lim : m * (c₂ - c₁) ≤ γ₂ c₂ - γ₂ c₁ :=
    le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hstep)
  nlinarith

/-- Geometric rigidity on the unit disk `D₀`: if `U(t, c) = (γ₁(c) + lam * t, γ₂(c))` on `D₀`
with `lam > 0`, `γ₂` strictly increasing on `[-1, 1]`, and `U '' D₀ = D₀`, then `U = id` on `D₀`. -/
private lemma id_on_disk_of_horiz_strictMono
    {U : ℝ × ℝ → ℝ × ℝ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hU_surj : U '' D₀ = D₀)
    (hU_horiz : ∀ p ∈ D₀, (U p).1 = (U (0, p.2)).1 + lam * p.1 ∧ (U p).2 = (U (0, p.2)).2)
    (hγ₂_strictMono : StrictMonoOn (fun c => (U (0, c)).2) (Icc (-1) 1)) :
    ∀ p ∈ D₀, U p = p := by
  let γ₁ : ℝ → ℝ := fun c => (U (0, c)).1
  let γ₂ : ℝ → ℝ := fun c => (U (0, c)).2
  have hγ₂_range : γ₂ '' Icc (-1) 1 = Icc (-1) 1 := by
    ext y₂
    constructor
    · rintro ⟨c, hc, rfl⟩
      have h0c : (0, c) ∈ D₀ := by
        change (0 : ℝ) ^ 2 + c ^ 2 ≤ 1; nlinarith [hc.1, hc.2]
      have hU0c : U (0, c) ∈ D₀ := hU_surj ▸ mem_image_of_mem U h0c
      change (U (0, c)).1 ^ 2 + (U (0, c)).2 ^ 2 ≤ 1 at hU0c
      have hsq : γ₂ c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (U (0, c)).1]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy₂
      have h0y : (0, y₂) ∈ D₀ := by
        change (0 : ℝ) ^ 2 + y₂ ^ 2 ≤ 1; nlinarith [hy₂.1, hy₂.2]
      rw [← hU_surj] at h0y
      obtain ⟨⟨t, c⟩, htcD, hUtc⟩ := h0y
      have hcI : c ∈ Icc (-1 : ℝ) 1 := by
        change t ^ 2 + c ^ 2 ≤ 1 at htcD
        exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
      refine ⟨c, hcI, ?_⟩
      have h1 : (U (t, c)).2 = γ₂ c := (hU_horiz (t, c) htcD).2
      have h2 : (U (t, c)).2 = y₂ := congrArg Prod.snd hUtc
      linarith
  have hchord : ∀ c ∈ Icc (-1 : ℝ) 1,
      1 - γ₂ c ^ 2 = lam ^ 2 * (1 - c ^ 2) ∧ γ₁ c = 0 := by
    intro c hc
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hγ₂_mem : γ₂ c ∈ Icc (-1 : ℝ) 1 := hγ₂_range ▸ mem_image_of_mem γ₂ hc
    have hγ₂_sq : γ₂ c ^ 2 ≤ 1 := by nlinarith [hγ₂_mem.1, hγ₂_mem.2]
    let R : ℝ := Real.sqrt (1 - c ^ 2)
    let S : ℝ := Real.sqrt (1 - γ₂ c ^ 2)
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    have hS_sq : S ^ 2 = 1 - γ₂ c ^ 2 := Real.sq_sqrt (by linarith)
    have hpR : (R, c) ∈ D₀ := by change R ^ 2 + c ^ 2 ≤ 1; linarith
    have hmR : (-R, c) ∈ D₀ := by change (-R) ^ 2 + c ^ 2 ≤ 1; linarith
    have hUpR : U (R, c) ∈ D₀ := hU_surj ▸ mem_image_of_mem U hpR
    have hUmR : U (-R, c) ∈ D₀ := hU_surj ▸ mem_image_of_mem U hmR
    have hfpR : (U (R, c)).1 = γ₁ c + lam * R := (hU_horiz (R, c) hpR).1
    have hgpR : (U (R, c)).2 = γ₂ c := (hU_horiz (R, c) hpR).2
    have hfmR : (U (-R, c)).1 = γ₁ c - lam * R := by
      have := (hU_horiz (-R, c) hmR).1; linarith
    have hgmR : (U (-R, c)).2 = γ₂ c := (hU_horiz (-R, c) hmR).2
    have hsq_p : (γ₁ c + lam * R) ^ 2 ≤ S ^ 2 := by
      change (U (R, c)).1 ^ 2 + (U (R, c)).2 ^ 2 ≤ 1 at hUpR
      rw [hfpR, hgpR] at hUpR; linarith
    have hsq_m : (γ₁ c - lam * R) ^ 2 ≤ S ^ 2 := by
      change (U (-R, c)).1 ^ 2 + (U (-R, c)).2 ^ 2 ≤ 1 at hUmR
      rw [hfmR, hgmR] at hUmR; linarith
    have habs_p : γ₁ c + lam * R ≤ S ∧ -S ≤ γ₁ c + lam * R := ⟨by nlinarith, by nlinarith⟩
    have habs_m : γ₁ c - lam * R ≤ S ∧ -S ≤ γ₁ c - lam * R := ⟨by nlinarith, by nlinarith⟩
    have hle1 : lam * R ≤ S := by linarith [habs_p.1, habs_m.2]
    have hpS : (S, γ₂ c) ∈ D₀ := by change S ^ 2 + γ₂ c ^ 2 ≤ 1; linarith
    have hmS : (-S, γ₂ c) ∈ D₀ := by change (-S) ^ 2 + γ₂ c ^ 2 ≤ 1; linarith
    rw [← hU_surj] at hpS hmS
    obtain ⟨⟨tp, cp⟩, hDp, hUp⟩ := hpS
    obtain ⟨⟨tm, cm⟩, hDm, hUm⟩ := hmS
    have hcp_mem : cp ∈ Icc (-1 : ℝ) 1 := by
      change tp ^ 2 + cp ^ 2 ≤ 1 at hDp
      exact ⟨by nlinarith [sq_nonneg tp], by nlinarith [sq_nonneg tp]⟩
    have hcm_mem : cm ∈ Icc (-1 : ℝ) 1 := by
      change tm ^ 2 + cm ^ 2 ≤ 1 at hDm
      exact ⟨by nlinarith [sq_nonneg tm], by nlinarith [sq_nonneg tm]⟩
    have hγp : γ₂ cp = γ₂ c := by
      have h1 : (U (tp, cp)).2 = γ₂ cp := (hU_horiz (tp, cp) hDp).2
      have h2 : (U (tp, cp)).2 = γ₂ c := by rw [hUp]
      linarith
    have hγm : γ₂ cm = γ₂ c := by
      have h1 : (U (tm, cm)).2 = γ₂ cm := (hU_horiz (tm, cm) hDm).2
      have h2 : (U (tm, cm)).2 = γ₂ c := by rw [hUm]
      linarith
    have hcp_eq : cp = c := hγ₂_strictMono.injOn hcp_mem hc hγp
    have hcm_eq : cm = c := hγ₂_strictMono.injOn hcm_mem hc hγm
    rw [hcp_eq] at hDp hUp
    rw [hcm_eq] at hDm hUm
    have htp_le : tp ≤ R := by
      change tp ^ 2 + c ^ 2 ≤ 1 at hDp; nlinarith
    have htm_ge : -R ≤ tm := by
      change tm ^ 2 + c ^ 2 ≤ 1 at hDm; nlinarith
    have hfp : γ₁ c + lam * tp = S := by
      have h1 : (U (tp, c)).1 = γ₁ c + lam * tp := (hU_horiz (tp, c) hDp).1
      have h2 : (U (tp, c)).1 = S := congrArg Prod.fst hUp
      linarith
    have hfm : γ₁ c + lam * tm = -S := by
      have h1 : (U (tm, c)).1 = γ₁ c + lam * tm := (hU_horiz (tm, c) hDm).1
      have h2 : (U (tm, c)).1 = -S := congrArg Prod.fst hUm
      linarith
    have hle2 : S ≤ lam * R := by nlinarith
    have hSR : S = lam * R := le_antisymm hle2 hle1
    constructor
    · calc 1 - γ₂ c ^ 2 = S ^ 2 := hS_sq.symm
        _ = (lam * R) ^ 2 := by rw [hSR]
        _ = lam ^ 2 * R ^ 2 := by ring
        _ = lam ^ 2 * (1 - c ^ 2) := by rw [hR_sq]
    · linarith [habs_p.1, habs_m.2, hSR]
  have hlam_eq_one : lam = 1 := by
    have h0 := (hchord 0 (by constructor <;> norm_num)).1
    have hlam_le : lam ^ 2 ≤ 1 := by nlinarith [sq_nonneg (γ₂ 0)]
    have h0_in : (0 : ℝ) ∈ γ₂ '' Icc (-1) 1 := by
      rw [hγ₂_range]; constructor <;> norm_num
    obtain ⟨c₀, hc₀, hγ₂c₀⟩ := h0_in
    have hc₀_eq := (hchord c₀ hc₀).1
    rw [hγ₂c₀] at hc₀_eq
    have hlam_ge : 1 ≤ lam ^ 2 := by nlinarith [sq_nonneg c₀, sq_nonneg lam]
    have hsq1 : lam ^ 2 = 1 := le_antisymm hlam_le hlam_ge
    nlinarith
  have hγ₂_id : ∀ c ∈ Icc (-1 : ℝ) 1, γ₂ c = c := by
    intro c hc
    have h0_eq := (hchord 0 (by constructor <;> norm_num)).1
    rw [hlam_eq_one] at h0_eq
    have hγ₂0 : γ₂ 0 = 0 := by nlinarith
    have hc_eq := (hchord c hc).1
    rw [hlam_eq_one] at hc_eq
    have hsq : γ₂ c ^ 2 = c ^ 2 := by linarith
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · have hlt' : γ₂ c < 0 := hγ₂0 ▸ hγ₂_strictMono hc (by constructor <;> norm_num) hlt
      nlinarith
    · exact hγ₂0
    · have hgt' : 0 < γ₂ c := hγ₂0 ▸ hγ₂_strictMono (by constructor <;> norm_num) hc hgt
      nlinarith
  rintro ⟨t, c⟩ hpD
  have hc : c ∈ Icc (-1 : ℝ) 1 := by
    change t ^ 2 + c ^ 2 ≤ 1 at hpD
    exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  have hfg := hU_horiz (t, c) hpD
  have hγ1 := (hchord c hc).2
  have hγ2 := hγ₂_id c hc
  ext
  · rw [hfg.1]; change γ₁ c + lam * t = t; rw [hγ1, hlam_eq_one]; ring
  · rw [hfg.2]; exact hγ2

/-- Rigidity for `mo_372403`: any `OMA.S_mo_372403.IsValidDiskMap A B u` forces `A ∈ SO(2)` and `u = A` on `D`,
or `B ∈ SO(2)` and `u = B` on `D`. -/
lemma rigidity_of_isValidDiskMap
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A.det) (hB : 0 < B.det) (hrank : (A - B).rank = 1)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : OMA.S_mo_372403.IsValidDiskMap A B u) :
    (A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ∀ x ∈ Metric.closedBall 0 1, u x = A.toEuclideanLin x) ∨
    (B ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ∀ x ∈ Metric.closedBall 0 1, u x = B.toEuclideanLin x) := by
  rcases hu with ⟨⟨K, hLip⟩, hSurj, hGrad, _⟩
  -- Step 1: Choose unit vector v with A v = B v and rotation Q₁ ∈ SO(2) sending e₀ ↦ v.
  obtain ⟨v, hv_unit, hv_eq⟩ := exists_unit_ker_sub hrank
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, -v 1; v 1, v 0]
  have hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, rfl, by nlinarith⟩
  -- Step 2: Let w = A v = B v ≠ 0, lam = ‖w‖ > 0, and choose Q₂ ∈ SO(2) sending w ↦ (lam, 0).
  let w : Fin 2 → ℝ := A *ᵥ v
  have hw_sq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hle
    have hle' : w 0 ^ 2 + w 1 ^ 2 ≤ 0 := not_lt.mp hle
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw_zero : A *ᵥ v = 0 := by
      ext i; fin_cases i <;> assumption
    have hv_zero : v = 0 := by
      have hinv := congrArg (A⁻¹ *ᵥ ·) hw_zero
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.ne'),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    have : v 0 ^ 2 + v 1 ^ 2 = 0 := by simp [hv_zero]
    linarith
  let lam : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hw_sq_pos
  have hlam_sq : lam ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hw_sq_pos.le
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![w 0 / lam, w 1 / lam; -(w 1 / lam), w 0 / lam]
  have hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, by ring, ?_⟩
    have hne : lam ≠ 0 := hlam_pos.ne'
    field_simp [hne]
    linarith
  let A' : Matrix (Fin 2) (Fin 2) ℝ := Q₂ * A * Q₁
  let B' : Matrix (Fin 2) (Fin 2) ℝ := Q₂ * B * Q₁
  have hQ₁_e0 : Q₁ *ᵥ ![1, 0] = v := by
    ext i; fin_cases i <;> simp [Q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQ₂_w : Q₂ *ᵥ w = ![lam, 0] := by
    ext i
    fin_cases i
    · simp only [Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hne : lam ≠ 0 := hlam_pos.ne'
      field_simp [hne]
      linarith
    · simp only [Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  have hA'_col0 : A' *ᵥ ![1, 0] = ![lam, 0] := by
    change (Q₂ * A * Q₁) *ᵥ ![1, 0] = ![lam, 0]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ₁_e0]
    exact hQ₂_w
  have hB'_col0 : B' *ᵥ ![1, 0] = ![lam, 0] := by
    change (Q₂ * B * Q₁) *ᵥ ![1, 0] = ![lam, 0]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ₁_e0, ← hv_eq]
    exact hQ₂_w
  have hA'_00 : A' 0 0 = lam := by
    have := congrFun hA'_col0 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hA'_10 : A' 1 0 = 0 := by
    have := congrFun hA'_col0 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hB'_00 : B' 0 0 = lam := by
    have := congrFun hB'_col0 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hB'_10 : B' 1 0 = 0 := by
    have := congrFun hB'_col0 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hA'_det : A'.det = A.det := by
    simp [A', Matrix.det_mul, so2_det hQ₁, so2_det hQ₂]
  have hB'_det : B'.det = B.det := by
    simp [B', Matrix.det_mul, so2_det hQ₁, so2_det hQ₂]
  have hA'_11_pos : 0 < A' 1 1 := by
    have hdet2 : A'.det = A' 0 0 * A' 1 1 - A' 0 1 * A' 1 0 := Matrix.det_fin_two A'
    rw [hA'_det, hA'_00, hA'_10, mul_zero, sub_zero] at hdet2
    nlinarith
  have hB'_11_pos : 0 < B' 1 1 := by
    have hdet2 : B'.det = B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 := Matrix.det_fin_two B'
    rw [hB'_det, hB'_00, hB'_10, mul_zero, sub_zero] at hdet2
    nlinarith
  -- Step 3: Conjugate u to U : ℝ × ℝ → ℝ × ℝ via measure-preserving maps φ and ψ.
  let eQ₁ := so2LinearIsometryEquiv hQ₁
  let eQ₂ := so2LinearIsometryEquiv hQ₂
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => eQ₁ (WithLp.toLp 2 ![p.1, p.2])
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y => (eQ₂ y 0, eQ₂ y 1)
  let U : ℝ × ℝ → ℝ × ℝ := fun p => ψ (u (φ p))
  have hφ_norm_sq : ∀ p : ℝ × ℝ, ‖φ p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p => by
    change ‖eQ₁ (WithLp.toLp 2 ![p.1, p.2])‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2
    rw [eQ₁.norm_map, norm_sq_euclidean2]; simp
  have hφ_mem_D : ∀ p : ℝ × ℝ, φ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ p ∈ D₀ :=
    fun p => by rw [mem_closedBall_iff_sq, ← norm_sq_euclidean2, hφ_norm_sq]; rfl
  have hφ_mem_B : ∀ p : ℝ × ℝ, φ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ p ∈ B₀ :=
    fun p => by rw [mem_ball_iff_sq, ← norm_sq_euclidean2, hφ_norm_sq]; rfl
  have hψ_sq : ∀ y : EuclideanSpace ℝ (Fin 2), (ψ y).1 ^ 2 + (ψ y).2 ^ 2 = ‖y‖ ^ 2 := fun y => by
    change (eQ₂ y 0) ^ 2 + (eQ₂ y 1) ^ 2 = ‖y‖ ^ 2
    rw [← norm_sq_euclidean2, eQ₂.norm_map]
  have hψ_mem_D : ∀ y : EuclideanSpace ℝ (Fin 2),
      ψ y ∈ D₀ ↔ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun y => by
    rw [mem_closedBall_iff_sq, ← norm_sq_euclidean2]
    change (ψ y).1 ^ 2 + (ψ y).2 ^ 2 ≤ 1 ↔ ‖y‖ ^ 2 ≤ 1
    rw [hψ_sq]
  have hφ_surj_D : φ '' D₀ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hφ_mem_D p).mpr hp
    · intro hx
      let y := eQ₁.symm x
      refine ⟨(y 0, y 1), ?_, ?_⟩
      · have hy : ‖y‖ ^ 2 ≤ 1 := by
          rw [eQ₁.symm.norm_map, norm_sq_euclidean2]; exact (mem_closedBall_iff_sq x).mp hx
        simpa [D₀, norm_sq_euclidean2] using hy
      · have hy_eq : WithLp.toLp 2 ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
        simp [φ, hy_eq, y]
  have hψ_surj_D : ψ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = D₀ := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hψ_mem_D y).mpr hy
    · intro hq
      let y := eQ₂.symm (WithLp.toLp 2 ![q.1, q.2])
      refine ⟨y, ?_, ?_⟩
      · rw [mem_closedBall_iff_sq, ← norm_sq_euclidean2]
        change ‖eQ₂.symm (WithLp.toLp 2 ![q.1, q.2])‖ ^ 2 ≤ 1
        rw [eQ₂.symm.norm_map, norm_sq_euclidean2]; simpa [D₀] using hq
      · simp [ψ, y]
  have hU_surj : U '' D₀ = D₀ := by
    change (ψ ∘ u ∘ φ) '' D₀ = D₀
    rw [image_comp, image_comp, hφ_surj_D, hSurj, hψ_surj_D]
  have hφ_cont : Continuous φ := by
    have hpair : Continuous (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact eQ₁.continuous.comp hpair
  have hψ_cont : Continuous ψ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp eQ₂.continuous).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp eQ₂.continuous)
  have hU_cont : ContinuousOn U D₀ :=
    hψ_cont.comp_continuousOn (hLip.continuousOn.comp hφ_cont.continuousOn
      (fun p hp => (hφ_mem_D p).mpr hp))
  have hψ_dist1 : ∀ y₁ y₂, dist (ψ y₁).1 (ψ y₂).1 ≤ dist y₁ y₂ := fun y₁ y₂ => by
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : |(ψ y₁).1 - (ψ y₂).1| = |eQ₂ (y₁ - y₂) 0| := by simp [ψ, map_sub]
    rw [h1, ← Real.norm_eq_abs]
    calc ‖eQ₂ (y₁ - y₂) 0‖ ≤ ‖eQ₂ (y₁ - y₂)‖ := PiLp.norm_apply_le (eQ₂ (y₁ - y₂)) 0
      _ = ‖y₁ - y₂‖ := eQ₂.norm_map _
  have hψ_dist2 : ∀ y₁ y₂, dist (ψ y₁).2 (ψ y₂).2 ≤ dist y₁ y₂ := fun y₁ y₂ => by
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : |(ψ y₁).2 - (ψ y₂).2| = |eQ₂ (y₁ - y₂) 1| := by simp [ψ, map_sub]
    rw [h1, ← Real.norm_eq_abs]
    calc ‖eQ₂ (y₁ - y₂) 1‖ ≤ ‖eQ₂ (y₁ - y₂)‖ := PiLp.norm_apply_le (eQ₂ (y₁ - y₂)) 1
      _ = ‖y₁ - y₂‖ := eQ₂.norm_map _
  have hφ_dist_horiz : ∀ t₁ t₂ c, dist (φ (t₁, c)) (φ (t₂, c)) = dist t₁ t₂ := fun t₁ t₂ c => by
    rw [dist_eq_norm, Real.dist_eq]
    have hsub : φ (t₁, c) - φ (t₂, c) = eQ₁ (WithLp.toLp 2 ![t₁ - t₂, 0]) := by
      simp only [φ, ← map_sub]; congr 1; ext i; fin_cases i <;> simp
    rw [hsub, eQ₁.norm_map, norm_euclidean2]; simp [Real.sqrt_sq_eq_abs]
  have hφ_dist_vert : ∀ t c₁ c₂, dist (φ (t, c₁)) (φ (t, c₂)) = dist c₁ c₂ := fun t c₁ c₂ => by
    rw [dist_eq_norm, Real.dist_eq]
    have hsub : φ (t, c₁) - φ (t, c₂) = eQ₁ (WithLp.toLp 2 ![0, c₁ - c₂]) := by
      simp only [φ, ← map_sub]; congr 1; ext i; fin_cases i <;> simp
    rw [hsub, eQ₁.norm_map, norm_euclidean2]; simp [Real.sqrt_sq_eq_abs]
  have hf_lip_horiz : ∀ c a b, (∀ t ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun t => (U (t, c)).1) (uIcc a b) := fun c a b hmem t₁ ht₁ t₂ ht₂ => by
    rw [edist_dist, edist_dist]
    have h1 := hψ_dist1 (u (φ (t₁, c))) (u (φ (t₂, c)))
    have h2 := hLip.dist_le_mul (φ (t₁, c)) ((hφ_mem_D _).mpr (hmem t₁ ht₁))
      (φ (t₂, c)) ((hφ_mem_D _).mpr (hmem t₂ ht₂))
    rw [hφ_dist_horiz] at h2
    calc ENNReal.ofReal (dist (U (t₁, c)).1 (U (t₂, c)).1)
        ≤ ENNReal.ofReal (↑K * dist t₁ t₂) := ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ = ↑K * ENNReal.ofReal (dist t₁ t₂) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  have hg_lip_horiz : ∀ c a b, (∀ t ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun t => (U (t, c)).2) (uIcc a b) := fun c a b hmem t₁ ht₁ t₂ ht₂ => by
    rw [edist_dist, edist_dist]
    have h1 := hψ_dist2 (u (φ (t₁, c))) (u (φ (t₂, c)))
    have h2 := hLip.dist_le_mul (φ (t₁, c)) ((hφ_mem_D _).mpr (hmem t₁ ht₁))
      (φ (t₂, c)) ((hφ_mem_D _).mpr (hmem t₂ ht₂))
    rw [hφ_dist_horiz] at h2
    calc ENNReal.ofReal (dist (U (t₁, c)).2 (U (t₂, c)).2)
        ≤ ENNReal.ofReal (↑K * dist t₁ t₂) := ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ = ↑K * ENNReal.ofReal (dist t₁ t₂) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  have hg_lip_vert : ∀ t a b, (∀ c ∈ uIcc a b, (t, c) ∈ D₀) →
      LipschitzOnWith K (fun c => (U (t, c)).2) (uIcc a b) := fun t a b hmem c₁ hc₁ c₂ hc₂ => by
    rw [edist_dist, edist_dist]
    have h1 := hψ_dist2 (u (φ (t, c₁))) (u (φ (t, c₂)))
    have h2 := hLip.dist_le_mul (φ (t, c₁)) ((hφ_mem_D _).mpr (hmem c₁ hc₁))
      (φ (t, c₂)) ((hφ_mem_D _).mpr (hmem c₂ hc₂))
    rw [hφ_dist_vert] at h2
    calc ENNReal.ofReal (dist (U (t, c₁)).2 (U (t, c₂)).2)
        ≤ ENNReal.ofReal (↑K * dist c₁ c₂) := ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ = ↑K * ENNReal.ofReal (dist c₁ c₂) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  -- Step 4: Measure-preservation of φ and directional derivatives of U on B₀.
  have hφ_mp : MeasurePreserving φ volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
      (volume_preserving_finTwoArrow ℝ).symm
    have h2 : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h3 : MeasurePreserving eQ₁ volume volume := eQ₁.measurePreserving
    have hcomp := (h3.comp h2).comp h1
    have hfun : ((⇑eQ₁ ∘ WithLp.toLp (p := 2) (V := Fin 2 → ℝ)) ∘
        ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm) = φ := by
      funext p
      simp only [Function.comp_apply, φ]
      apply congrArg eQ₁
      apply congrArg (WithLp.toLp 2)
      ext j; fin_cases j <;> rfl
    rwa [hfun] at hcomp
  have hGrad_B₀ : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ B₀ →
      HasFDerivAt u A.toEuclideanLin.toContinuousLinearMap (φ p) ∨
      HasFDerivAt u B.toEuclideanLin.toContinuousLinearMap (φ p) := by
    have hGrad_all := (ae_restrict_iff' measurableSet_closedBall).mp hGrad
    filter_upwards [hφ_mp.quasiMeasurePreserving.ae hGrad_all] with p hp hpB₀
    have hpB : φ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := (hφ_mem_B p).mpr hpB₀
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 (φ p) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpB) Metric.ball_subset_closedBall
    rcases hp (Metric.ball_subset_closedBall hpB) with hda | hdb
    · exact Or.inl (hda.hasFDerivAt hnhds)
    · exact Or.inr (hdb.hasFDerivAt hnhds)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp eQ₂.toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp eQ₂.toContinuousLinearMap
  have hderiv_horiz : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (t c : ℝ),
      HasFDerivAt u M.toEuclideanLin.toContinuousLinearMap (φ (t, c)) →
      HasDerivAt (fun s => (U (s, c)).1) ((Q₂ * M * Q₁) 0 0) t ∧
      HasDerivAt (fun s => (U (s, c)).2) ((Q₂ * M * Q₁) 1 0) t := by
    intro M t c hdu
    have hpath : HasDerivAt (fun s => φ (s, c)) (eQ₁ (WithLp.toLp 2 ![1, 0])) t := by
      have hlin : (fun s => φ (s, c)) = fun s => s • eQ₁ (WithLp.toLp 2 ![1, 0]) +
          eQ₁ (WithLp.toLp 2 ![0, c]) := by
        funext s
        simp only [φ, ← map_smul, ← map_add]
        apply congrArg eQ₁
        ext j; fin_cases j <;> simp
      rw [hlin]
      simpa using ((hasDerivAt_id t).smul_const (eQ₁ (WithLp.toLp 2 ![1, 0]))).add_const
        (eQ₁ (WithLp.toLp 2 ![0, c]))
    have hcomp := hdu.comp_hasDerivAt t hpath
    have hL₁ := L₁.hasFDerivAt.comp_hasDerivAt t hcomp
    have hL₂ := L₂.hasFDerivAt.comp_hasDerivAt t hcomp
    have hval : ∀ j : Fin 2,
        eQ₂ (M.toEuclideanLin (eQ₁ (WithLp.toLp 2 ![1, 0]))) j = (Q₂ * M * Q₁) j 0 := fun j => by
      rw [so2LinearIsometryEquiv_apply, so2LinearIsometryEquiv_apply]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · rw [← hval 0]; exact hL₁
    · rw [← hval 1]; exact hL₂
  have hderiv_vert : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (t c : ℝ),
      HasFDerivAt u M.toEuclideanLin.toContinuousLinearMap (φ (t, c)) →
      HasDerivAt (fun s => (U (t, s)).2) ((Q₂ * M * Q₁) 1 1) c := by
    intro M t c hdu
    have hpath : HasDerivAt (fun s => φ (t, s)) (eQ₁ (WithLp.toLp 2 ![0, 1])) c := by
      have hlin : (fun s => φ (t, s)) = fun s => s • eQ₁ (WithLp.toLp 2 ![0, 1]) +
          eQ₁ (WithLp.toLp 2 ![t, 0]) := by
        funext s
        simp only [φ, ← map_smul, ← map_add]
        apply congrArg eQ₁
        ext j; fin_cases j <;> simp
      rw [hlin]
      simpa using ((hasDerivAt_id c).smul_const (eQ₁ (WithLp.toLp 2 ![0, 1]))).add_const
        (eQ₁ (WithLp.toLp 2 ![t, 0]))
    have hcomp := hdu.comp_hasDerivAt c hpath
    have hL₂ := L₂.hasFDerivAt.comp_hasDerivAt c hcomp
    have hval : eQ₂ (M.toEuclideanLin (eQ₁ (WithLp.toLp 2 ![0, 1]))) 1 = (Q₂ * M * Q₁) 1 1 := by
      rw [so2LinearIsometryEquiv_apply, so2LinearIsometryEquiv_apply]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hval]; exact hL₂
  -- Step 5–7: Invoke the three modular lemmas to deduce U = id on D₀.
  have hGood_horiz : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p ∈ B₀ →
      HasDerivAt (fun s => (U (s, p.2)).1) lam p.1 ∧
      HasDerivAt (fun s => (U (s, p.2)).2) 0 p.1 := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hGrad_B₀] with p hp hpB₀
    rcases hp hpB₀ with hda | hdb
    · obtain ⟨hf', hg'⟩ := hderiv_horiz A p.1 p.2 hda
      exact ⟨by simpa [A', hA'_00] using hf', by simpa [A', hA'_10] using hg'⟩
    · obtain ⟨hf', hg'⟩ := hderiv_horiz B p.1 p.2 hdb
      exact ⟨by simpa [B', hB'_00] using hf', by simpa [B', hB'_10] using hg'⟩
  have hU_horiz : ∀ p ∈ D₀, (U p).1 = (U (0, p.2)).1 + lam * p.1 ∧ (U p).2 = (U (0, p.2)).2 :=
    horiz_structure_on_disk
      (continuous_fst.comp_continuousOn hU_cont)
      (continuous_snd.comp_continuousOn hU_cont)
      hf_lip_horiz hg_lip_horiz hGood_horiz
  let m : ℝ := min (A' 1 1) (B' 1 1)
  have hm_pos : 0 < m := lt_min hA'_11_pos hB'_11_pos
  have hGood_vert : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p ∈ B₀ →
      ∃ d, m ≤ d ∧ HasDerivAt (fun s => (U (p.1, s)).2) d p.2 := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hGrad_B₀] with p hp hpB₀
    rcases hp hpB₀ with hda | hdb
    · exact ⟨A' 1 1, min_le_left _ _, hderiv_vert A p.1 p.2 hda⟩
    · exact ⟨B' 1 1, min_le_right _ _, hderiv_vert B p.1 p.2 hdb⟩
  have hγ₂_strictMono : StrictMonoOn (fun c => (U (0, c)).2) (Icc (-1) 1) :=
    strictMono_gamma2_on_Icc hm_pos (continuous_snd.comp_continuousOn hU_cont)
      hg_lip_vert (fun p hp => (hU_horiz p hp).2) hGood_vert
  have hU_id : ∀ p ∈ D₀, U p = p :=
    id_on_disk_of_horiz_strictMono hlam_pos hU_surj hU_horiz hγ₂_strictMono
  -- Step 8: Unwind U = id on D₀ to u(x) = R x on D with R = Q₂ᵀ * Q₁ᵀ ∈ SO(2).
  let R : Matrix (Fin 2) (Fin 2) ℝ := Q₂ᵀ * Q₁ᵀ
  have hR_SO2 : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Submonoid.mul_mem _ (so2_transpose_mem hQ₂) (so2_transpose_mem hQ₁)
  have hu_eq_R : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      u x = R.toEuclideanLin x := by
    intro x hx
    let y := eQ₁.symm x
    let p : ℝ × ℝ := (y 0, y 1)
    have hp_eq : WithLp.toLp 2 ![p.1, p.2] = y := by ext i; fin_cases i <;> rfl
    have hφp : φ p = x := by
      change eQ₁ (WithLp.toLp 2 ![p.1, p.2]) = x
      rw [hp_eq]
      exact eQ₁.apply_symm_apply x
    have hpD : p ∈ D₀ := (hφ_mem_D p).mp (hφp.symm ▸ hx)
    have hUp : U p = p := hU_id p hpD
    have heQ₂_u : eQ₂ (u x) = y := by
      ext i
      fin_cases i
      · have h1 := congrArg Prod.fst hUp; simpa [U, ψ, hφp, p] using h1
      · have h2 := congrArg Prod.snd hUp; simpa [U, ψ, hφp, p] using h2
    have hux : u x = eQ₂.symm (eQ₁.symm x) := by
      change u x = eQ₂.symm y
      rw [← heQ₂_u, eQ₂.symm_apply_apply]
    rw [hux, so2LinearIsometryEquiv_symm_apply, so2LinearIsometryEquiv_symm_apply]
    ext i
    simp [R, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hBall_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hGrad_ball : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      x ∈ Metric.ball 0 1 →
      HasFDerivAt u A.toEuclideanLin.toContinuousLinearMap x ∨
      HasFDerivAt u B.toEuclideanLin.toContinuousLinearMap x := by
    have hGrad_all := (ae_restrict_iff' measurableSet_closedBall).mp hGrad
    filter_upwards [hGrad_all] with x hx hxB
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxB) Metric.ball_subset_closedBall
    rcases hx (Metric.ball_subset_closedBall hxB) with hda | hdb
    · exact Or.inl (hda.hasFDerivAt hnhds)
    · exact Or.inr (hdb.hasFDerivAt hnhds)
  let GoodX : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | HasFDerivAt u A.toEuclideanLin.toContinuousLinearMap x ∨
         HasFDerivAt u B.toEuclideanLin.toContinuousLinearMap x}
  have hex_x₀ : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ GoodX).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        {x | ¬ (x ∈ Metric.ball 0 1 → x ∈ GoodX)} := fun x hx himp => by
      have : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hemp ▸ ⟨hx, himp hx⟩; exact this
    exact hBall_pos.ne' (measure_mono_null hsub (ae_iff.mp hGrad_ball))
  obtain ⟨x₀, hx₀B, hx₀G⟩ := hex_x₀
  have hdu_R : HasFDerivAt u R.toEuclideanLin.toContinuousLinearMap x₀ := by
    have hev : u =ᶠ[𝓝 x₀] R.toEuclideanLin :=
      Filter.mem_of_superset
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀B) Metric.ball_subset_closedBall)
        hu_eq_R
    exact R.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq hev
  rcases hx₀G with hda | hdb
  · have hclm := hda.unique hdu_R
    have hlin : A.toEuclideanLin = R.toEuclideanLin := by
      ext x i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L x) hclm)
    have hAR : A = R := Matrix.toEuclideanLin.injective hlin
    exact Or.inl ⟨hAR ▸ hR_SO2, fun x hx => hAR ▸ hu_eq_R x hx⟩
  · have hclm := hdb.unique hdu_R
    have hlin : B.toEuclideanLin = R.toEuclideanLin := by
      ext x i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L x) hclm)
    have hBR : B = R := Matrix.toEuclideanLin.injective hlin
    exact Or.inr ⟨hBR ▸ hR_SO2, fun x hx => hBR ▸ hu_eq_R x hx⟩

end OMA.P_mo_372403

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372403.main) := by
  rintro ⟨A, B, hA, hB, hrank, u, hu, hvolA, hvolB⟩
  have hAB : A ≠ B := by
    intro heq
    rw [heq, sub_self, Matrix.rank_zero] at hrank
    exact Nat.zero_ne_one hrank
  have hrig := OMA.P_mo_372403.rigidity_of_isValidDiskMap hA hB hrank hu
  have hsphere : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 :=
    Measure.addHaar_sphere volume 0 1
  rcases hrig with ⟨_, huA⟩ | ⟨_, huB⟩
  · apply hvolB
    refine measure_mono_null (t := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ?_ hsphere
    intro x ⟨hxD, hxB⟩
    by_contra hxns
    have hxball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall] at hxD
      rw [Metric.mem_sphere] at hxns
      rw [Metric.mem_ball]
      exact lt_of_le_of_ne hxD hxns
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) Metric.ball_subset_closedBall
    have hdB : HasFDerivAt u B.toEuclideanLin.toContinuousLinearMap x := hxB.hasFDerivAt hnhds
    have hdA : HasFDerivAt u A.toEuclideanLin.toContinuousLinearMap x :=
      A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds huA)
    have hclm := hdA.unique hdB
    have hlin : A.toEuclideanLin = B.toEuclideanLin := by
      ext z i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L z) hclm)
    exact hAB (Matrix.toEuclideanLin.injective hlin)
  · apply hvolA
    refine measure_mono_null (t := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ?_ hsphere
    intro x ⟨hxD, hxA⟩
    by_contra hxns
    have hxball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall] at hxD
      rw [Metric.mem_sphere] at hxns
      rw [Metric.mem_ball]
      exact lt_of_le_of_ne hxD hxns
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) Metric.ball_subset_closedBall
    have hdA : HasFDerivAt u A.toEuclideanLin.toContinuousLinearMap x := hxA.hasFDerivAt hnhds
    have hdB : HasFDerivAt u B.toEuclideanLin.toContinuousLinearMap x :=
      B.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds huB)
    have hclm := hdA.unique hdB
    have hlin : A.toEuclideanLin = B.toEuclideanLin := by
      ext z i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L z) hclm)
    exact hAB (Matrix.toEuclideanLin.injective hlin)
