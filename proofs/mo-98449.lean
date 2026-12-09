import OMAStatements.S_mo_98449
import Mathlib

namespace OMA.Aux98449

open Filter Topology RCLike Function

theorem exists_rotate {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : ∃ w : 𝕜, ‖w‖ = 1 ∧ w * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hn : (‖z‖ : 𝕜) ≠ 0 := by simpa using hz
    refine ⟨(starRingEnd 𝕜 z) / (‖z‖ : 𝕜), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm, div_self (by simpa using hz)]
    · rw [div_mul_eq_mul_div, RCLike.conj_mul]
      field_simp

/-- Hahn-Banach step: if the adjoint is bounded below by `c`, the closure of the image of the
ball of radius `R` contains every vector of norm at most `c * R`. -/
theorem mem_closure_image {𝕜 : Type*} [RCLike 𝕜] {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : X →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hS : ∀ φ : StrongDual 𝕜 E, c * ‖φ‖ ≤ ‖φ.comp S‖) {R : ℝ} (hR : 0 ≤ R) (y : E)
    (hy : ‖y‖ ≤ c * R) :
    y ∈ closure (S '' Metric.closedBall 0 R) := by
  by_cases hy0 : y = 0
  · exact subset_closure ⟨0, by simp [hR], by simp [hy0]⟩
  have hRpos : 0 < R := by
    have : 0 < ‖y‖ := norm_pos_iff.2 hy0
    by_contra h
    push Not at h
    nlinarith
  have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := Real.isScalarTower
  have : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := Real.isScalarTower
  by_contra hyK
  have hconv : Convex ℝ (closure (S '' Metric.closedBall (0 : X) R)) := by
    apply Convex.closure
    exact (convex_closedBall (0 : X) R).linear_image ((S : X →L[𝕜] E).restrictScalars ℝ : X →ₗ[ℝ] E)
  obtain ⟨φ, u, hφ, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv
    isClosed_closure hyK
  have hball : ∀ x : X, ‖x‖ ≤ R → ‖φ (S x)‖ ≤ u := by
    intro x hx
    obtain ⟨w, hw, hwz⟩ := exists_rotate (φ (S x))
    have hmem : S (w • x) ∈ closure (S '' Metric.closedBall (0 : X) R) := by
      apply subset_closure
      refine ⟨w • x, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hw, one_mul]
      exact hx
    have h1 := hφ _ hmem
    rw [S.map_smul, φ.map_smul, smul_eq_mul, hwz, RCLike.ofReal_re] at h1
    exact h1.le
  have hop : ‖φ.comp S‖ ≤ u / R := by
    have hu0 : 0 ≤ u := le_trans (norm_nonneg _) (hball 0 (by simp [hR]))
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun x hx => ?_)
    have h2 := hball ((R : 𝕜) • x) (by rw [norm_smul, hx, mul_one, RCLike.norm_ofReal, abs_of_nonneg hR])
    rw [S.map_smul, φ.map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hR] at h2
    rw [le_div_iff₀ hRpos]
    simpa [mul_comm] using h2
  have h3 := hS φ
  have h4 : re (φ y) ≤ ‖φ‖ * ‖y‖ := le_trans (RCLike.re_le_norm _) (φ.le_opNorm y)
  have h5 : c * ‖φ‖ * R ≤ u := by
    have := mul_le_mul_of_nonneg_right (le_trans h3 hop) hR
    rwa [div_mul_cancel₀ _ hRpos.ne'] at this
  have h6 : ‖φ‖ * ‖y‖ ≤ ‖φ‖ * (c * R) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  nlinarith

theorem approx_preimage {𝕜 : Type*} [RCLike 𝕜] {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : X →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hS : ∀ φ : StrongDual 𝕜 E, c * ‖φ‖ ≤ ‖φ.comp S‖) (y : E) :
    ∃ x, dist (S x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ c⁻¹ * ‖y‖ := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0], by simp [hy0]⟩
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hmem := mem_closure_image S hc hS (R := c⁻¹ * ‖y‖) (by positivity) y
    (by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul])
  obtain ⟨b, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hmem (‖y‖ / 2) (by positivity)
  refine ⟨x, ?_, ?_⟩
  · rw [dist_comm]; linarith
  · simpa [Metric.mem_closedBall, dist_zero_right] using hx

/-- Closed range step: if the adjoint of `S` is bounded below, `S` is onto (for complete `X`). -/
theorem surjective_of_adjoint {𝕜 : Type*} [RCLike 𝕜] {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (S : X →L[𝕜] E) {c : ℝ} (hc : 0 < c) (hS : ∀ φ : StrongDual 𝕜 E, c * ‖φ‖ ≤ ‖φ.comp S‖) :
    Surjective S := by
  intro y
  choose g hg using approx_preimage S hc hS
  set C := c⁻¹ with hC
  have C0 : 0 ≤ C := by positivity
  let h y := y - S (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u n := g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  let x := tsum u
  have fsumeq : ∀ n : ℕ, S (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [S.map_zero]
    | succ n IH => rw [Finset.sum_range_succ, S.map_add, IH, iterate_succ_apply', sub_add]
  have : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) := su.hasSum.tendsto_sum_nat
  have L₁ : Tendsto (fun n => S (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (S x)) :=
    (S.continuous.tendsto _).comp this
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : S x = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨x, feq⟩

theorem exists_wstar_null_seq {𝕜 : Type*} [RCLike 𝕜] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [TopologicalSpace.SeparableSpace Y]
    (W : Submodule 𝕜 (StrongDual 𝕜 Y)) (hW : ¬ FiniteDimensional 𝕜 W) :
    ∃ (R : ℝ) (g : ℕ → StrongDual 𝕜 Y), (∀ n, g n ∈ W) ∧ (∀ n, 1 ≤ ‖g n‖) ∧
      (∀ n, ‖g n‖ ≤ R) ∧ ∀ y : Y, Tendsto (fun n => g n y) atTop (𝓝 0) := by
  obtain ⟨R, f, hR, hfR, hfsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := 𝕜) (E := W) (by exact hW)
  let F : ℕ → StrongDual 𝕜 Y := fun n => (f n : StrongDual 𝕜 Y)
  have hFR : ∀ n, ‖F n‖ ≤ R := fun n => by simpa [F] using hfR n
  have hcpt := WeakDual.isSeqCompact_closedBall (𝕜 := 𝕜) (E := Y) 0 R
  have hmem : ∀ n, StrongDual.toWeakDual (F n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 Y) R := by
    intro n
    simpa using hFR n
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt hmem
  have hpt : ∀ y : Y, Tendsto (fun n => F (φ n) y) atTop (𝓝 (a y)) := by
    intro y
    exact ((WeakDual.eval_continuous y).tendsto a).comp hlim
  refine ⟨2 * R, fun n => F (φ (2 * n + 1)) - F (φ (2 * n)), ?_, ?_, ?_, ?_⟩
  · intro n
    exact W.sub_mem (f (φ (2 * n + 1))).2 (f (φ (2 * n))).2
  · intro n
    have hne : φ (2 * n + 1) ≠ φ (2 * n) := (hφ (by omega : 2 * n < 2 * n + 1)).ne'
    have := hfsep hne
    simpa [F] using this
  · intro n
    calc ‖F (φ (2 * n + 1)) - F (φ (2 * n))‖ ≤ ‖F (φ (2 * n + 1))‖ + ‖F (φ (2 * n))‖ :=
          norm_sub_le _ _
      _ ≤ R + R := add_le_add (hFR _) (hFR _)
      _ = 2 * R := by ring
  · intro y
    have h1 : Tendsto (fun n => F (φ (2 * n + 1)) y) atTop (𝓝 (a y)) :=
      (hpt y).comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
    have h0 : Tendsto (fun n => F (φ (2 * n)) y) atTop (𝓝 (a y)) :=
      (hpt y).comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
    have := h1.sub h0
    simpa using this


theorem exists_norming {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {n : ℕ} (f : Fin n → StrongDual 𝕜 X) :
    ∃ F : Finset X, (∀ x ∈ F, ‖x‖ ≤ 1) ∧ ∀ a : Fin n → 𝕜, ∃ x ∈ F,
      ‖∑ l, a l • f l‖ ≤ 2 * ‖(∑ l, a l • f l) x‖ := by
  classical
  set V : Submodule 𝕜 (StrongDual 𝕜 X) := Submodule.span 𝕜 (Set.range f) with hV
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  let U : {x : X // ‖x‖ < 1} → Set V := fun x => {φ | 1 / 2 < ‖(φ : StrongDual 𝕜 X) x‖}
  have hU : ∀ x, IsOpen (U x) := by
    intro x
    exact isOpen_lt continuous_const
      (continuous_norm.comp ((ContinuousLinearMap.apply 𝕜 𝕜 (x : X)).continuous.comp
        continuous_subtype_val))
  have hcover : Metric.sphere (0 : V) 1 ⊆ ⋃ x, U x := by
    intro φ hφ
    have h1 : ‖(φ : StrongDual 𝕜 X)‖ = 1 := mem_sphere_zero_iff_norm.1 hφ
    obtain ⟨x, hx, hx'⟩ := (φ : StrongDual 𝕜 X).exists_lt_apply_of_lt_opNorm (r := 1 / 2)
      (by rw [h1]; norm_num)
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hx'⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨insert 0 (t.image Subtype.val), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
      exact x'.2.le
  · intro a
    set φ := ∑ l, a l • f l with hφ
    have hφV : φ ∈ V := Submodule.sum_mem _
      (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    by_cases h0 : φ = 0
    · exact ⟨0, Finset.mem_insert_self _ _, by simp [h0]⟩
    · have hn : 0 < ‖φ‖ := norm_pos_iff.2 h0
      let ψ : V := ((‖φ‖⁻¹ : ℝ) : 𝕜) • ⟨φ, hφV⟩
      have hψ : ψ ∈ Metric.sphere (0 : V) 1 := by
        have hnorm : ‖ψ‖ = 1 := by
          change ‖((‖φ‖⁻¹ : ℝ) : 𝕜) • φ‖ = 1
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn)]
          exact inv_mul_cancel₀ hn.ne'
        exact (mem_sphere_zero_iff_norm (a := ψ)).2 hnorm
      obtain ⟨i, hi, hiU⟩ := Set.mem_iUnion₂.1 (ht hψ)
      refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), ?_⟩
      have h1 : 1 / 2 < ‖(ψ : StrongDual 𝕜 X) i‖ := hiU
      have hψi : (ψ : StrongDual 𝕜 X) i = ((‖φ‖⁻¹ : ℝ) : 𝕜) * φ i := rfl
      rw [hψi, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn), inv_mul_eq_div,
        lt_div_iff₀ hn] at h1
      linarith

theorem exists_y {𝕜 : Type*} [RCLike 𝕜] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {n : ℕ} (gs : Fin n → StrongDual 𝕜 Y) (g : StrongDual 𝕜 Y) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ a : Fin n → 𝕜, δ ≤ ‖g - ∑ l, a l • gs l‖) :
    ∃ y : Y, (∀ l, gs l y = 0) ∧ g y = 1 ∧ ‖y‖ ≤ 2 / δ := by
  set K : Submodule 𝕜 Y := ⨅ l, LinearMap.ker ((gs l : Y →L[𝕜] 𝕜) : Y →ₗ[𝕜] 𝕜) with hK
  by_contra hno
  have hbound : ∀ y ∈ K, ‖g y‖ ≤ δ / 2 * ‖y‖ := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hgy : g y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      nlinarith [norm_nonneg y]
    apply hno
    refine ⟨(g y)⁻¹ • y, fun l => ?_, ?_, ?_⟩
    · have h := (Submodule.mem_iInf _).1 hy l
      rw [LinearMap.mem_ker] at h
      have h' : (gs l) y = 0 := h
      rw [map_smul, smul_eq_mul, h', mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgy]
    · have hpos : 0 < ‖g y‖ := norm_pos_iff.2 hgy
      rw [norm_smul, norm_inv, inv_mul_eq_div, div_le_div_iff₀ hpos hδ]
      linarith
  let gK : StrongDual 𝕜 K := g.comp K.subtypeL
  have hgK : ‖gK‖ ≤ δ / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => hbound y y.2)
  obtain ⟨h, hh, hhn⟩ := exists_extension_norm_eq K gK
  have hker : (⨅ l, LinearMap.ker ((gs l : Y →L[𝕜] 𝕜) : Y →ₗ[𝕜] 𝕜)) ≤
      LinearMap.ker (((g - h : StrongDual 𝕜 Y)) : Y →ₗ[𝕜] 𝕜) := by
    intro y hy
    rw [LinearMap.mem_ker]
    have h1 := hh ⟨y, hy⟩
    have h2 : gK ⟨y, hy⟩ = g y := rfl
    change g y - h y = 0
    rw [h1, h2, sub_self]
  have hmem := mem_span_of_iInf_ker_le_ker hker
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hmem
  have hsum : ∑ l, a l • gs l = g - h := by
    ext y
    have := congrArg (fun L : Y →ₗ[𝕜] 𝕜 => L y) ha
    simpa using this
  have h3 := hdist a
  rw [hsum, sub_sub_cancel, hhn] at h3
  linarith

theorem exists_g {𝕜 : Type*} [RCLike 𝕜] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [TopologicalSpace.SeparableSpace Y]
    (W : Submodule 𝕜 (StrongDual 𝕜 Y)) (hW : ¬ FiniteDimensional 𝕜 W) {n : ℕ} (ys : Fin n → Y)
    (P : Finset Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ g ∈ W, 1 ≤ ‖g‖ ∧ (∀ l, g (ys l) = 0) ∧ ∀ p ∈ P, ‖g p‖ ≤ θ := by
  let E : StrongDual 𝕜 Y →ₗ[𝕜] (Fin n → 𝕜) :=
    LinearMap.pi (fun l => ((ContinuousLinearMap.apply 𝕜 𝕜 (ys l)) : StrongDual 𝕜 Y →ₗ[𝕜] 𝕜))
  have hW' : ¬ FiniteDimensional 𝕜 (W ⊓ LinearMap.ker E : Submodule 𝕜 _) := by
    intro hfin
    apply hW
    have h1 : (W.map E).FG := IsNoetherian.noetherian _
    have h2 : (W ⊓ LinearMap.ker E).FG := (Submodule.fg_iff_finiteDimensional _).2 hfin
    exact (Submodule.fg_iff_finiteDimensional _).1 (Submodule.fg_of_fg_map_of_fg_inf_ker E h1 h2)
  obtain ⟨R, gs, hmem, hge, -, hlim⟩ := exists_wstar_null_seq _ hW'
  have hev : ∀ᶠ m in atTop, ∀ p ∈ P, ‖gs m p‖ ≤ θ := by
    rw [Filter.eventually_all_finset]
    intro p _
    have h := (hlim p).norm
    rw [norm_zero] at h
    exact h.eventually (ge_mem_nhds hθ)
  obtain ⟨m, hm⟩ := hev.exists
  have hm2 := Submodule.mem_inf.1 (hmem m)
  refine ⟨gs m, hm2.1, hge m, fun l => ?_, hm⟩
  have h2 := hm2.2
  rw [LinearMap.mem_ker] at h2
  have := congrFun h2 l
  simpa [E] using this

theorem expand {𝕜 : Type*} [RCLike 𝕜] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (g : ℕ → StrongDual 𝕜 Y) (y : ℕ → Y) {M : ℝ}
    (hbi : ∀ i l, g i (y l) = if i = l then 1 else 0) (hyM : ∀ i, ‖y i‖ ≤ M)
    (ψ : StrongDual 𝕜 Y) (hψ : ∀ z, (∀ i, g i z = 0) → ψ z = 0)
    (u : Y) (hu : Summable (fun j => ‖g j u‖)) :
    HasSum (fun j => g j u * ψ (y j)) (ψ u) := by
  classical
  have hs : Summable (fun j => g j u • y j) := by
    refine Summable.of_norm_bounded (g := fun j => ‖g j u‖ * M) (hu.mul_right M) (fun j => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hyM j) (norm_nonneg _)
  set v := ∑' j, g j u • y j with hv
  have hgi : ∀ i, g i v = g i u := by
    intro i
    have h1 : HasSum (fun j => g i (g j u • y j)) (g i v) := hs.hasSum.mapL (g i)
    have h2 : (fun j => g i (g j u • y j)) = fun j => if j = i then g i u else 0 := by
      funext j
      rw [map_smul, hbi, smul_eq_mul]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h2] at h1
    exact h1.unique (hasSum_ite_eq i (g i u))
  have hz : ψ (u - v) = 0 := hψ _ (fun i => by rw [map_sub, hgi, sub_self])
  have h3 : HasSum (fun j => ψ (g j u • y j)) (ψ v) := hs.hasSum.mapL ψ
  have h4 : ψ u = ψ v := by
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  rw [h4]
  convert h3 using 1
  funext j
  rw [map_smul, smul_eq_mul]

theorem finish {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (W : Submodule 𝕜 (StrongDual 𝕜 Y)) {c : ℝ} (hc : 0 < c)
    (hT : ∀ w ∈ W, c * ‖w‖ ≤ ‖w.comp T‖)
    (d : ℕ → Y) (hd : DenseRange d) (θ : ℕ → ℝ) (hθ0 : ∀ i, 0 ≤ θ i) (hθs : Summable θ)
    {M : ℝ} (hM : 0 ≤ M)
    (g : ℕ → StrongDual 𝕜 Y) (y : ℕ → Y) (F : ℕ → Finset X)
    (hgW : ∀ i, g i ∈ W) (hbi : ∀ i l, g i (y l) = if i = l then 1 else 0)
    (hyM : ∀ i, ‖y i‖ ≤ M) (hF1 : ∀ i, ∀ x ∈ F i, ‖x‖ ≤ 1)
    (hnorm : ∀ i (a : Fin (i+1) → 𝕜), ∃ x ∈ F i,
      ‖∑ l, a l • (g l).comp T‖ ≤ 2 * ‖(∑ l, a l • (g l).comp T) x‖)
    (hsd : ∀ i, ∀ m ≤ i, ‖g i (d m)‖ ≤ θ i)
    (hsT : ∀ i, ∀ l < i, ∀ x ∈ F l, ‖g i (T x)‖ ≤ θ i) :
    ∃ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) ∧ ¬ FiniteDimensional 𝕜 (Y ⧸ Z) ∧
      Function.Surjective (fun x : X => Z.mkQ (T x)) := by
  classical
  set Z : Submodule 𝕜 Y := ⨅ i, LinearMap.ker ((g i : Y →L[𝕜] 𝕜) : Y →ₗ[𝕜] 𝕜) with hZ
  have hZmem : ∀ z, z ∈ Z ↔ ∀ i, g i z = 0 := by
    intro z
    rw [hZ, Submodule.mem_iInf]
    simp [LinearMap.mem_ker]
  have hZc : IsClosed (Z : Set Y) := by
    have : (Z : Set Y) = ⋂ i, (g i) ⁻¹' {0} := by
      ext z
      simp only [SetLike.mem_coe, hZmem, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [this]
    exact isClosed_iInter (fun i => isClosed_singleton.preimage (g i).continuous)
  have hsum_of : ∀ u : Y, ∀ N : ℕ, (∀ j, N ≤ j → ‖g j u‖ ≤ θ j) →
      Summable (fun j => ‖g j u‖) := by
    intro u N h
    have h1 : Summable (fun j => ‖g (j + N) u‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => h (j + N) (by omega))
        ((summable_nat_add_iff N).2 hθs)
    exact (summable_nat_add_iff N).1 h1
  have key : ∀ ψ : StrongDual 𝕜 Y, (∀ z ∈ Z, ψ z = 0) → c / 2 * ‖ψ‖ ≤ ‖ψ.comp T‖ := by
    intro ψ hψ
    have hψ' : ∀ z, (∀ i, g i z = 0) → ψ z = 0 := fun z hz => hψ z ((hZmem z).2 hz)
    let P : ℕ → StrongDual 𝕜 Y := fun N => ∑ l : Fin (N+1), ψ (y l) • g l
    have hPW : ∀ N, P N ∈ W := fun N =>
      Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (hgW l))
    have hPT : ∀ N, (P N).comp T = ∑ l : Fin (N+1), ψ (y l) • (g l).comp T := by
      intro N
      ext x
      simp [P, sum_apply]
    have hPapply : ∀ N u, P N u = ∑ i ∈ Finset.range (N+1), g i u * ψ (y i) := by
      intro N u
      simp only [P, sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i => ψ (y i) * g i u) (N+1)]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    let τ : ℕ → ℝ := fun N => ∑' j, θ (j + (N+1))
    have hτ : Tendsto τ atTop (𝓝 0) :=
      (tendsto_sum_nat_add θ).comp (tendsto_add_atTop_nat 1)
    have hyψ : ∀ j, ‖ψ (y j)‖ ≤ ‖ψ‖ * M := fun j =>
      le_trans (ψ.le_opNorm _) (mul_le_mul_of_nonneg_left (hyM j) (norm_nonneg _))
    have hPbound : ∀ N, c * ‖P N‖ ≤ 2 * (‖ψ.comp T‖ + ‖ψ‖ * M * τ N) := by
      intro N
      obtain ⟨x, hxF, hx⟩ := hnorm N (fun l => ψ (y l))
      rw [← hPT N] at hx
      have h1 : c * ‖P N‖ ≤ ‖(P N).comp T‖ := hT _ (hPW N)
      have hsx : Summable (fun j => ‖g j (T x)‖) :=
        hsum_of (T x) (N+1) (fun j hj => hsT j N (by omega) x hxF)
      have hexp := expand g y hbi hyM ψ hψ' (T x) hsx
      have hsplit := hexp.summable.sum_add_tsum_nat_add (N+1)
      rw [hexp.tsum_eq] at hsplit
      have hval : ((P N).comp T) x = ∑ i ∈ Finset.range (N+1), g i (T x) * ψ (y i) :=
        hPapply N (T x)
      have htail : ‖∑' i, g (i + (N+1)) (T x) * ψ (y (i + (N+1)))‖ ≤ ‖ψ‖ * M * τ N := by
        have hb : ∀ i, ‖g (i + (N+1)) (T x) * ψ (y (i + (N+1)))‖ ≤
            θ (i + (N+1)) * (‖ψ‖ * M) := by
          intro i
          rw [norm_mul]
          exact mul_le_mul (hsT _ N (by omega) x hxF) (hyψ _) (norm_nonneg _) (hθ0 _)
        have hθs' : Summable (fun i => θ (i + (N+1))) := (summable_nat_add_iff (N+1)).2 hθs
        have hns : Summable (fun i => ‖g (i + (N+1)) (T x) * ψ (y (i + (N+1)))‖) :=
          Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb (hθs'.mul_right _)
        calc ‖∑' i, g (i + (N+1)) (T x) * ψ (y (i + (N+1)))‖
            ≤ ∑' i, ‖g (i + (N+1)) (T x) * ψ (y (i + (N+1)))‖ := norm_tsum_le_tsum_norm hns
          _ ≤ ∑' i, θ (i + (N+1)) * (‖ψ‖ * M) :=
              Summable.tsum_le_tsum hb hns (hθs'.mul_right _)
          _ = ‖ψ‖ * M * τ N := by rw [tsum_mul_right]; ring
      have hψx : ‖ψ (T x)‖ ≤ ‖ψ.comp T‖ := by
        have := (ψ.comp T).le_opNorm x
        have hx1 := hF1 N x hxF
        calc ‖ψ (T x)‖ = ‖(ψ.comp T) x‖ := rfl
          _ ≤ ‖ψ.comp T‖ * ‖x‖ := this
          _ ≤ ‖ψ.comp T‖ * 1 := by gcongr
          _ = ‖ψ.comp T‖ := mul_one _
      have h2 : ‖((P N).comp T) x‖ ≤ ‖ψ.comp T‖ + ‖ψ‖ * M * τ N := by
        rw [hval]
        have : ∑ i ∈ Finset.range (N+1), g i (T x) * ψ (y i) =
            ψ (T x) - ∑' i, g (i + (N+1)) (T x) * ψ (y (i + (N+1))) := by
          rw [← hsplit]; ring
        rw [this]
        exact le_trans (norm_sub_le _ _) (add_le_add hψx htail)
      linarith
    have hconv : ∀ m, Tendsto (fun N => P N (d m)) atTop (𝓝 (ψ (d m))) := by
      intro m
      have hsx : Summable (fun j => ‖g j (d m)‖) :=
        hsum_of (d m) m (fun j hj => hsd j m hj)
      have hexp := expand g y hbi hyM ψ hψ' (d m) hsx
      have := (hexp.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      refine this.congr (fun N => ?_)
      simp only [Function.comp_apply]
      rw [hPapply]
    have hdm : ∀ m, ‖ψ (d m)‖ ≤ 2 / c * ‖ψ.comp T‖ * ‖d m‖ := by
      intro m
      have hlim : Tendsto (fun N => 2 / c * (‖ψ.comp T‖ + ‖ψ‖ * M * τ N) * ‖d m‖) atTop
          (𝓝 (2 / c * (‖ψ.comp T‖ + ‖ψ‖ * M * 0) * ‖d m‖)) := by
        exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hτ)).const_mul _).mul_const _
      rw [mul_zero, add_zero] at hlim
      refine le_of_tendsto_of_tendsto' (hconv m).norm hlim (fun N => ?_)
      have h1 := (P N).le_opNorm (d m)
      have h2 := hPbound N
      have h3 : ‖P N‖ ≤ 2 / c * (‖ψ.comp T‖ + ‖ψ‖ * M * τ N) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      calc ‖P N (d m)‖ ≤ ‖P N‖ * ‖d m‖ := h1
        _ ≤ 2 / c * (‖ψ.comp T‖ + ‖ψ‖ * M * τ N) * ‖d m‖ := by gcongr
    have hall : ∀ u, ‖ψ u‖ ≤ 2 / c * ‖ψ.comp T‖ * ‖u‖ := by
      have hcl : IsClosed {u : Y | ‖ψ u‖ ≤ 2 / c * ‖ψ.comp T‖ * ‖u‖} :=
        isClosed_le (continuous_norm.comp ψ.continuous)
          (continuous_const.mul continuous_norm)
      have hsub : closure (Set.range d) ⊆ {u : Y | ‖ψ u‖ ≤ 2 / c * ‖ψ.comp T‖ * ‖u‖} :=
        hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hdm)
      rw [hd.closure_range] at hsub
      intro u
      exact hsub (Set.mem_univ u)
    have hle : ‖ψ‖ ≤ 2 / c * ‖ψ.comp T‖ := ψ.opNorm_le_bound (by positivity) hall
    rw [div_mul_eq_mul_div, le_div_iff₀ hc] at hle
    linarith
  -- the quotient is infinite-dimensional
  have hinf : ¬ FiniteDimensional 𝕜 (Y ⧸ Z) := by
    have hli : LinearIndependent 𝕜 (fun j => Z.mkQ (y j)) := by
      rw [linearIndependent_iff']
      intro s w hsum i hi
      have h1 : Z.mkQ (∑ j ∈ s, w j • y j) = 0 := by
        rw [map_sum]
        simpa using hsum
      have h2 : ∑ j ∈ s, w j • y j ∈ Z := (Submodule.Quotient.mk_eq_zero Z).1 h1
      have h3 := (hZmem _).1 h2 i
      rw [map_sum] at h3
      simp only [map_smul, smul_eq_mul, hbi, mul_ite, mul_one, mul_zero] at h3
      rw [Finset.sum_ite_eq] at h3
      simpa [hi] using h3
    intro hfin
    have := hli.finite_of_isNoetherian
    exact not_finite ℕ
  -- surjectivity
  haveI : IsClosed (Z : Set Y) := hZc
  let S : X →L[𝕜] Y ⧸ Z := Z.mkQL.comp T
  have hS : ∀ φ : StrongDual 𝕜 (Y ⧸ Z), c / 2 * ‖φ‖ ≤ ‖φ.comp S‖ := by
    intro φ
    set ψ : StrongDual 𝕜 Y := φ.comp Z.mkQL with hψdef
    have hψ : ∀ z ∈ Z, ψ z = 0 := by
      intro z hz
      have : Z.mkQL z = 0 := (Submodule.Quotient.mk_eq_zero Z).2 hz
      simp [ψ, this]
    have h1 := key ψ hψ
    have h2 : φ.comp S = ψ.comp T := rfl
    have h3 : ‖φ‖ ≤ ‖ψ‖ := by
      refine φ.opNorm_le_bound (norm_nonneg _) (fun u => ?_)
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ : 0 < ε / (‖ψ‖ + 1) := by positivity
      obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt u hδ
      have h4 : φ u = ψ m := by rw [← hm]; rfl
      have h5 : ‖ψ‖ * (ε / (‖ψ‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg ψ]
      calc ‖φ u‖ = ‖ψ m‖ := by rw [h4]
        _ ≤ ‖ψ‖ * ‖m‖ := ψ.le_opNorm m
        _ ≤ ‖ψ‖ * (‖u‖ + ε / (‖ψ‖ + 1)) := by gcongr
        _ ≤ ‖ψ‖ * ‖u‖ + ε := by rw [mul_add]; linarith
    rw [h2]
    calc c / 2 * ‖φ‖ ≤ c / 2 * ‖ψ‖ := by gcongr
      _ ≤ ‖ψ.comp T‖ := h1
  have hsurj := surjective_of_adjoint S (by positivity : 0 < c / 2) hS
  exact ⟨Z, hZc, hinf, fun z => hsurj z⟩

def Good {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (W : Submodule 𝕜 (StrongDual 𝕜 Y))
    (d : ℕ → Y) (θ : ℕ → ℝ) (M : ℝ) (j : ℕ)
    (s : (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X)) : Prop :=
  (∀ i < j, s.1 i ∈ W) ∧ (∀ i < j, 1 ≤ ‖s.1 i‖) ∧
  (∀ i < j, ∀ l < j, s.1 i (s.2.1 l) = if i = l then 1 else 0) ∧
  (∀ i < j, ‖s.2.1 i‖ ≤ M) ∧ (∀ i < j, ∀ x ∈ s.2.2 i, ‖x‖ ≤ 1) ∧
  (∀ i < j, ∀ a : Fin (i+1) → 𝕜, ∃ x ∈ s.2.2 i,
    ‖∑ l, a l • (s.1 l).comp T‖ ≤ 2 * ‖(∑ l, a l • (s.1 l).comp T) x‖) ∧
  (∀ i < j, ∀ m ≤ i, ‖s.1 i (d m)‖ ≤ θ i) ∧
  (∀ i < j, ∀ l < i, ∀ x ∈ s.2.2 l, ‖s.1 i (T x)‖ ≤ θ i)

theorem good_zero {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (W : Submodule 𝕜 (StrongDual 𝕜 Y))
    (d : ℕ → Y) (θ : ℕ → ℝ) (M : ℝ)
    (s : (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X)) : Good T W d θ M 0 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i hi <;> exact absurd hi (Nat.not_lt_zero i)

theorem good_update {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} {W : Submodule 𝕜 (StrongDual 𝕜 Y)}
    {d : ℕ → Y} {θ : ℕ → ℝ} {M : ℝ} {j : ℕ}
    {s : (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X)} (hs : Good T W d θ M j s)
    (g : StrongDual 𝕜 Y) (y : Y) (F : Finset X)
    (hgW : g ∈ W) (hg1 : 1 ≤ ‖g‖) (hgy : ∀ l < j, g (s.2.1 l) = 0) (hyg : ∀ l < j, s.1 l y = 0)
    (hgy1 : g y = 1) (hyM : ‖y‖ ≤ M) (hF1 : ∀ x ∈ F, ‖x‖ ≤ 1)
    (hFn : ∀ a : Fin (j+1) → 𝕜, ∃ x ∈ F,
      ‖∑ l, a l • (Function.update s.1 j g l).comp T‖ ≤
        2 * ‖(∑ l, a l • (Function.update s.1 j g l).comp T) x‖)
    (hgd : ∀ m ≤ j, ‖g (d m)‖ ≤ θ j) (hgT : ∀ l < j, ∀ x ∈ s.2.2 l, ‖g (T x)‖ ≤ θ j) :
    Good T W d θ M (j+1)
      (Function.update s.1 j g, Function.update s.2.1 j y, Function.update s.2.2 j F) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact h1 i hi
    · rw [Function.update_self]; exact hgW
  · intro i hi
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact h2 i hi
    · rw [Function.update_self]; exact hg1
  · intro i hi l hl
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [Function.update_of_ne hi.ne, Function.update_of_ne hl.ne]; exact h3 i hi l hl
    · rw [Function.update_of_ne hi.ne, Function.update_self, hyg i hi, if_neg hi.ne]
    · rw [Function.update_self, Function.update_of_ne hl.ne, hgy l hl, if_neg hl.ne']
    · rw [Function.update_self, Function.update_self, hgy1, if_pos rfl]
  · intro i hi
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact h4 i hi
    · rw [Function.update_self]; exact hyM
  · intro i hi
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact h5 i hi
    · rw [Function.update_self]; exact hF1
  · intro i hi a
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨x, hx, hxn⟩ := h6 i hi a
      have hsum : ∑ l : Fin (i+1), a l • (Function.update s.1 j g l).comp T =
          ∑ l : Fin (i+1), a l • (s.1 l).comp T := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hl := l.2
        rw [Function.update_of_ne (by omega : (l : ℕ) ≠ j)]
      refine ⟨x, ?_, ?_⟩
      · rw [Function.update_of_ne hi.ne]; exact hx
      · rw [hsum]; exact hxn
    · obtain ⟨x, hx, hxn⟩ := hFn a
      exact ⟨x, by rw [Function.update_self]; exact hx, hxn⟩
  · intro i hi m hm
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact h7 i hi m hm
    · rw [Function.update_self]; exact hgd m hm
  · intro i hi l hl x hx
    dsimp only at hx ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne (by omega : l ≠ j)] at hx
      rw [Function.update_of_ne hi.ne]; exact h8 i hi l hl x hx
    · rw [Function.update_of_ne (by omega : l ≠ i)] at hx
      rw [Function.update_self]; exact hgT l hl x hx

theorem step {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [TopologicalSpace.SeparableSpace Y]
    (T : X →L[𝕜] Y) (W : Submodule 𝕜 (StrongDual 𝕜 Y)) (hW : ¬ FiniteDimensional 𝕜 W)
    {c : ℝ} (hc : 0 < c) (hT : ∀ w ∈ W, c * ‖w‖ ≤ ‖w.comp T‖)
    (d : ℕ → Y) (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) (hθc : ∀ i, θ i ≤ c / 8)
    (j : ℕ) (s : (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X))
    (hs : Good T W d θ (2 / min (1/2) (c / (8 * (‖T‖ + 1)))) j s) :
    ∃ t : StrongDual 𝕜 Y × Y × Finset X,
      Good T W d θ (2 / min (1/2) (c / (8 * (‖T‖ + 1)))) (j+1)
        (Function.update s.1 j t.1, Function.update s.2.1 j t.2.1,
          Function.update s.2.2 j t.2.2) := by
  classical
  set δ := min (1/2 : ℝ) (c / (8 * (‖T‖ + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  let P : Finset Y := (Finset.range (j+1)).image d ∪ ((Finset.range j).biUnion s.2.2).image T
  obtain ⟨g, hgW, hg1, hgy, hgP⟩ := exists_g W hW (fun l : Fin j => s.2.1 l) P (hθ j)
  have hgd : ∀ m ≤ j, ‖g (d m)‖ ≤ θ j := fun m hm =>
    hgP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
  have hgT : ∀ l < j, ∀ x ∈ s.2.2 l, ‖g (T x)‖ ≤ θ j := fun l hl x hx =>
    hgP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl, hx⟩)))
  have hdist : ∀ a : Fin j → 𝕜, δ ≤ ‖g - ∑ l, a l • s.1 l‖ := by
    intro a
    by_cases hsmall : ‖∑ l, a l • s.1 l‖ ≤ 1/2
    · have : 1/2 ≤ ‖g - ∑ l, a l • s.1 l‖ := by
        have := norm_sub_norm_le g (∑ l, a l • s.1 l)
        linarith
      exact le_trans (min_le_left _ _) this
    · push Not at hsmall
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h; norm_num at hsmall
        · exact ⟨j - 1, by omega⟩
      obtain ⟨hW1, -, -, -, hF1, h6, -, -⟩ := hs
      obtain ⟨x, hx, hxn⟩ := h6 i (Nat.lt_succ_self i) a
      have hvW : ∑ l, a l • s.1 l ∈ W :=
        Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (hW1 l l.2))
      have hcomp : ∑ l, a l • (s.1 l).comp T = (∑ l, a l • s.1 l).comp T := by
        ext z
        simp [sum_apply]
      rw [hcomp] at hxn
      have h1 : c * ‖∑ l, a l • s.1 l‖ ≤ ‖(∑ l, a l • s.1 l).comp T‖ := hT _ hvW
      have h2 : c / 4 < ‖(∑ l, a l • s.1 l) (T x)‖ := by
        have h2' : ‖(∑ l, a l • s.1 l).comp T‖ ≤ 2 * ‖(∑ l, a l • s.1 l) (T x)‖ := hxn
        nlinarith
      have h3 : ‖g (T x)‖ ≤ c / 8 := le_trans (hgT i (Nat.lt_succ_self i) x hx) (hθc _)
      have h4 : c / 8 ≤ ‖(g - ∑ l, a l • s.1 l) (T x)‖ := by
        rw [ContinuousLinearMap.sub_apply]
        have := norm_sub_norm_le ((∑ l, a l • s.1 l) (T x)) (g (T x))
        rw [norm_sub_rev] at this
        linarith
      have hx1 := hF1 i (Nat.lt_succ_self i) x hx
      have h5 : ‖(g - ∑ l, a l • s.1 l) (T x)‖ ≤ ‖g - ∑ l, a l • s.1 l‖ * (‖T‖ + 1) := by
        calc ‖(g - ∑ l, a l • s.1 l) (T x)‖ ≤ ‖g - ∑ l, a l • s.1 l‖ * ‖T x‖ :=
              (g - ∑ l, a l • s.1 l).le_opNorm _
          _ ≤ ‖g - ∑ l, a l • s.1 l‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
          _ ≤ ‖g - ∑ l, a l • s.1 l‖ * (‖T‖ + 1) := by
              gcongr
              nlinarith [norm_nonneg T, norm_nonneg x]
      have h6' : c / (8 * (‖T‖ + 1)) ≤ ‖g - ∑ l, a l • s.1 l‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact le_trans (min_le_right _ _) h6'
  obtain ⟨y, hyg, hgy1, hyM⟩ := exists_y (fun l : Fin j => s.1 l) g hδpos hdist
  obtain ⟨F, hF1, hFn⟩ :=
    exists_norming (fun l : Fin (j+1) => (Function.update s.1 j g l).comp T)
  exact ⟨(g, y, F), good_update hs g y F hgW hg1 (fun l hl => hgy ⟨l, hl⟩)
    (fun l hl => hyg ⟨l, hl⟩) hgy1 hyM hF1 hFn hgd hgT⟩

end OMA.Aux98449

theorem OMA.solution : type_of% @OMA.S_mo_98449.main := by
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ hX hY T hT
  intro W _ hWinf hex
  obtain ⟨c, hc, hbound⟩ := hex
  have hTW : ∀ w ∈ W, c * ‖w‖ ≤ ‖w.comp T‖ := fun w hw => hbound ⟨w, hw⟩
  have : Nonempty Y := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  set θ : ℕ → ℝ := fun i => c / 8 * (1 / 2) ^ i with hθ
  have hθpos : ∀ i, 0 < θ i := fun i => by positivity
  have hθc : ∀ i, θ i ≤ c / 8 := fun i =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hθs : Summable θ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hδpos : 0 < min (1 / 2 : ℝ) (c / (8 * (‖T‖ + 1))) := lt_min (by norm_num) (by positivity)
  set M : ℝ := 2 / min (1 / 2 : ℝ) (c / (8 * (‖T‖ + 1))) with hM
  have hMpos : 0 ≤ M := by positivity
  have hstep : ∀ j (s : (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X)),
      OMA.Aux98449.Good T W d θ M j s →
      ∃ t : StrongDual 𝕜 Y × Y × Finset X, OMA.Aux98449.Good T W d θ M (j+1)
        (Function.update s.1 j t.1, Function.update s.2.1 j t.2.1,
          Function.update s.2.2 j t.2.2) :=
    fun j s hs => OMA.Aux98449.step T W hWinf hc hTW d θ hθpos hθc j s hs
  choose! nxt hnxt using hstep
  let upd : ℕ → (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X) →
      (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X) := fun j s =>
    (Function.update s.1 j (nxt j s).1, Function.update s.2.1 j (nxt j s).2.1,
      Function.update s.2.2 j (nxt j s).2.2)
  let sq : ℕ → (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X) := fun j =>
    Nat.rec (motive := fun _ => (ℕ → StrongDual 𝕜 Y) × (ℕ → Y) × (ℕ → Finset X))
      (fun _ => 0, fun _ => 0, fun _ => ∅) (fun j s => upd j s) j
  have hsq : ∀ j, sq (j+1) = upd j (sq j) := fun j => rfl
  have hgood : ∀ j, OMA.Aux98449.Good T W d θ M j (sq j) := by
    intro j
    induction j with
    | zero => exact OMA.Aux98449.good_zero T W d θ M _
    | succ j ih => rw [hsq]; exact hnxt j (sq j) ih
  have hstab : ∀ i j, i < j → (sq j).1 i = (sq (i+1)).1 i ∧
      (sq j).2.1 i = (sq (i+1)).2.1 i ∧ (sq j).2.2 i = (sq (i+1)).2.2 i := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · obtain ⟨e1, e2, e3⟩ := ih h
        rw [hsq]
        simp only [upd]
        rw [Function.update_of_ne h.ne, Function.update_of_ne h.ne, Function.update_of_ne h.ne]
        exact ⟨e1, e2, e3⟩
      · exact ⟨rfl, rfl, rfl⟩
  have h1 : ∀ i, (sq (i+1)).1 i ∈ W := fun i => (hgood (i+1)).1 i (Nat.lt_succ_self i)
  have h3 : ∀ i l, (sq (i+1)).1 i ((sq (l+1)).2.1 l) = if i = l then 1 else 0 := by
    intro i l
    have hJ := (hgood (max i l + 1)).2.2.1 i (by omega) l (by omega)
    rw [(hstab i (max i l + 1) (by omega)).1, (hstab l (max i l + 1) (by omega)).2.1] at hJ
    exact hJ
  have h4 : ∀ i, ‖(sq (i+1)).2.1 i‖ ≤ M := fun i =>
    (hgood (i+1)).2.2.2.1 i (Nat.lt_succ_self i)
  have h5 : ∀ i, ∀ x ∈ (sq (i+1)).2.2 i, ‖x‖ ≤ 1 := fun i =>
    (hgood (i+1)).2.2.2.2.1 i (Nat.lt_succ_self i)
  have h6 : ∀ i (a : Fin (i+1) → 𝕜), ∃ x ∈ (sq (i+1)).2.2 i,
      ‖∑ l, a l • ((sq ((l : ℕ)+1)).1 l).comp T‖ ≤
        2 * ‖(∑ l, a l • ((sq ((l : ℕ)+1)).1 l).comp T) x‖ := by
    intro i a
    obtain ⟨x, hx, hxn⟩ := (hgood (i+1)).2.2.2.2.2.1 i (Nat.lt_succ_self i) a
    have hsum : ∑ l : Fin (i+1), a l • ((sq (i+1)).1 l).comp T =
        ∑ l : Fin (i+1), a l • ((sq ((l : ℕ)+1)).1 l).comp T := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [(hstab l (i+1) l.2).1]
    rw [hsum] at hxn
    exact ⟨x, hx, hxn⟩
  have h7 : ∀ i, ∀ m ≤ i, ‖(sq (i+1)).1 i (d m)‖ ≤ θ i := fun i =>
    (hgood (i+1)).2.2.2.2.2.2.1 i (Nat.lt_succ_self i)
  have h8 : ∀ i, ∀ l < i, ∀ x ∈ (sq (l+1)).2.2 l, ‖(sq (i+1)).1 i (T x)‖ ≤ θ i := by
    intro i l hl x hx
    have h := (hgood (i+1)).2.2.2.2.2.2.2 i (Nat.lt_succ_self i) l hl x
    rw [(hstab l (i+1) (by omega)).2.2] at h
    exact h hx
  obtain ⟨Z, hZc, hZinf, hsurj⟩ := OMA.Aux98449.finish T W hc hTW d hd θ
    (fun i => (hθpos i).le) hθs hMpos (fun i => (sq (i+1)).1 i) (fun i => (sq (i+1)).2.1 i)
    (fun i => (sq (i+1)).2.2 i) h1 h3 h4 h5 h6 h7 h8
  exact hT Z hZc hZinf hsurj
