import OMAStatements.S_mo_203788

namespace OMA.BoundaryGradient
open Set Metric Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extremum of a twice continuously differentiable scalar function gives
a quadratic bound, uniformly for nearby extrema. -/
theorem near_maxima {F : E → ℝ} {U : Set E} (op : IsOpen U)
    (smooth : ContDiffOn ℝ 2 F U) {a : E} (ha : a ∈ U) :
    ∃ r > (0:ℝ), ∃ K > (0:ℝ), ∀ x ∈ ball a r, ∀ y ∈ ball a (2*r),
      IsLocalMax F y → |F x-F y| ≤ K * dist x y ^ 2 := by
  have h := (smooth.contDiffAt (op.mem_nhds ha)).fderiv_right (m:=1) (by norm_num)
  obtain ⟨L, t, ht, hl⟩ := h.exists_lipschitzOnWith
  obtain ⟨R,hR,hRt⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (op.mem_nhds ha))
  refine ⟨R/8, by positivity,(L:ℝ)+1, by positivity, ?_⟩
  intro x hx y hy m
  change dist x a < R/8 at hx
  change dist y a < 2*(R/8) at hy
  have dy : dist x y ≤ dist x a + dist y a := by simpa only [dist_comm a y] using dist_triangle x a y
  have sub : closedBall y (dist x y) ⊆ ball a R := by
    intro z hz
    change dist z y ≤ dist x y at hz
    change dist z a < R
    linarith [dist_triangle z y a]
  have ymem : y ∈ closedBall y (dist x y) := mem_closedBall_self dist_nonneg
  have estimate := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=F) (C:=(L:ℝ)*dist x y)
    (fun z hz => (smooth.contDiffAt (op.mem_nhds (hRt (sub hz)).2)).differentiableAt (by norm_num)) (fun z hz => by
      have e := hl.dist_le_mul z (hRt (sub hz)).1 y (hRt (sub ymem)).1
      rw [m.fderiv_eq_zero, dist_zero_right] at e
      exact e.trans (mul_le_mul_of_nonneg_left (show dist z y ≤ dist x y from hz) L.coe_nonneg))
    ymem (show x ∈ closedBall y (dist x y) from mem_closedBall.mpr le_rfl)
  rw [Real.norm_eq_abs, ← dist_eq_norm] at estimate
  nlinarith [sq_nonneg (dist x y)]


/-- Uniform quadratic decay at a compact set of local maxima with value zero. -/
theorem compact_zero_maxima {B U : Set E} {F : E → ℝ} (compact : IsCompact B)
    (ne : B.Nonempty) (op : IsOpen U) (incl : B ⊆ U) (smooth : ContDiffOn ℝ 2 F U)
    (maximal : ∀ y ∈ B, IsLocalMax F y ∧ F y = 0) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ x : E, infDist x B < r → |F x| ≤ C * infDist x B ^ 2 := by
  classical
  choose rad pos L lpos bound using fun a : B => near_maxima op smooth (incl a.property)
  let balls := fun a : B => ball (a:E) (rad a)
  have cover : B ⊆ ⋃ a : B, balls a := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (pos ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := compact.elim_finite_subcover balls (fun _ => isOpen_ball) cover
  obtain ⟨r,rpos,hr⟩ := compact.exists_thickening_subset_open
    (isOpen_biUnion (fun _ _ => isOpen_ball)) ht
  have nn (a : B) : 0 ≤ L a := (lpos a).le
  have hsum : 0 ≤ ∑ a ∈ t, L a := Finset.sum_nonneg (fun a _ => nn a)
  refine ⟨(∑ a ∈ t, L a) + 1, by linarith, r, rpos, ?_⟩
  intro x hx
  obtain ⟨a,ha,inside⟩ := mem_iUnion₂.mp (hr ((mem_thickening_iff_infDist_lt ne).mpr hx))
  obtain ⟨y,hy,hd⟩ := compact.exists_infDist_eq_dist ne x
  have hxa : dist x (a:E) < rad a := inside
  have hya : y ∈ ball (a:E) (2*rad a) := by
    change dist y (a:E) < 2*rad a
    have e := infDist_le_dist_of_mem (x:=x) a.property
    linarith [dist_triangle_left y (a:E) x, dist_comm y x]
  have step := bound a x inside y hya (maximal y hy).1
  rw [(maximal y hy).2,sub_zero,← hd] at step
  refine step.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h := Finset.single_le_sum (f:=L) (fun i _ => nn i) ha
  linarith

open scoped Topology RealInnerProductSpace in
/-- Along a differentiable approach, the actual quadratic coefficient is
determined by the derivative of the residual and the boundary gradient. -/
theorem normal_coefficient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g ν b : ℝ → H} {w : H} (gcont : ContinuousAt g 0) (nonzero : g 0 ≠ 0)
    (direction : ∀ᶠ t in 𝓝 0, ‖ν t‖ = 1)
    (defb : ∀ᶠ t in 𝓝 0, b t = g t - ‖g t‖ • ν t)
    (bzero : b 0 = 0) (db : HasDerivAt b w 0) :
    Tendsto (fun t => inner ℝ (b t) (ν t) / t^2) (𝓝[≠] 0)
      (𝓝 (-‖w‖^2 / (2*‖g 0‖))) := by
  have slope : Tendsto (fun t : ℝ => t⁻¹ • b t) (𝓝[≠] 0) (𝓝 w) := by
    have original := hasDerivAt_iff_tendsto_slope.mp db
    convert original using 1
    funext t
    simp [slope_def_module,bzero]
  have denom : Tendsto (fun t : ℝ => 2*‖g t‖) (𝓝[≠] 0) (𝓝 (2*‖g 0‖)) := tendsto_const_nhds.mul (gcont.norm.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))
  have limit := (slope.norm.pow 2).neg.div
    (show Tendsto (fun t : ℝ => 2*‖g t‖) (𝓝[≠] 0) (𝓝 (2*‖g 0‖)) from denom)
    (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr nonzero))
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin, direction.filter_mono nhdsWithin_le_nhds,
    defb.filter_mono nhdsWithin_le_nhds,
    (gcont.eventually_ne nonzero).filter_mono nhdsWithin_le_nhds] with t ht nunit hb hg
  have tn : t ≠ 0 := ht
  have gn : ‖g t‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have ident : ‖b t‖^2 = -2*‖g t‖*inner ℝ (b t) (ν t) := by
    rw [hb,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,norm_smul,nunit,Real.norm_of_nonneg (norm_nonneg _)]
    ring
  change -(‖t⁻¹ • b t‖^2) / (2*‖g t‖) = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [tn,gn]
  nlinarith [ident]

end OMA.BoundaryGradient

open OMA.S_mo_203788 OMA.BoundaryGradient Set Metric Filter InnerProductSpace in
open scoped Topology ContDiff RealInnerProductSpace in
theorem OMA.BoundaryGradient.quadratic_decay {n : ℕ} (hn : 0 < n)
    {Ω U : Set (Space n)} {φ d : Space n → ℝ} (data : BoundaryData Ω U φ d) :
    DecaysAtOrder Ω φ d 2 := by
  obtain ⟨_openΩ,bounded,op,inc,_smoothφ,sd,_eigen,bd,_distance,unit,smooth⟩ := data
  classical
  by_cases ne : Ω.Nonempty
  · let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have notAll : Ω ≠ univ := by
      intro eq
      rw [eq] at bounded
      exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (Space n))) (Metric.compactSpace_iff_isBounded_univ.mpr bounded)
    have Bne := nonempty_frontier_iff.mpr ⟨ne,notAll⟩
    have comp : IsCompact (frontier Ω) :=
      (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,bounded.closure.subset frontier_subset_closure⟩)
    let F := fun x => ⟪residual φ d x, gradient d x⟫_ℝ
    have gs : ContDiffOn ℝ 2 (gradient d) U := by
      intro x hx
      apply ContDiffAt.contDiffWithinAt
      have v := (sd.contDiffAt (op.mem_nhds hx)).fderiv_right (m:=2) (by norm_cast)
      exact (toDual ℝ (Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x v
    have Fs : ContDiffOn ℝ 2 F U := smooth.inner ℝ gs
    have top (z : Space n) (hz : z ∈ U) : F z ≤ 0 := by
      have h := real_inner_le_norm (gradient φ z) (gradient d z)
      simpa only [F,OMA.S_mo_203788.residual,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit z hz, one_pow, mul_one] using
        (sub_nonpos.mpr h)
    have maximal (y : Space n) (hy : y ∈ frontier Ω) : IsLocalMax F y ∧ F y = 0 := by
      have zero : F y = 0 := by simp [F,(bd y hy).2]
      refine ⟨?_,zero⟩
      filter_upwards [op.mem_nhds (inc hy)] with z hz
      simpa [zero] using top z hz
    obtain ⟨C,hC,r,hr,bound⟩ := compact_zero_maxima comp Bne op inc Fs maximal
    exact ⟨C,hC,r,hr,fun x _ => bound x⟩
  · exact ⟨1,by norm_num,1,by norm_num,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d data
  exact ⟨2,by decide,OMA.BoundaryGradient.quadratic_decay hn data⟩
