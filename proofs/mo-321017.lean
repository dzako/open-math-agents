import OMAStatements.S_mo_321017

/-!
# Genuine 3D Bounded Unit-Ball Counterexample to `mo-321017` (`d = 3 ≥ 2`, `Bornology.IsBounded D`)

On the smooth bounded convex unit ball `D = B(0, 1) ⊂ ℝ³` (`d = 3 ≥ 2`, `Bornology.IsBounded D`)
with outward unit normal `ν(x) = x` on `∂D = S²`, consider the smooth tangential load
`V(x) = (x₀ x₁², -x₀² x₁, 0)`.

1. By odd coordinate-reflection symmetry (`flip`) of `2`-dimensional Euclidean Hausdorff measure on `S²`,
   every component `V_i` and every angular-momentum density `V_i x_j - V_j x_i` integrates to `0`.
2. Since `⟪V(x), x⟫ = x₀² x₁² - x₀² x₁² = 0` everywhere on `S²`, the sign condition `0 ≤ ⟪V(x), ν(x)⟫` holds.
3. However, for any positive semidefinite matrix `A = D²φ(p) ⪰ 0`, its cofactor matrix `M = A.adjugateᵀ`
   is also positive semidefinite (`cofactor_positive`), so `p ⬝ᵥ (M *ᵥ p) = 0` forces `M *ᵥ p = 0`
   (`tangent_obstruction`). At `p = (3/5, 4/5, 0) ∈ S²`, this forces `V(p) = 0`, contradicting
   `V₀(p) = 48 / 125 ≠ 0`.
-/

namespace CofactorLoad

open OMA.S_mo_321017 Set MeasureTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

private lemma cofactor_positive {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : A.adjugate.transpose.PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.adjugate_mul_distrib, Matrix.star_eq_conjTranspose]
  have hreal (M : Matrix (Fin d) (Fin d) ℝ) : Mᴴ = M.transpose := by
    ext i j
    simp
  rw [hreal, ← Matrix.adjugate_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← hreal]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma tangent_obstruction {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (w : Fin d → ℝ) (hw : w ⬝ᵥ (A.adjugate.transpose *ᵥ w) = 0) :
    A.adjugate.transpose *ᵥ w = 0 := by
  apply ((cofactor_positive hA).dotProduct_mulVec_zero_iff w).mp
  simpa only [star_trivial] using hw

private abbrev E := Space 3
private abbrev sphere := Metric.sphere (0 : E) 1
private noncomputable abbrev surface : Measure E := (Measure.euclideanHausdorffMeasure 2).restrict sphere

private noncomputable def polar (q : Fin 2 → ℝ) : E :=
  !₂[Real.sin (q 0) * Real.cos (q 1), Real.sin (q 0) * Real.sin (q 1), Real.cos (q 0)]

private lemma finite_surface : IsFiniteMeasure surface := by
  let K := Metric.closedBall (0 : Fin 2 → ℝ) Real.pi
  have hK : IsCompact K := isCompact_closedBall _ _
  have hp : ContDiff ℝ 1 polar := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [polar] <;> fun_prop
  obtain ⟨C, hC⟩ := hp.contDiffOn.exists_lipschitzOnWith (s := K) one_ne_zero
    (convex_closedBall _ _) hK
  have covers : sphere ⊆ polar '' K := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hs := EuclideanSpace.norm_sq_eq x
    rw [hn] at hs
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] at hs
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; ring
    have hcos := Real.cos_arccos (x := x 2) (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hsin : Real.sin (Real.arccos (x 2)) = ‖z‖ := by
      rw [Real.sin_arccos, show 1 - (x 2) ^ 2 = ‖z‖ ^ 2 by nlinarith, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨![Real.arccos (x 2), z.arg], ?_, ?_⟩
    · change dist _ 0 ≤ _
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg Real.pi_pos.le]
      intro i
      fin_cases i
      · simpa [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)] using Real.arccos_le_pi (x 2)
      · simpa [Real.norm_eq_abs] using Complex.abs_arg_le_pi z
    · ext i
      fin_cases i
      · simp [polar, hsin]; rfl
      · simp [polar, hsin]; rfl
      · simpa [polar] using hcos
  have harea : (μH[(2 : ℝ)] : Measure E) sphere < ⊤ := by
    have hs : (μH[(2 : ℝ)] : Measure (Fin 2 → ℝ)) = volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2))
    refine (measure_mono covers).trans_lt ((hC.hausdorffMeasure_image_le (d := 2) (by norm_num)).trans_lt ?_)
    rw [hs]
    exact ENNReal.mul_lt_top (by finiteness) hK.measure_lt_top
  constructor
  rw [Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  exact ENNReal.mul_lt_top (by finiteness) harea

private noncomputable def load (x : E) : E :=
  !₂[x 0 * (x 1) ^ 2, -(x 0) ^ 2 * x 1, 0]

private lemma smooth_load : ContDiff ℝ ⊤ load := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [load] <;> fun_prop

private noncomputable def flip (i : Fin 3) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private lemma flip_apply (i k : Fin 3) (x : E) :
    flip i x k = if k = i then -(x k) else x k := by
  by_cases h : k = i <;> simp [flip, LinearIsometryEquiv.piLpCongrRight_apply, h]

private lemma odd_integral (f : E → ℝ) (i : Fin 3) (hf : ∀ x, f (flip i x) = -f x) :
    ∫ x, f x ∂surface = 0 := by
  let e := flip i
  have he : MeasurePreserving e (μHE[2] : Measure E) μHE[2] :=
    e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
  have hme := e.toHomeomorph.measurableEmbedding
  have pre : e ⁻¹' sphere = sphere := by
    ext x
    simp [sphere]
  have hm : MeasurePreserving e surface surface := by
    simpa only [pre] using he.restrict_preimage_emb hme sphere
  have hint := hm.integral_comp hme f
  simp_rw [show ∀ x, f (e x) = -f x from hf, integral_neg] at hint
  linarith

private lemma integrate_cont {f : E → ℝ} (hf : Continuous f) : Integrable f surface := by
  let : IsFiniteMeasure surface := finite_surface
  have h := hf.continuousOn.integrableOn_compact (μ := surface) (isCompact_sphere (0 : E) 1)
  simpa [IntegrableOn, surface, Measure.restrict_restrict Metric.isClosed_sphere.measurableSet] using h

private lemma balanced (i : Fin 3) :
    Integrable (fun x => load x i) surface ∧ ∫ x, load x i ∂surface = 0 := by
  refine ⟨integrate_cont ((PiLp.continuous_apply 2 _ i).comp smooth_load.continuous), ?_⟩
  apply odd_integral _ (if i = 1 then 1 else 0)
  intro x
  fin_cases i <;> simp [load, flip_apply]

private lemma balanced_moment (i j : Fin 3) :
    let m := fun x : E => load x i * x j - load x j * x i
    Integrable m surface ∧ ∫ x, m x ∂surface = 0 := by
  dsimp only
  constructor
  · apply integrate_cont
    have h (k : Fin 3) : Continuous (fun x : E => x k) := PiLp.continuous_apply 2 _ k
    exact ((h i |>.comp smooth_load.continuous).mul (h j)).sub
      ((h j |>.comp smooth_load.continuous).mul (h i))
  · apply odd_integral _ (if i = 0 ∨ j = 0 then 0 else 1)
    intro x
    fin_cases i <;> fin_cases j <;> simp [load, flip_apply] <;> ring

private lemma tangent (x : E) : ⟪load x, x⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_succ, load]
  ring

private abbrev ball := Metric.ball (0 : E) 1

private lemma ball_normal : SmoothNormal ball id := by
  intro x hx
  have hx' : ‖x‖ = 1 := by simpa [ball, frontier_ball _ one_ne_zero] using hx
  refine ⟨hx', fun y => ‖y‖ ^ 2 - 1, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt,
    by simp [hx'], Filter.Eventually.of_forall ?_, 2, by norm_num, ?_⟩
  · intro y
    change dist y 0 < 1 ↔ ‖y‖ ^ 2 - 1 < 0
    rw [dist_zero_right]
    constructor
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖y‖ by positivity)]
    · intro h
      nlinarith [sq_nonneg (‖y‖ - 1)]
  · intro h
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv]
    simp [two_smul, two_mul]

end CofactorLoad

open CofactorLoad OMA.S_mo_321017 Set MeasureTheory Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321017.main) := by
  intro claim
  have hfr : frontier ball = sphere := frontier_ball _ one_ne_zero
  obtain ⟨φ, _, hpsd, hload⟩ := claim 3 (by decide) ball Metric.isOpen_ball Metric.isBounded_ball
    (Metric.nonempty_ball.mpr zero_lt_one) (convex_ball _ _) id ball_normal load
    smooth_load.contDiffOn (by simpa [hfr] using balanced) (by simpa [hfr] using balanced_moment)
    (fun x _ => le_of_eq (tangent x).symm)
  let p : E := !₂[3 / 5, 4 / 5, 0]
  have hp : p ∈ frontier ball := by
    rw [hfr]
    change dist p 0 = 1
    rw [dist_zero_right]
    have h := EuclideanSpace.norm_sq_eq p
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [h]
      norm_num [p, Fin.sum_univ_succ]
    nlinarith [norm_nonneg p]
  have eq := hload p hp
  change (hessian ball φ p).adjugate.transpose *ᵥ (p : Fin 3 → ℝ) = (load p : Fin 3 → ℝ) at eq
  have hz := tangent_obstruction (hpsd p (frontier_subset_closure hp)) (p : Fin 3 → ℝ) (by
    rw [eq]
    norm_num [dotProduct, Fin.sum_univ_succ, p, load])
  rw [eq] at hz
  have hv := congrFun hz 0
  norm_num [p, load] at hv
