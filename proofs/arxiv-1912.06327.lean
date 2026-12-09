import OMAStatements.S_arxiv_1912_06327

/-!
# Proof of Lemma 3.3 for C¹₊(ℝⁿ) (arXiv:1912.06327)

When `f x = 0`, any `F ∈ C1plus n` with `F x = 0` attains a global minimum at `x`,
so `fderiv ℝ F x = 0` and `jet1 F x = 0`. When `0 < f x`, for any affine `P ∈ H f x`
we multiply `P` by the `C¹` quadratic cutoff `y ↦ (max 0 (1 - ‖y - x‖² / r²))²`
supported on a closed ball around `x` where `P ≥ f x / 2 > 0`; compactness of the
closed ball bounds both `F` and `fderiv ℝ F`, while `x` minimizing `‖y - x‖²` forces
the cutoff derivative at `x` to vanish so `jet1 F x = P`.
-/

namespace OMA.P_arxiv_1912_06327

open OMA.S_arxiv_1912_06327

private noncomputable def quadCutoff (t : ℝ) : ℝ :=
  (max 0 (1 - t)) ^ 2

private lemma quadCutoff_nonneg (t : ℝ) : 0 ≤ quadCutoff t :=
  sq_nonneg _

private lemma quadCutoff_zero : quadCutoff 0 = 1 := by
  simp [quadCutoff]

private lemma quadCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    quadCutoff t = 0 := by
  have h : 1 - t ≤ 0 := by linarith
  simp [quadCutoff, max_eq_left h]

private lemma hasDerivAt_quadCutoff (t : ℝ) :
    HasDerivAt quadCutoff (-2 * max 0 (1 - t)) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : quadCutoff =ᶠ[nhds t] fun s : ℝ => (1 - s) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      have hs' : (0 : ℝ) ≤ 1 - s := by linarith [Set.mem_Iio.mp hs]
      simp [quadCutoff, max_eq_right hs']
    have hderiv : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (h1.pow 2).congr_deriv (by norm_num)
    have hmax : max 0 (1 - t) = 1 - t := max_eq_right (by linarith)
    rw [hmax]
    exact hderiv.congr_of_eventuallyEq hev
  · simp only [sub_self, max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have htend : Filter.Tendsto (fun s : ℝ => |s - 1|) (nhds 1) (nhds 0) := by
      simpa [Real.norm_eq_abs] using
        ((continuous_id : Continuous (fun s : ℝ => s)).sub
          (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))).norm.tendsto 1
    refine squeeze_zero_norm ?_ htend
    intro s
    have hquad : quadCutoff s = (max 0 (1 - s)) ^ 2 := rfl
    have hbd : max 0 (1 - s) ≤ |s - 1| := by
      rcases le_or_gt (1 - s) 0 with hle | hlt
      · rw [max_eq_left hle]
        exact abs_nonneg _
      · rw [max_eq_right hlt.le, abs_of_neg (by linarith : s - 1 < 0)]
        linarith
    have hsq : |quadCutoff s| ≤ |s - 1| ^ 2 := by
      rw [hquad, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_left _ _) hbd 2
    by_cases hs : s = 1
    · subst hs
      simp [quadCutoff]
    · calc
        ‖‖s - 1‖⁻¹ * ‖quadCutoff s - quadCutoff 1 - (s - 1) • 0‖‖
            = |s - 1|⁻¹ * |quadCutoff s| := by
                have hq1 : quadCutoff 1 = 0 := by simp [quadCutoff]
                rw [smul_zero, sub_zero, hq1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ |s - 1|⁻¹ * |s - 1| ^ 2 := by
                gcongr
        _ = |s - 1| := by
                have hne : |s - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs)
                field_simp [hne]
  · have hev : quadCutoff =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hs' : 1 - s ≤ 0 := by linarith [Set.mem_Ioi.mp hs]
      simp [quadCutoff, max_eq_left hs']
    have hmax : max 0 (1 - t) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_quadCutoff : ContDiff ℝ 1 quadCutoff := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t => (hasDerivAt_quadCutoff t).hasFDerivAt.differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ quadCutoff =
      fun t => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * max 0 (1 - t)) := by
    ext t
    rw [(hasDerivAt_quadCutoff t).hasFDerivAt.fderiv]
    rfl
  rw [hfderiv]
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ) 1).continuous.comp
    (continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id)))

end OMA.P_arxiv_1912_06327

open OMA.S_arxiv_1912_06327 OMA.P_arxiv_1912_06327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ hE_nonneg x hxE
  constructor
  · intro hfx_pos
    ext P
    constructor
    · rintro ⟨hPH, _⟩
      exact hPH
    · intro hPH
      refine ⟨hPH, ?_⟩
      rcases hPH with ⟨⟨a, L, hPL⟩, hPx⟩
      let r : ℝ := f x / (2 * (‖L‖ + 1))
      have hr_pos : 0 < r := by positivity
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖y - x‖ ^ 2 / r ^ 2
      have hg_c1 : ContDiff ℝ 1 g := by
        have hsq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ ^ 2) := by
          have heq : (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ ^ 2) =
              fun y => @inner ℝ _ _ (y - x) (y - x) := by
            ext y
            rw [real_inner_self_eq_norm_sq]
          rw [heq]
          exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
        exact hsq.div_const (r ^ 2)
      let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => quadCutoff (g y)
      have hχ_c1 : ContDiff ℝ 1 χ := contDiff_quadCutoff.comp hg_c1
      have hP_c1 : ContDiff ℝ 1 P := by
        have hP_eq : P = fun y => a + L y := funext hPL
        rw [hP_eq]
        exact contDiff_const.add L.contDiff
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => χ y * P y
      have hF_c1 : ContDiff ℝ 1 F := hχ_c1.mul hP_c1
      have hg_min : IsLocalMin g x := Filter.Eventually.of_forall fun y => by
        dsimp only [g]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div]
        positivity
      have hg_deriv : fderiv ℝ g x = 0 := hg_min.fderiv_eq_zero
      have hχ_deriv : fderiv ℝ χ x = 0 := by
        have hg_diff : DifferentiableAt ℝ g x := (hg_c1.differentiable (by norm_num)) x
        have hψ_diff : DifferentiableAt ℝ quadCutoff (g x) :=
          (contDiff_quadCutoff.differentiable (by norm_num)) (g x)
        rw [show χ = quadCutoff ∘ g from rfl, fderiv_comp x hψ_diff hg_diff, hg_deriv,
          ContinuousLinearMap.comp_zero]
      have hP_deriv : fderiv ℝ P x = L := by
        have hP_eq : P = fun y => a + L y := funext hPL
        rw [hP_eq]
        have hd : HasFDerivAt (fun y => a + L y) (0 + L) x :=
          (hasFDerivAt_const a x).add L.hasFDerivAt
        rw [zero_add] at hd
        exact hd.fderiv
      have hχ_zero : χ x = 1 := by
        dsimp only [χ, g]
        simp [quadCutoff_zero]
      have hF_x : F x = f x := by
        dsimp only [F]
        rw [hχ_zero, one_mul, hPx]
      have hF_deriv : fderiv ℝ F x = L := by
        have hχ_diff : DifferentiableAt ℝ χ x := (hχ_c1.differentiable (by norm_num)) x
        have hP_diff : DifferentiableAt ℝ P x := (hP_c1.differentiable (by norm_num)) x
        have hd := hχ_diff.hasFDerivAt.mul hP_diff.hasFDerivAt
        rw [show F = χ * P from rfl, hd.fderiv, hχ_zero, one_smul, hP_deriv, hχ_deriv, smul_zero, add_zero]
      have hjet : jet1 F x = P := by
        ext y
        dsimp only [jet1]
        rw [hF_x, hF_deriv, ← hPx, hPL y, hPL x]
        simp only [map_sub]
        ring
      have hF_out : ∀ y, r ≤ ‖y - x‖ → χ y = 0 := by
        intro y hy
        refine quadCutoff_eq_zero_of_one_le ?_
        dsimp only [g]
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hr_pos.le hy 2
      have hF_vanish : ∀ y, r < ‖y - x‖ → F y = 0 ∧ fderiv ℝ F y = 0 := by
        intro y hy
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | r < ‖z - x‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hev : F =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hy] with z hz
          dsimp only [F]
          rw [hF_out z hz.le, zero_mul]
        exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; exact fderiv_const_apply 0⟩
      have hF_nonneg : ∀ y, 0 ≤ F y := by
        intro y
        by_cases hy : ‖y - x‖ ≤ r
        · have hPy : 0 ≤ P y := by
            have hdiff : P y - P x = L (y - x) := by
              rw [hPL y, hPL x, map_sub]
              abel
            have hbound : |L (y - x)| ≤ f x / 2 := by
              calc
                |L (y - x)| = ‖L (y - x)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm _
                _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hy (norm_nonneg L)
                _ = (‖L‖ / (‖L‖ + 1)) * (f x / 2) := by
                    dsimp only [r]
                    field_simp
                _ ≤ 1 * (f x / 2) := by
                    have hdiv1 : ‖L‖ / (‖L‖ + 1) ≤ 1 := by
                      rw [div_le_one (by positivity)]
                      linarith [norm_nonneg L]
                    exact mul_le_mul_of_nonneg_right hdiv1 (by linarith)
                _ = f x / 2 := one_mul _
            linarith [(abs_le.mp hbound).1, hPx]
          exact mul_nonneg (quadCutoff_nonneg _) hPy
        · push Not at hy
          exact (hF_vanish y hy).1.ge
      have hF_cont : Continuous F := hF_c1.continuous
      have hFd_cont : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF_c1).2
      have hcomp : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
      obtain ⟨C1, hC1⟩ := hcomp.exists_bound_of_continuousOn hF_cont.continuousOn
      obtain ⟨C2, hC2⟩ := hcomp.exists_bound_of_continuousOn hFd_cont.continuousOn
      refine ⟨F, ⟨hF_c1, ⟨max C1 0, fun y => ?_⟩, ⟨max C2 0, fun y => ?_⟩, hF_nonneg⟩, hjet⟩
      · by_cases hy : y ∈ Metric.closedBall x r
        · have h := hC1 y hy
          rw [Real.norm_eq_abs] at h
          exact h.trans (le_max_left C1 0)
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          rw [(hF_vanish y hy).1, abs_zero]
          exact le_max_right C1 0
      · by_cases hy : y ∈ Metric.closedBall x r
        · exact (hC2 y hy).trans (le_max_left C2 0)
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          rw [(hF_vanish y hy).2, norm_zero]
          exact le_max_right C2 0
  · intro hfx0
    ext P
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨a, L, hPL⟩, hPx⟩, F, ⟨hF_c1, _, _, hF_nonneg⟩, hjet⟩
      have hFx0 : F x = 0 := by
        have hx := congrFun hjet x
        simpa [jet1, hPx, hfx0] using hx
      have hmin : IsLocalMin F x := Filter.Eventually.of_forall fun y => by
        rw [hFx0]
        exact hF_nonneg y
      have hderiv0 : fderiv ℝ F x = 0 := hmin.fderiv_eq_zero
      ext y
      rw [← hjet]
      simp [jet1, hFx0, hderiv0]
    · rintro rfl
      refine ⟨⟨⟨0, 0, fun _ => by simp⟩, by simp [hfx0]⟩, 0,
        ⟨contDiff_const, ⟨0, fun _ => by simp⟩, ⟨0, fun _ => by simp⟩, fun _ => le_rfl⟩, ?_⟩
      ext y
      simp [jet1]
