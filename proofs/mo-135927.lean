import OMAStatements.S_mo_135927
import Mathlib

open MeasureTheory
open scoped Topology ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro hmain
  let P : Set (OMA.S_mo_135927.Space 1) := Metric.closedBall 0 1
  have hcompact : IsCompact P := isCompact_closedBall 0 1
  have hconvex : Convex ℝ P := convex_closedBall 0 1
  have hinterior : (interior P).Nonempty :=
    ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
      (Metric.mem_ball_self zero_lt_one)⟩
  have hsymm : ∀ x, x ∈ P ↔ -x ∈ P := by
    intro x
    simp [P, Metric.mem_closedBall, dist_zero_right, norm_neg]
  let u : OMA.S_mo_135927.Space 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  let α : ℝ := Real.sqrt 2 / 2
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by
    have h1 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp [α]
    linarith [h1]
  have hα_irr : Irrational α := irrational_sqrt_two.div_natCast (by norm_num)
  let μ : Measure (OMA.S_mo_135927.Space 1) :=
    (4⁻¹ : ℝ≥0∞) • (Measure.dirac u + Measure.dirac (-u) +
      Measure.dirac (α • u) + Measure.dirac (-(α • u)))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hu_mem : u ∈ P := by simp [P, hu_norm]
  have hneg_u_mem : -u ∈ P := (hsymm u).mp hu_mem
  have hαu_mem : α • u ∈ P := by
    simp only [P, Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg hα_pos.le]
    exact hα_lt.le
  have hneg_αu_mem : -(α • u) ∈ P := (hsymm (α • u)).mp hαu_mem
  have hsupport : μ Pᶜ = 0 := by
    have hPc : MeasurableSet Pᶜ := Metric.isClosed_closedBall.measurableSet.compl
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hPc,
      Set.mem_compl_iff, not_true_eq_false, hu_mem, hneg_u_mem, hαu_mem, hneg_αu_mem,
      Set.indicator_of_notMem, not_false_eq_true, add_zero, smul_zero]
  have hreflect : Measure.map (fun x : OMA.S_mo_135927.Space 1 => -x) μ = μ := by
    have hm : Measurable (fun x : OMA.S_mo_135927.Space 1 => -x) := continuous_neg.measurable
    rw [Measure.map_smul, Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
      Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm,
      neg_neg, neg_neg]
    congr 1
    ac_rfl
  obtain ⟨ξ, hξ⟩ := hmain 1 P hcompact hconvex hinterior hsymm μ hsupport hreflect
  have htransform : ∀ η : OMA.S_mo_135927.Space 1,
      OMA.S_mo_135927.transform μ η =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * η 0) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (α * η 0)) := by
    intro η
    let f : OMA.S_mo_135927.Space 1 → ℝ := fun x => Real.cos (2 * Real.pi * inner ℝ η x)
    have hf_dirac : ∀ p, Integrable f (Measure.dirac p) := fun p => integrable_dirac enorm_lt_top
    have h12 : Integrable f (Measure.dirac u + Measure.dirac (-u)) :=
      (hf_dirac u).add_measure (hf_dirac (-u))
    have h34 : Integrable f (Measure.dirac (α • u) + Measure.dirac (-(α • u))) :=
      (hf_dirac (α • u)).add_measure (hf_dirac (-(α • u)))
    have h123 : Integrable f (Measure.dirac u + Measure.dirac (-u) + Measure.dirac (α • u)) :=
      h12.add_measure (hf_dirac (α • u))
    calc OMA.S_mo_135927.transform μ η
        = ∫ x, f x ∂μ := rfl
      _ = (4⁻¹ : ℝ≥0∞).toReal • ∫ x, f x ∂(Measure.dirac u + Measure.dirac (-u) +
            Measure.dirac (α • u) + Measure.dirac (-(α • u))) := by
          rw [integral_smul_measure]
      _ = (1 / 4 : ℝ) * (f u + f (-u) + f (α • u) + f (-(α • u))) := by
          rw [integral_add_measure h123 (hf_dirac (-(α • u))),
            integral_add_measure h12 (hf_dirac (α • u)),
            integral_add_measure (hf_dirac u) (hf_dirac (-u)),
            integral_dirac, integral_dirac, integral_dirac, integral_dirac]
          simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
          ring
      _ = (1 / 2 : ℝ) * Real.cos (2 * Real.pi * η 0) +
            (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (α * η 0)) := by
          have hin_u : inner ℝ η u = η 0 := by simp [u, PiLp.inner_apply]
          have hin_nu : inner ℝ η (-u) = -η 0 := by rw [inner_neg_right, hin_u]
          have hin_αu : inner ℝ η (α • u) = α * η 0 := by
            rw [inner_smul_right, hin_u]
          have hin_nαu : inner ℝ η (-(α • u)) = -(α * η 0) := by
            rw [inner_neg_right, hin_αu]
          simp only [f, hin_u, hin_nu, hin_αu, hin_nαu, mul_neg, Real.cos_neg]
          ring
  have hgt : -1 < OMA.S_mo_135927.transform μ ξ := by
    rw [htransform ξ]
    by_contra! hle
    have hc1 : -1 ≤ Real.cos (2 * Real.pi * ξ 0) := Real.neg_one_le_cos _
    have hc2 : -1 ≤ Real.cos (2 * Real.pi * (α * ξ 0)) := Real.neg_one_le_cos _
    have heq1 : Real.cos (2 * Real.pi * ξ 0) = -1 := by linarith
    have heq2 : Real.cos (2 * Real.pi * (α * ξ 0)) = -1 := by linarith
    have hcos_neg_one : ∀ θ : ℝ, Real.cos θ = -1 → ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi := by
      intro θ hθ
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hθ
      exact ⟨k, by linarith⟩
    obtain ⟨m, hm⟩ := hcos_neg_one _ heq1
    obtain ⟨n, hn⟩ := hcos_neg_one _ heq2
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hm' : ξ 0 = m + 1 / 2 := by
      have : 2 * ξ 0 = 2 * (m : ℝ) + 1 := mul_right_cancel₀ hpi.ne' (by linarith)
      linarith
    have hn' : α * ξ 0 = n + 1 / 2 := by
      have : 2 * (α * ξ 0) = 2 * (n : ℝ) + 1 := mul_right_cancel₀ hpi.ne' (by linarith)
      linarith
    have h2m : (2 * m + 1 : ℤ) ≠ 0 := by omega
    have hq : (((2 * n + 1 : ℤ) / (2 * m + 1 : ℤ) : ℚ) : ℝ) = α := by
      push_cast
      have hξ0 : (2 * (m : ℝ) + 1) ≠ 0 := by exact_mod_cast h2m
      field_simp [hξ0]
      rw [show 2 * (n : ℝ) + 1 = 2 * (α * ξ 0) by linarith,
        show 2 * (m : ℝ) + 1 = 2 * ξ 0 by linarith]
      ring
    exact hα_irr ⟨(2 * n + 1 : ℤ) / (2 * m + 1 : ℤ), hq⟩
  let g : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
  have hg_per : Function.Periodic g 1 := by
    intro x
    simp only [g, mul_add, mul_one, Real.cos_add_two_pi]
  let F : AddCircle (1 : ℝ) → ℝ := hg_per.lift
  have hF_cont : Continuous F := by
    rw [continuous_coinduced_dom]
    change Continuous g
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  let G : AddCircle (1 : ℝ) → ℝ := fun y => F (y + (QuotientAddGroup.mk (α / 2) : AddCircle (1 : ℝ)))
  have hG_cont : Continuous G := hF_cont.comp (continuous_id.add continuous_const)
  let b : ℝ := 2 * OMA.S_mo_135927.transform μ ξ + 1
  have hb : -1 < b := by dsimp [b]; linarith
  let U : Set (AddCircle (1 : ℝ)) := {y | G y < b}
  have hU_open : IsOpen U := isOpen_lt hG_cont continuous_const
  have hU_ne : U.Nonempty := by
    refine ⟨(QuotientAddGroup.mk (1 / 2 - α / 2) : AddCircle (1 : ℝ)), ?_⟩
    change hg_per.lift ((QuotientAddGroup.mk (1 / 2 - α / 2) : AddCircle (1 : ℝ)) +
      (QuotientAddGroup.mk (α / 2) : AddCircle (1 : ℝ))) < b
    rw [← QuotientAddGroup.mk_add]
    have hhalf : (1 / 2 - α / 2 + α / 2 : ℝ) = 1 / 2 := by ring
    rw [hhalf]
    change g (1 / 2) < b
    have hcos : g (1 / 2) = -1 := by
      simp only [g]
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    linarith [hcos, hb]
  have hdense : DenseRange (fun m : ℤ => m • (QuotientAddGroup.mk α : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa [div_one] using hα_irr
  obtain ⟨m, hm⟩ := hdense.exists_mem_open hU_open hU_ne
  let η : OMA.S_mo_135927.Space 1 := (((m : ℝ) + 1 / 2) • u)
  have hη_lt : OMA.S_mo_135927.transform μ η < OMA.S_mo_135927.transform μ ξ := by
    have hη0 : η 0 = (m : ℝ) + 1 / 2 := by simp [η, u]
    rw [htransform η, hη0]
    have hcos1 : Real.cos (2 * Real.pi * ((m : ℝ) + 1 / 2)) = -1 := by
      have : 2 * Real.pi * ((m : ℝ) + 1 / 2) = Real.pi + (m : ℤ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hcos2 : Real.cos (2 * Real.pi * (α * ((m : ℝ) + 1 / 2))) =
        G (m • (QuotientAddGroup.mk α : AddCircle (1 : ℝ))) := by
      change _ = hg_per.lift (m • (QuotientAddGroup.mk α : AddCircle (1 : ℝ)) +
        (QuotientAddGroup.mk (α / 2) : AddCircle (1 : ℝ)))
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      change _ = g (m • α + α / 2)
      simp only [g, zsmul_eq_mul]
      congr 1
      ring
    rw [hcos1, hcos2]
    have hm_lt : G (m • (QuotientAddGroup.mk α : AddCircle (1 : ℝ))) < b := hm
    dsimp [b] at hm_lt
    linarith
  exact (not_le_of_gt hη_lt) (hξ η)
