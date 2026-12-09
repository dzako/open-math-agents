import OMAStatements.S_mo_424934
import Mathlib

open MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ_ae hJ_inj T hT hT_comp
  constructor
  · rintro ⟨C, hC0, hC⟩
    have hker_eval (x y : X) :
        RKHS.kernel H x y (1 : ℝ) = (RKHS.kerFun H x (1 : ℝ)) y := by
      calc
        RKHS.kernel H x y (1 : ℝ)
            = ⟪RKHS.kernel H x y (1 : ℝ), (1 : ℝ)⟫_ℝ := by simp
        _ = ⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H x (1 : ℝ)⟫_ℝ := by
              rw [← RKHS.kernel_inner]
        _ = ⟪RKHS.kerFun H x (1 : ℝ), RKHS.kerFun H y (1 : ℝ)⟫_ℝ := real_inner_comm _ _
        _ = (RKHS.kerFun H x (1 : ℝ)) y := by simp
    let S_sub : Submodule ℝ H :=
      { carrier := {h : H | ∀ f : Lp ℝ 2 P, ⟪T f, h⟫_ℝ = ⟪f, J h⟫_ℝ}
        zero_mem' := fun f => by simp
        add_mem' := fun {a b} ha hb f => by
          rw [inner_add_right, map_add, inner_add_right, ha f, hb f]
        smul_mem' := fun c {a} ha f => by
          rw [real_inner_smul_right, map_smul, real_inner_smul_right, ha f] }
    have hS_closed : IsClosed (S_sub : Set H) := by
      have heq : (S_sub : Set H) = ⋂ f : Lp ℝ 2 P, {h : H | ⟪T f, h⟫_ℝ = ⟪f, J h⟫_ℝ} := by
        ext h
        simp [S_sub]
      rw [heq]
      exact isClosed_iInter fun f =>
        isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner J.continuous)
    have hker1 (x : X) : RKHS.kerFun H x (1 : ℝ) ∈ S_sub := by
      intro f
      calc
        ⟪T f, RKHS.kerFun H x (1 : ℝ)⟫_ℝ = (T f) x := by simp
        _ = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P := hT f x
        _ = ∫ y, (RKHS.kerFun H x (1 : ℝ)) y * f y ∂P := by
              congr 1; ext y; rw [hker_eval x y]
        _ = ∫ y, (J (RKHS.kerFun H x (1 : ℝ))) y * f y ∂P := by
              apply integral_congr_ae
              filter_upwards [hJ_ae (RKHS.kerFun H x (1 : ℝ))] with y hy
              rw [hy]
        _ = ⟪f, J (RKHS.kerFun H x (1 : ℝ))⟫_ℝ := by
              rw [MeasureTheory.L2.inner_def]
              apply integral_congr_ae
              filter_upwards with y
              simp [RCLike.inner_apply, mul_comm]
    have hspan : Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} ≤ S_sub := by
      apply Submodule.span_le.mpr
      rintro h ⟨x, v, rfl⟩
      have hv : RKHS.kerFun H x v = v • RKHS.kerFun H x (1 : ℝ) := by
        rw [← (RKHS.kerFun H x).map_smul v 1, smul_eq_mul, mul_one]
      rw [hv]
      exact S_sub.smul_mem v (hker1 x)
    have htop : S_sub = ⊤ := by
      rw [← top_le_iff]
      have hcl := Submodule.topologicalClosure_minimal _ hspan hS_closed
      rwa [RKHS.kerFun_dense] at hcl
    have h_adj (f : Lp ℝ 2 P) (h : H) : ⟪T f, h⟫_ℝ = ⟪f, J h⟫_ℝ := by
      have hh : h ∈ S_sub := by rw [htop]; trivial
      exact hh f
    let S : H →L[ℝ] H := T.comp J
    have hS_comp : IsCompactOperator (S : H → H) := hT_comp.comp_clm J
    have hS_bound (h : H) : ‖h‖ ≤ C ^ 2 * ‖S h‖ := by
      by_cases hh : h = 0
      · simp [hh]
      · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
        have hinner : ‖J h‖ ^ 2 ≤ ‖S h‖ * ‖h‖ := by
          rw [← real_inner_self_eq_norm_sq, ← h_adj (J h) h]
          exact real_inner_le_norm (S h) h
        have hsq : ‖h‖ ^ 2 ≤ C ^ 2 * ‖J h‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg h) (hC h) 2
          rwa [mul_pow] at h1
        have hmul : ‖h‖ * ‖h‖ ≤ (C ^ 2 * ‖S h‖) * ‖h‖ := by
          calc
            ‖h‖ * ‖h‖ = ‖h‖ ^ 2 := (sq _).symm
            _ ≤ C ^ 2 * ‖J h‖ ^ 2 := hsq
            _ ≤ C ^ 2 * (‖S h‖ * ‖h‖) := mul_le_mul_of_nonneg_left hinner (sq_nonneg C)
            _ = (C ^ 2 * ‖S h‖) * ‖h‖ := by ring
        exact le_of_mul_le_mul_right hmul hhn
    have hS_dist (h₁ h₂ : H) : dist h₁ h₂ ≤ C ^ 2 * dist (S h₁) (S h₂) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hS_bound (h₁ - h₂)
    have hK : IsCompact (closure ((S : H → H) '' Metric.closedBall (0 : H) 1)) :=
      hS_comp.isCompact_closure_image_closedBall 1
    have htb : TotallyBounded (Metric.closedBall (0 : H) 1) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      let δ : ℝ := ε / (2 * (C ^ 2 + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨s, _, hs_fin, hcover⟩ := hK.finite_cover_balls hδ
      classical
      let s' := {y ∈ s | (Metric.ball y δ ∩ ((S : H → H) '' Metric.closedBall (0 : H) 1)).Nonempty}
      have hs'_fin : s'.Finite := hs_fin.subset (fun _ hy => hy.1)
      haveI : Finite s' := hs'_fin.to_subtype
      have hex (y : s') : ∃ x ∈ Metric.closedBall (0 : H) 1, S x ∈ Metric.ball y.1 δ := by
        obtain ⟨z, hz, x, hx, rfl⟩ := y.2.2
        exact ⟨x, hx, hz⟩
      let choose_x : s' → H := fun y => Classical.choose (hex y)
      have hchoose_ball (y : s') : S (choose_x y) ∈ Metric.ball y.1 δ :=
        (Classical.choose_spec (hex y)).2
      refine ⟨Set.range choose_x, Set.finite_range choose_x, ?_⟩
      intro x hx
      have hSx : (S : H → H) x ∈ closure ((S : H → H) '' Metric.closedBall (0 : H) 1) :=
        subset_closure ⟨x, hx, rfl⟩
      obtain ⟨y, hys, hyball⟩ := by simpa only [Set.mem_iUnion] using hcover hSx
      have hy_s' : y ∈ s' := ⟨hys, ⟨S x, hyball, x, hx, rfl⟩⟩
      have hdist_S : dist (S x) (S (choose_x ⟨y, hy_s'⟩)) < 2 * δ := by
        calc
          dist (S x) (S (choose_x ⟨y, hy_s'⟩))
              ≤ dist (S x) y + dist y (S (choose_x ⟨y, hy_s'⟩)) := dist_triangle _ _ _
          _ < δ + δ := add_lt_add (Metric.mem_ball.mp hyball)
                (dist_comm (S (choose_x ⟨y, hy_s'⟩)) y ▸ Metric.mem_ball.mp (hchoose_ball ⟨y, hy_s'⟩))
          _ = 2 * δ := by ring
      have hdist_x : dist x (choose_x ⟨y, hy_s'⟩) < ε := by
        calc
          dist x (choose_x ⟨y, hy_s'⟩)
              ≤ C ^ 2 * dist (S x) (S (choose_x ⟨y, hy_s'⟩)) := hS_dist _ _
          _ ≤ (C ^ 2 + 1) * dist (S x) (S (choose_x ⟨y, hy_s'⟩)) := by
                have hdn : 0 ≤ dist (S x) (S (choose_x ⟨y, hy_s'⟩)) := dist_nonneg
                nlinarith
          _ < (C ^ 2 + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist_S (by positivity)
          _ = ε := by
                dsimp only [δ]
                have hpos : C ^ 2 + 1 ≠ 0 := by positivity
                field_simp [hpos]
      exact Set.mem_iUnion₂.mpr ⟨choose_x ⟨y, hy_s'⟩, ⟨⟨y, hy_s'⟩, rfl⟩, Metric.mem_ball.mpr hdist_x⟩
    have hball : IsCompact (Metric.closedBall (0 : H) 1) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, Metric.isClosed_closedBall.isComplete⟩
    haveI : WeaklyLocallyCompactSpace H :=
      ⟨fun x => ⟨Metric.closedBall x 1, by
        have himg : Metric.closedBall x 1 = (fun y => x + y) '' Metric.closedBall (0 : H) 1 := by
          ext z
          simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
          constructor
          · intro hz
            refine ⟨z - x, ?_, add_sub_cancel x z⟩
            simpa [sub_zero] using hz
          · rintro ⟨y, hy, rfl⟩
            simpa [sub_zero] using hy
        rw [himg]
        exact hball.image (continuous_add_left x),
        Metric.closedBall_mem_nhds x zero_lt_one⟩⟩
    exact FiniteDimensional.of_locallyCompactSpace ℝ
  · intro hfin
    by_cases hnt : Nontrivial H
    · have hne : (Metric.sphere (0 : H) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
      obtain ⟨f0, hf0_mem, hf0_min⟩ :=
        hcomp.exists_isMinOn hne J.continuous.norm.continuousOn
      have hf0_norm : ‖f0‖ = 1 := mem_sphere_zero_iff_norm.mp hf0_mem
      have hf0_ne : f0 ≠ 0 := fun h => by simp [h] at hf0_norm
      have hJf0_ne : J f0 ≠ 0 := fun h => hf0_ne (hJ_inj (by rw [h, map_zero]))
      have hJf0_pos : 0 < ‖J f0‖ := norm_pos_iff.mpr hJf0_ne
      refine ⟨‖J f0‖⁻¹, inv_pos.mpr hJf0_pos, fun f => ?_⟩
      by_cases hf : f = 0
      · simp [hf]
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let u : H := ‖f‖⁻¹ • f
        have hu_mem : u ∈ Metric.sphere (0 : H) 1 := by
          rw [mem_sphere_zero_iff_norm]
          dsimp only [u]
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfn.ne']
        have hmin : ‖J f0‖ ≤ ‖J u‖ := hf0_min hu_mem
        have hJu : ‖J u‖ = ‖f‖⁻¹ * ‖J f‖ := by
          dsimp only [u]
          rw [map_smul, norm_smul, norm_inv, norm_norm]
        rw [hJu] at hmin
        have hmul : ‖J f0‖ * ‖f‖ ≤ ‖J f‖ := by
          calc
            ‖J f0‖ * ‖f‖ ≤ (‖f‖⁻¹ * ‖J f‖) * ‖f‖ := mul_le_mul_of_nonneg_right hmin hfn.le
            _ = ‖J f‖ := by field_simp [hfn.ne']
        calc
          ‖f‖ = ‖J f0‖⁻¹ * (‖J f0‖ * ‖f‖) := by field_simp [hJf0_pos.ne']
          _ ≤ ‖J f0‖⁻¹ * ‖J f‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hJf0_pos.le)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨1, zero_lt_one, fun f => by simp [Subsingleton.elim f 0]⟩
