import OMAStatements.S_mo_114156
import Mathlib

open OMA.S_mo_114156

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp_cov hσ_inv hσ_free hρ_inv hρ_free hp_eq Z _ _ r hr1 hiso
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro g
  refine le_antisymm ?_ ?_
  · calc ‖r g‖ ≤ ‖r‖ * ‖g‖ := r.le_opNorm g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  · by_cases hg0 : g = 0
    · simp [hg0]
    have hne : Nonempty X := by
      by_contra h
      exact hg0 (Subtype.ext (ContinuousMap.ext fun x => (not_nonempty_iff.mp h).elim x))
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm.comp g.val.continuous).continuousOn
    have hgnorm : ‖g‖ = ‖g.val x₀‖ := by
      refine le_antisymm ?_ (ContinuousMap.norm_coe_le_norm g.val x₀)
      exact (ContinuousMap.norm_le g.val (norm_nonneg (g.val x₀))).mpr fun x => hx₀ (Set.mem_univ x)
    let c : 𝕜 := g.val x₀
    have hc0 : c ≠ 0 := by
      intro hc
      apply hg0
      rw [← norm_eq_zero, hgnorm]
      simpa [c] using hc
    let g₁ : odd 𝕜 ρ := c⁻¹ • g
    have hg₁_x₀ : g₁.val x₀ = 1 := by
      change c⁻¹ * g.val x₀ = 1
      exact inv_mul_cancel₀ hc0
    have hg₁_norm : ‖g₁‖ = 1 := by
      change ‖c⁻¹ • g.val‖ = 1
      rw [norm_smul, norm_inv, show ‖g.val‖ = ‖g‖ from rfl, hgnorm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)
    have hr_g₁ : 1 ≤ ‖r g₁‖ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hsub : 1 - ε ≤ ‖r g₁‖ := by
        let U₁ : Set X := {x | ‖g₁.val x - 1‖ < ε}
        have hU₁_open : IsOpen U₁ :=
          isOpen_lt (continuous_norm.comp (g₁.val.continuous.sub continuous_const)) continuous_const
        have hx₀_U₁ : x₀ ∈ U₁ := by
          simp [U₁, hg₁_x₀, hε]
        obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hx₀_W₁, hρx₀_W₂, hW_disj⟩ :=
          t2_separation (hρ_free x₀).symm
        let U : Set X := U₁ ∩ W₁ ∩ ρ ⁻¹' W₂
        have hU_open : IsOpen U :=
          (hU₁_open.inter hW₁_open).inter (hW₂_open.preimage ρ.continuous)
        have hx₀_U : x₀ ∈ U := ⟨⟨hx₀_U₁, hx₀_W₁⟩, hρx₀_W₂⟩
        have hU_disj : ∀ x ∈ U, ρ x ∉ U := by
          intro x hx hρx
          exact Set.disjoint_left.mp hW_disj hρx.1.2 hx.2
        have hUc_closed : IsClosed Uᶜ := hU_open.isClosed_compl
        have hpUc_closed : IsClosed (p '' Uᶜ) :=
          (hUc_closed.isCompact.image p.continuous).isClosed
        let V : Set K := (p '' Uᶜ)ᶜ
        have hV_open : IsOpen V := hpUc_closed.isOpen_compl
        have hV_ne : V.Nonempty := by
          by_contra hV_empty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hV_empty
          have hUc_univ : Uᶜ = Set.univ := hp_cov.2.2 Uᶜ hUc_closed hV_empty
          have : x₀ ∈ (Set.univ : Set X) := Set.mem_univ x₀
          rw [← hUc_univ] at this
          exact this hx₀_U
        obtain ⟨k₀, hk₀_V⟩ := hV_ne
        have hp_sub : ∀ x, p x ∈ V → x ∈ U := by
          intro x hx
          by_contra hxU
          exact hx ⟨x, hxU, rfl⟩
        have hV_disj : ∀ k ∈ V, σ k ∉ V := by
          intro k hk hσk
          obtain ⟨x, rfl⟩ := hp_cov.2.1 k
          have hxU : x ∈ U := hp_sub x hk
          have hρxU : ρ x ∈ U := hp_sub (ρ x) (by rw [hp_eq]; exact hσk)
          exact hU_disj x hxU hρxU
        obtain ⟨φ, hφ_Vc, hφ_k₀, hφ_Icc⟩ :=
          exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl isClosed_singleton
            (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hk₀_V))
        let f_fun : C(K, 𝕜) :=
          ⟨fun k => algebraMap ℝ 𝕜 (φ k - φ (σ k)),
            (RCLike.continuous_ofReal).comp (φ.continuous.sub (φ.continuous.comp σ.continuous))⟩
        have hf_odd : ∀ k, f_fun (σ k) = -f_fun k := by
          intro k
          change algebraMap ℝ 𝕜 (φ (σ k) - φ (σ (σ k))) = -algebraMap ℝ 𝕜 (φ k - φ (σ k))
          rw [hσ_inv k, ← map_neg, neg_sub]
        let f : odd 𝕜 σ := ⟨f_fun, hf_odd⟩
        have hf_norm : ‖f‖ = 1 := by
          refine le_antisymm ?_ ?_
          · refine (ContinuousMap.norm_le f_fun zero_le_one).mpr fun k => ?_
            change ‖algebraMap ℝ 𝕜 (φ k - φ (σ k))‖ ≤ 1
            rw [RCLike.norm_ofReal, abs_le]
            have h1 := hφ_Icc k
            have h2 := hφ_Icc (σ k)
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          · have hk₀_eq : ‖f_fun k₀‖ = 1 := by
              change ‖algebraMap ℝ 𝕜 (φ k₀ - φ (σ k₀))‖ = 1
              have h1 : φ k₀ = 1 := hφ_k₀ rfl
              have h2 : φ (σ k₀) = 0 := hφ_Vc (hV_disj k₀ hk₀_V)
              rw [h1, h2, sub_zero, map_one, norm_one]
            rw [← hk₀_eq]
            exact ContinuousMap.norm_coe_le_norm f_fun k₀
        let half : 𝕜 := algebraMap ℝ 𝕜 (1 / 2 : ℝ)
        have hdiff_norm : ‖pullback 𝕜 p σ ρ hp_eq f - half • g₁‖ ≤ 1 / 2 + 1 / 2 * ε := by
          refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
          change ‖f_fun (p x) - half * g₁.val x‖ ≤ 1 / 2 + 1 / 2 * ε
          have hbound_U : ∀ y ∈ U, p y ∈ V → ‖f_fun (p y) - half * g₁.val y‖ ≤ 1 / 2 + 1 / 2 * ε := by
            intro y hyU hpV
            have hσp : φ (σ (p y)) = 0 := hφ_Vc (hV_disj (p y) hpV)
            have hf_y : f_fun (p y) = algebraMap ℝ 𝕜 (φ (p y)) := by
              change algebraMap ℝ 𝕜 (φ (p y) - φ (σ (p y))) = _
              rw [hσp, sub_zero]
            rw [hf_y]
            calc ‖algebraMap ℝ 𝕜 (φ (p y)) - half * g₁.val y‖
                = ‖(algebraMap ℝ 𝕜 (φ (p y)) - half) + half * (1 - g₁.val y)‖ := by
                  congr 1; ring
              _ ≤ ‖algebraMap ℝ 𝕜 (φ (p y)) - half‖ + ‖half * (1 - g₁.val y)‖ := norm_add_le _ _
              _ ≤ 1 / 2 + 1 / 2 * ε := by
                  have h1 : ‖algebraMap ℝ 𝕜 (φ (p y)) - half‖ ≤ 1 / 2 := by
                    rw [← map_sub, RCLike.norm_ofReal, abs_le]
                    have hI := hφ_Icc (p y)
                    constructor <;> linarith [hI.1, hI.2]
                  have h2 : ‖half * (1 - g₁.val y)‖ ≤ 1 / 2 * ε := by
                    rw [norm_mul, show ‖half‖ = 1 / 2 by simp [half]]
                    have hyU₁ : ‖g₁.val y - 1‖ < ε := hyU.1.1
                    rw [norm_sub_rev] at hyU₁
                    exact mul_le_mul_of_nonneg_left hyU₁.le (by norm_num)
                  exact add_le_add h1 h2
          by_cases hpx : p x ∈ V
          · exact hbound_U x (hp_sub x hpx) hpx
          · by_cases hσpx : σ (p x) ∈ V
            · have hρx_V : p (ρ x) ∈ V := by rw [hp_eq]; exact hσpx
              have hρx_U : ρ x ∈ U := hp_sub (ρ x) hρx_V
              have hneg : f_fun (p x) - half * g₁.val x = -(f_fun (p (ρ x)) - half * g₁.val (ρ x)) := by
                have h1 : f_fun (p (ρ x)) = -f_fun (p x) := by
                  rw [hp_eq]; exact hf_odd (p x)
                have h2 : g₁.val (ρ x) = -g₁.val x := g₁.property x
                rw [h1, h2]; ring
              rw [hneg, norm_neg]
              exact hbound_U (ρ x) hρx_U hρx_V
            · have h1 : φ (p x) = 0 := hφ_Vc hpx
              have h2 : φ (σ (p x)) = 0 := hφ_Vc hσpx
              have hf0 : f_fun (p x) = 0 := by
                change algebraMap ℝ 𝕜 (φ (p x) - φ (σ (p x))) = 0
                rw [h1, h2, sub_zero, map_zero]
              rw [hf0, zero_sub, norm_neg, norm_mul, show ‖half‖ = 1 / 2 by simp [half]]
              have hgx : ‖g₁.val x‖ ≤ 1 := by
                rw [← hg₁_norm]
                exact ContinuousMap.norm_coe_le_norm g₁.val x
              linarith
        have hiso_norm : ‖r (pullback 𝕜 p σ ρ hp_eq f)‖ = 1 := by
          have h0 : r (pullback 𝕜 p σ ρ hp_eq 0) = 0 := by simp
          rw [← dist_zero_right, ← h0, hiso.dist_eq, dist_zero_right, hf_norm]
        have hr_diff : ‖r (pullback 𝕜 p σ ρ hp_eq f) - half • r g₁‖ ≤ 1 / 2 + 1 / 2 * ε := by
          rw [← map_smul, ← map_sub]
          calc ‖r (pullback 𝕜 p σ ρ hp_eq f - half • g₁)‖
              ≤ ‖r‖ * ‖pullback 𝕜 p σ ρ hp_eq f - half • g₁‖ := r.le_opNorm _
            _ ≤ 1 * (1 / 2 + 1 / 2 * ε) :=
                mul_le_mul hr1 hdiff_norm (norm_nonneg _) zero_le_one
            _ = 1 / 2 + 1 / 2 * ε := one_mul _
        have htri : ‖r (pullback 𝕜 p σ ρ hp_eq f)‖ - ‖half • r g₁‖ ≤
            ‖r (pullback 𝕜 p σ ρ hp_eq f) - half • r g₁‖ :=
          norm_sub_norm_le _ _
        have hhalf_norm : ‖half • r g₁‖ = 1 / 2 * ‖r g₁‖ := by
          rw [norm_smul, show ‖half‖ = 1 / 2 by simp [half]]
        linarith
      linarith
    have hr_g₁_eq : ‖r g₁‖ = 1 := by
      refine le_antisymm ?_ hr_g₁
      calc ‖r g₁‖ ≤ ‖r‖ * ‖g₁‖ := r.le_opNorm g₁
        _ ≤ 1 * 1 := mul_le_mul hr1 hg₁_norm.le (norm_nonneg g₁) zero_le_one
        _ = 1 := one_mul 1
    have hrg : r g = c • r g₁ := by
      rw [← map_smul]
      congr 1
      change g = c • (c⁻¹ • g)
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [hrg, norm_smul, hr_g₁_eq, mul_one, hgnorm]
