import OMAStatements.S_mo_418206
import Mathlib

open Filter
open scoped Topology BigOperators InnerProductSpace

namespace OMA.Proof_mo_418206

open OMA.S_mo_418206

private abbrev l2 := lp (fun _ : ℕ => ℝ) 2

private noncomputable def e (k : ℕ) : l2 := lp.single 2 k (1 : ℝ)

private lemma inner_e (i j : ℕ) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
  dsimp [e]
  rw [lp.inner_single_left, lp.single_apply]
  split_ifs with h
  · simp [h]
  · simp [Pi.single_apply, Ne.symm h]

private lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e k k, if_pos rfl, Real.sqrt_one]

private lemma tendsto_eval_e_zero (φ : l2 →L[ℝ] ℝ) :
    Tendsto (fun k => φ (e k)) atTop (𝓝 0) := by
  have hbessel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro N
    let v : l2 := ∑ k ∈ Finset.range N, φ (e k) • e k
    have hnorm_sq : ‖v‖ ^ 2 = ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [v]
      simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, inner_e]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        simp [hji, hji.symm]
      · intro hi'
        exact False.elim (hi' hi)
    have hphi_v : φ v = ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 := by
      dsimp [v]
      simp only [map_sum, map_smul, smul_eq_mul, sq]
    have hle : ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 ≤ ‖φ‖ * ‖v‖ := by
      rw [← hphi_v]
      exact (le_abs_self (φ v)).trans (φ.le_opNorm v)
    have hsq_le : (∑ k ∈ Finset.range N, (φ (e k)) ^ 2) ^ 2 ≤
        ‖φ‖ ^ 2 * ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 := by
      calc (∑ k ∈ Finset.range N, (φ (e k)) ^ 2) ^ 2
          ≤ (‖φ‖ * ‖v‖) ^ 2 := by gcongr
        _ = ‖φ‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = ‖φ‖ ^ 2 * ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 := by rw [hnorm_sq]
    by_cases h0 : ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 = 0
    · rw [h0]
      exact sq_nonneg _
    · have hpos : 0 < ∑ k ∈ Finset.range N, (φ (e k)) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by nlinarith) hpos
  have hsum : Summable (fun k => (φ (e k)) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hbessel
  have hsq0 : Tendsto (fun k => (φ (e k)) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm0 : Tendsto (fun k => ‖φ (e k)‖ ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using hsq0
  have hsqrt : Tendsto (fun k => Real.sqrt (‖φ (e k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm0
  simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt

end OMA.Proof_mo_418206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha1, h⟩
  let K : Set OMA.Proof_mo_418206.l2 := Metric.closedBall 0 1
  have hKsub : K ⊆ Metric.closedBall 0 1 := Set.Subset.rfl
  have hKcl : closure (convexHull ℝ K) = Metric.closedBall 0 1 := by
    rw [(convex_closedBall (0 : OMA.Proof_mo_418206.l2) 1).convexHull_eq,
      Metric.isClosed_closedBall.closure_eq]
  let τ : ℝ := 1 / 2
  let σ : ℝ := 1 - Real.sqrt 3 / 2
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ < 1 := by norm_num [τ]
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by
    dsimp [σ]
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have heqv := h OMA.Proof_mo_418206.l2 K hKsub hKcl τ σ hτ0 hτ1 hσ0 hσ1
  have hpos_cond : OMA.S_mo_418206.NetCondition K τ σ := by
    intro I _ _ _ u x hu hweak hdist
    have hinner := hweak (innerSL ℝ x)
    have hlim : Tendsto (fun i => (3 / 4 : ℝ) - 2 * (⟪x, u i⟫_ℝ - ⟪x, x⟫_ℝ))
        atTop (𝓝 (3 / 4)) := by
      have hsub : Tendsto (fun i => ⟪x, u i⟫_ℝ - ⟪x, x⟫_ℝ) atTop (𝓝 0) := by
        simpa [sub_self] using hinner.sub_const ⟪x, x⟫_ℝ
      simpa using (tendsto_const_nhds.sub (hsub.const_mul 2))
    have hbound : ∀ i : I, ‖x‖ ^ 2 ≤ 3 / 4 - 2 * (⟪x, u i⟫_ℝ - ⟪x, x⟫_ℝ) := by
      intro i
      have hui : ‖u i‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu i
      have hsq_u : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i)]
      have hsq_d : (1 / 4 : ℝ) ≤ ‖u i - x‖ ^ 2 := by
        have hd := hdist i
        dsimp [τ] at hd
        nlinarith
      have hnorm_add : ‖u i‖ ^ 2 = ‖u i - x‖ ^ 2 + 2 * ⟪u i - x, x⟫_ℝ + ‖x‖ ^ 2 := by
        have h1 : u i = (u i - x) + x := by abel
        conv_lhs => rw [h1, norm_add_sq_real]
      have hcomm : ⟪u i - x, x⟫_ℝ = ⟪x, u i⟫_ℝ - ⟪x, x⟫_ℝ := by
        rw [real_inner_comm, inner_sub_right]
      linarith
    have hx_sq : ‖x‖ ^ 2 ≤ 3 / 4 :=
      ge_of_tendsto hlim (Eventually.of_forall hbound)
    have hx_le : ‖x‖ ≤ Real.sqrt (3 / 4) := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hx_sq
    have hsqrt_eq : Real.sqrt (3 / 4) = 1 - σ := by
      dsimp [σ]
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      ring
    exact hx_le.trans_eq hsqrt_eq
  have hneg_cond := heqv.mp hpos_cond
  let c : ℝ := Real.sqrt (1 - (b * τ) ^ 2)
  let x : OMA.Proof_mo_418206.l2 := c • OMA.Proof_mo_418206.e 0
  let u : ℕ → OMA.Proof_mo_418206.l2 := fun k => x + (b * τ) • OMA.Proof_mo_418206.e (k + 1)
  have hbt0 : 0 < b * τ := mul_pos hb0 hτ0
  have hbt_lt : b * τ < 1 / 2 := by
    dsimp [τ]
    linarith
  have hbt_sq : (b * τ) ^ 2 < 1 / 4 := by
    calc (b * τ) ^ 2 = (b * τ) * (b * τ) := sq _
      _ < (1 / 2) * (1 / 2) := mul_self_lt_mul_self hbt0.le hbt_lt
      _ = 1 / 4 := by norm_num
  have h1bt_pos : 0 ≤ 1 - (b * τ) ^ 2 := sub_nonneg.mpr (hbt_sq.le.trans (by norm_num))
  have hu_mem : ∀ k : ℕ, u k ∈ K := by
    intro k
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u k‖ ^ 2 = 1 := by
      dsimp [u, x]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        OMA.Proof_mo_418206.norm_e, OMA.Proof_mo_418206.norm_e, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, OMA.Proof_mo_418206.inner_e]
      simp only [Nat.zero_ne_add_one, ↓reduceIte, mul_zero, add_zero, sq_abs]
      rw [Real.sq_sqrt h1bt_pos]
      ring
    nlinarith [norm_nonneg (u k)]
  have hu_weak : ∀ φ : OMA.Proof_mo_418206.l2 →L[ℝ] ℝ,
      Tendsto (fun k => φ (u k)) atTop (𝓝 (φ x)) := by
    intro φ
    have h0 : Tendsto (fun k => (b * τ) * φ (OMA.Proof_mo_418206.e k)) atTop (𝓝 0) := by
      simpa using (OMA.Proof_mo_418206.tendsto_eval_e_zero φ).const_mul (b * τ)
    have h1 : (fun k => φ (u k)) = fun k => φ x + (b * τ) * φ (OMA.Proof_mo_418206.e (k + 1)) := by
      ext k
      simp [u]
    rw [h1]
    have hshift : Tendsto (fun k => (b * τ) * φ (OMA.Proof_mo_418206.e (k + 1))) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.add hshift
  have hu_dist : ∀ k : ℕ, b * τ ≤ ‖u k - x‖ := by
    intro k
    dsimp [u]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hbt0.le,
      OMA.Proof_mo_418206.norm_e, mul_one]
  have hx_bound := hneg_cond ℕ u x hu_mem hu_weak hu_dist
  have hx_norm : ‖x‖ = c := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      OMA.Proof_mo_418206.norm_e, mul_one]
  have hc_gt : Real.sqrt 3 / 2 < c := by
    dsimp [c]
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
    exact sub_lt_sub_left hbt_sq 1
  have ha_lt : 1 - a * σ < Real.sqrt 3 / 2 := by
    have : 1 - σ = Real.sqrt 3 / 2 := by dsimp [σ]; ring
    nlinarith [ha1, hσ0]
  linarith
