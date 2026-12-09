import OMAStatements.S_mo_466328

namespace MO466328

open scoped ComplexInnerProductSpace RealInnerProductSpace
open MeasureTheory Set Filter Topology

universe u

/-! ### Section 1: Rank-one operators and unitary implementation of *-automorphisms -/

section RankOne

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_self (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma inner_self_one {e : H} (he : ‖e‖ = 1) : inner ℂ e e = 1 := by
  rw [inner_self_eq_norm_sq_to_K, he]
  simp

private noncomputable def rankOne (x y : H) : H →L[ℂ] H :=
  (innerSL ℂ y).smulRight x

private lemma rankOne_apply (x y z : H) :
    rankOne x y z = inner ℂ y z • x := rfl

private lemma rankOne_add_left (x₁ x₂ y : H) :
    rankOne (x₁ + x₂) y = rankOne x₁ y + rankOne x₂ y := by
  ext z
  simp [rankOne_apply, smul_add]

private lemma rankOne_smul_left (c : ℂ) (x y : H) :
    rankOne (c • x) y = c • rankOne x y := by
  ext z
  change inner ℂ y z • (c • x) = c • (inner ℂ y z • x)
  rw [smul_comm]

private lemma rankOne_mul_rankOne (x₁ y₁ x₂ y₂ : H) :
    rankOne x₁ y₁ * rankOne x₂ y₂ = inner ℂ y₁ x₂ • rankOne x₁ y₂ := by
  ext z
  change rankOne x₁ y₁ (rankOne x₂ y₂ z) = inner ℂ y₁ x₂ • rankOne x₁ y₂ z
  simp only [rankOne_apply, inner_smul_right, smul_smul, mul_comm]

private lemma mul_rankOne (A : H →L[ℂ] H) (x y : H) :
    A * rankOne x y = rankOne (A x) y := by
  ext z
  change A (rankOne x y z) = rankOne (A x) y z
  simp [rankOne_apply]

private lemma rankOne_proj_mul (e : H) (he : ‖e‖ = 1) :
    rankOne e e * rankOne e e = rankOne e e := by
  rw [rankOne_mul_rankOne, inner_self_one he, one_smul]

private lemma rankOne_mul_proj (x e : H) (he : ‖e‖ = 1) :
    rankOne x e * rankOne e e = rankOne x e := by
  rw [rankOne_mul_rankOne, inner_self_one he, one_smul]

section Complete

variable [CompleteSpace H]

private lemma star_rankOne (x y : H) :
    star (rankOne x y) = rankOne y x := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff (rankOne y x) (rankOne x y)).2 fun z w => by
    simp only [rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring).symm

private noncomputable def implLin (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e f : H) :
    H →ₗ[ℂ] H where
  toFun x := α (rankOne x e) f
  map_add' x y := by
    rw [rankOne_add_left, map_add]; rfl
  map_smul' c x := by
    rw [rankOne_smul_left, map_smul]; rfl

private lemma starAlgEquiv_map_star (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    α (star A) = star (α A) := α.map_star' A

private lemma implLin_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (x y : H) :
    inner ℂ (implLin α e f x) (implLin α e f y) = inner ℂ x y := by
  change inner ℂ (α (rankOne x e) f) (α (rankOne y e) f) = inner ℂ x y
  have h1 : inner ℂ (α (rankOne x e) f) (α (rankOne y e) f) =
      inner ℂ f ((star (α (rankOne x e)) * α (rankOne y e)) f) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    rfl
  rw [h1, ← starAlgEquiv_map_star α, ← map_mul α, star_rankOne, rankOne_mul_rankOne, map_smul]
  change inner ℂ f (inner ℂ x y • (α (rankOne e e) f)) = inner ℂ x y
  rw [hfix, inner_smul_right, inner_self_one hf, mul_one]

private lemma implLin_norm (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (x : H) :
    ‖implLin α e f x‖ = ‖x‖ := by
  have h := congrArg Complex.re (implLin_inner α e f hf hfix x x)
  rw [re_inner_self, re_inner_self] at h
  have h1 : 0 ≤ ‖implLin α e f x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

private noncomputable def implOp (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) : H →L[ℂ] H :=
  (implLin α e f).mkContinuous 1 fun x => by
    rw [one_mul, implLin_norm α e f hf hfix x]

private lemma implOp_apply (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (x : H) :
    implOp α e f hf hfix x = α (rankOne x e) f := rfl

private lemma implOp_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (x y : H) :
    inner ℂ (implOp α e f hf hfix x) (implOp α e f hf hfix y) = inner ℂ x y :=
  implLin_inner α e f hf hfix x y

private lemma implOp_intertwine (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (A : H →L[ℂ] H) :
    α A * implOp α e f hf hfix = implOp α e f hf hfix * A := by
  ext x
  change (α A * α (rankOne x e)) f = α (rankOne (A x) e) f
  rw [← map_mul α, mul_rankOne]

private lemma implOp_mem_unitary (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) :
    implOp α e f hf hfix ∈ unitary (H →L[ℂ] H) := by
  set V := implOp α e f hf hfix
  have hleft : star V * V = 1 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (star V (V x)) y = inner ℂ x y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      implOp_inner]
  have hsurj : Function.Surjective V := by
    intro z
    refine ⟨α.symm (rankOne z f) e, ?_⟩
    have h1 := congrArg (fun T : H →L[ℂ] H => T e)
      (implOp_intertwine α e f hf hfix (α.symm (rankOne z f)))
    change α (α.symm (rankOne z f)) (V e) = V (α.symm (rankOne z f) e) at h1
    rw [StarAlgEquiv.apply_symm_apply] at h1
    rw [← h1]
    have hVe : V e = f := hfix
    rw [hVe, rankOne_apply, inner_self_one hf, one_smul]
  have hright : V * star V = 1 := by
    ext z
    rcases hsurj z with ⟨x, rfl⟩
    calc
      (V * star V) (V x) = V ((star V * V) x) := rfl
      _ = V x := by rw [hleft]; rfl
  exact ⟨hleft, hright⟩

private lemma implOp_implements (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (e f : H) (hf : ‖f‖ = 1) (hfix : α (rankOne e e) f = f) (A : H →L[ℂ] H) :
    α A = implOp α e f hf hfix * A * star (implOp α e f hf hfix) := by
  have hu := implOp_mem_unitary α e f hf hfix
  calc
    α A = α A * (implOp α e f hf hfix * star (implOp α e f hf hfix)) := by
          rw [hu.2, mul_one]
    _ = (α A * implOp α e f hf hfix) * star (implOp α e f hf hfix) := by
          rw [mul_assoc]
    _ = implOp α e f hf hfix * A * star (implOp α e f hf hfix) := by
          rw [implOp_intertwine]

private lemma unitary_norm_apply {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖W x‖ = ‖x‖ := by
  have h : inner ℂ (W x) (W x) = inner ℂ x x := by
    have h1 : inner ℂ (W x) (W x) = inner ℂ x ((star W * W) x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      rfl
    rw [h1, hW.1]
    rfl
  have hr := congrArg Complex.re h
  rw [re_inner_self, re_inner_self] at hr
  have h1 : 0 ≤ ‖W x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

private lemma unitary_smul_exp_I {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) • W ∈ unitary (H →L[ℂ] H) := by
  have hexp : star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    simp
  have hexp2 : Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [mul_comm]; exact hexp
  constructor
  · rw [star_smul, smul_mul_smul_comm, hexp, hW.1, one_smul]
  · rw [star_smul, smul_mul_smul_comm, hexp2, hW.2, one_smul]

omit [CompleteSpace H] in
private lemma comm_all_eq_scalar (e : H) (he : ‖e‖ = 1) (W : H →L[ℂ] H)
    (hcomm : ∀ A : H →L[ℂ] H, W * A = A * W) :
    W = inner ℂ e (W e) • (1 : H →L[ℂ] H) := by
  ext x
  have h := congrArg (fun T : H →L[ℂ] H => T e) (hcomm (rankOne x e))
  change W (rankOne x e e) = rankOne x e (W e) at h
  rw [rankOne_apply, rankOne_apply, inner_self_one he, one_smul] at h
  exact h

private lemma sigma_zero (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hgrp : ∀ s t A, σ (s + t) A = σ s (σ t A)) (A : H →L[ℂ] H) :
    σ 0 A = A := by
  have h := hgrp 0 0 ((σ 0).symm A)
  rw [add_zero, StarAlgEquiv.apply_symm_apply] at h
  exact h.symm

end Complete

end RankOne

/-! ### Section 2: Real 2-cocycle trivialization by interval integration -/

section Cocycle

private lemma arg_abs_lt_pi_div_three {z : ℂ} (hnorm : ‖z‖ = 1) (hre : (1 : ℝ) / 2 < z.re) :
    |z.arg| < Real.pi / 3 := by
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hcos : (1 : ℝ) / 2 < Real.cos z.arg := by
    rw [Complex.cos_arg hz0, hnorm, div_one]; exact hre
  have hpos : 0 < z.re := by linarith
  have harg_lt : |z.arg| < Real.pi / 2 := by
    rw [abs_lt]
    have h1 := Complex.arg_lt_pi_div_two_iff.2 (Or.inl hpos)
    have h2 := Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hpos)
    exact ⟨h2, h1⟩
  have hcos_abs : Real.cos (Real.pi / 3) < Real.cos |z.arg| := by
    rw [Real.cos_abs, Real.cos_pi_div_three]; exact hcos
  by_contra hge
  push Not at hge
  have hmono : Real.cos |z.arg| ≤ Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ hge
  linarith

private lemma cocycle_real_eq {φ : ℝ → ℝ → ℝ}
    {r s t : ℝ}
    (h1 : |φ r s| < Real.pi / 3) (h2 : |φ (r + s) t| < Real.pi / 3)
    (h3 : |φ r (s + t)| < Real.pi / 3) (h4 : |φ s t| < Real.pi / 3)
    (hexp : Complex.exp (((φ r s + φ (r + s) t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((φ r (s + t) + φ s t : ℝ) : ℂ) * Complex.I)) :
    φ r s + φ (r + s) t = φ r (s + t) + φ s t := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have him : φ r s + φ (r + s) t = φ r (s + t) + φ s t + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add] at h
    simpa [mul_assoc] using h
  have hbound : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    have hdiff : (k : ℝ) * (2 * Real.pi) =
        φ r s + φ (r + s) t - φ r (s + t) - φ s t := by linarith
    rw [hdiff]
    have htri : |φ r s + φ (r + s) t - φ r (s + t) - φ s t| ≤
        |φ r s| + |φ (r + s) t| + |φ r (s + t)| + |φ s t| := by
      calc
        |φ r s + φ (r + s) t - φ r (s + t) - φ s t|
            ≤ |φ r s + φ (r + s) t - φ r (s + t)| + |φ s t| := abs_sub _ _
        _ ≤ (|φ r s + φ (r + s) t| + |φ r (s + t)|) + |φ s t| := by
              gcongr; exact abs_sub _ _
        _ ≤ (|φ r s| + |φ (r + s) t|) + |φ r (s + t)| + |φ s t| := by
              gcongr; exact abs_add_le _ _
        _ = _ := by ring
    linarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)] at hbound
  have hk1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_int : |k| < 1 := by exact_mod_cast hk1
    rw [abs_lt] at hk_int
    omega
  rw [hk0] at him
  simp at him
  exact him

private lemma cocycle_integral_trivialize {φ : ℝ → ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2)
      (Icc (-(3 * η)) (3 * η) ×ˢ Icc (-(3 * η)) (3 * η)))
    (hbound : ∀ r s, |r| ≤ 3 * η → |s| ≤ 3 * η → |φ r s| ≤ Real.pi)
    (hcoc : ∀ r s t, |r| ≤ 2 * η → |s| ≤ 2 * η → |t| ≤ 2 * η →
      |r + s| ≤ 3 * η → |s + t| ≤ 3 * η →
      φ r s + φ (r + s) t = φ r (s + t) + φ s t) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (-η) η) ∧
      ∀ r s, |r| ≤ η / 2 → |s| ≤ η / 2 → θ r + θ s - θ (r + s) = φ r s := by
  let θ : ℝ → ℝ := fun s =>
    η⁻¹ * ((∫ u in (0 : ℝ)..η, φ s u) - (∫ u in (0 : ℝ)..s, φ u η))
  have hmem_rect : ∀ a b, |a| ≤ 3 * η → |b| ≤ 3 * η →
      (a, b) ∈ Icc (-(3 * η)) (3 * η) ×ˢ Icc (-(3 * η)) (3 * η) := fun a b ha hb =>
    ⟨abs_le.1 ha, abs_le.1 hb⟩
  have hcont_left : ∀ b, |b| ≤ 3 * η →
      ContinuousOn (fun a => φ a b) (Icc (-(3 * η)) (3 * η)) := by
    intro b hb
    have h1 : ContinuousOn (fun a : ℝ => (a, b)) (Icc (-(3 * η)) (3 * η)) :=
      continuousOn_id.prodMk continuousOn_const
    exact hcont.comp h1 fun a ha => ⟨ha, abs_le.1 hb⟩
  have hcont_right : ∀ a, |a| ≤ 3 * η →
      ContinuousOn (fun b => φ a b) (Icc (-(3 * η)) (3 * η)) := by
    intro a ha
    have h1 : ContinuousOn (fun b : ℝ => (a, b)) (Icc (-(3 * η)) (3 * η)) :=
      continuousOn_const.prodMk continuousOn_id
    exact hcont.comp h1 fun b hb => ⟨abs_le.1 ha, hb⟩
  have hint_left : ∀ b a₁ a₂, |b| ≤ 3 * η → |a₁| ≤ 3 * η → |a₂| ≤ 3 * η →
      IntervalIntegrable (fun a => φ a b) volume a₁ a₂ := by
    intro b a₁ a₂ hb ha₁ ha₂
    apply ((hcont_left b hb).mono _).intervalIntegrable
    intro x hx
    have h1 := abs_le.1 ha₁
    have h2 := abs_le.1 ha₂
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
  have hint_right : ∀ a b₁ b₂, |a| ≤ 3 * η → |b₁| ≤ 3 * η → |b₂| ≤ 3 * η →
      IntervalIntegrable (fun b => φ a b) volume b₁ b₂ := by
    intro a b₁ b₂ ha hb₁ hb₂
    apply ((hcont_right a ha).mono _).intervalIntegrable
    intro x hx
    have h1 := abs_le.1 hb₁
    have h2 := abs_le.1 hb₂
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨θ, ?_, ?_⟩
  · -- Continuity of θ on Icc (-η) η
    have hcont1 : ContinuousOn (fun s => ∫ u in (0 : ℝ)..η, φ s u) (Icc (-η) η) := by
      have heq : (fun s => ∫ u in (0 : ℝ)..η, φ s u) =
          (fun s => ∫ u in Ioc (0 : ℝ) η, φ s u) := by
        ext s; exact intervalIntegral.integral_of_le hη.le
      rw [heq]
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => Real.pi) ?_ ?_ ?_ ?_
      · intro s hs
        have hs3 : |s| ≤ 3 * η := by
          rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ((hcont_right s hs3).mono fun u hu =>
          ⟨by linarith [hu.1], by linarith [hu.2]⟩).aestronglyMeasurable measurableSet_Ioc
      · intro s hs
        have hs3 : |s| ≤ 3 * η := by
          rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu3 : |u| ≤ 3 * η := by
          rw [abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simpa [Real.norm_eq_abs] using hbound s u hs3 hu3
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu3 : |u| ≤ 3 * η := by
          rw [abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact (hcont_left u hu3).mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont2 : ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, φ u η) (Icc (-η) η) := by
      have hη3 : |η| ≤ 3 * η := by rw [abs_of_pos hη]; linarith
      have hint_full : IntegrableOn (fun u => φ u η) (uIcc (-η) η) volume := by
        rw [uIcc_of_le (by linarith : -η ≤ η)]
        exact ((hcont_left η hη3).mono fun u hu =>
          ⟨by linarith [hu.1], by linarith [hu.2]⟩).integrableOn_Icc
      have hprim : ContinuousOn (fun s => ∫ u in (-η)..s, φ u η) (Icc (-η) η) := by
        simpa only [uIcc_of_le (by linarith : -η ≤ η)] using
          intervalIntegral.continuousOn_primitive_interval hint_full
      have hsub : ContinuousOn
          (fun s => (∫ u in (-η)..s, φ u η) - (∫ u in (-η)..(0 : ℝ), φ u η)) (Icc (-η) η) :=
        hprim.sub continuousOn_const
      refine hsub.congr fun s hs => ?_
      have hs3 : |s| ≤ 3 * η := by
        rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_left η (-η) 0 hη3 (by rw [abs_neg, abs_of_pos hη]; linarith) (by rw [abs_zero]; linarith))
        (hint_left η 0 s hη3 (by rw [abs_zero]; linarith) hs3)
      linarith
    exact continuousOn_const.mul (hcont1.sub hcont2)
  · -- Exact algebraic cocycle identity for |r| ≤ η / 2, |s| ≤ η / 2
    intro r s hr hs
    have hr3 : |r| ≤ 3 * η := by linarith
    have hs3 : |s| ≤ 3 * η := by linarith
    have hrs : |r + s| ≤ η := by
      calc |r + s| ≤ |r| + |s| := abs_add_le r s
        _ ≤ η / 2 + η / 2 := add_le_add hr hs
        _ = η := by ring
    have hrs3 : |r + s| ≤ 3 * η := by linarith
    have hη3 : |η| ≤ 3 * η := by rw [abs_of_pos hη]; linarith
    have h03 : |(0 : ℝ)| ≤ 3 * η := by rw [abs_zero]; linarith
    have hηs3 : |η + s| ≤ 3 * η := by
      calc |η + s| ≤ |η| + |s| := abs_add_le η s
        _ ≤ η + η / 2 := by rw [abs_of_pos hη]; linarith
        _ ≤ 3 * η := by linarith
    have h_step1 :
        (∫ u in (0 : ℝ)..(r + s), φ u η) - (∫ u in (0 : ℝ)..r, φ u η) -
          (∫ u in (0 : ℝ)..s, φ u η) =
        (∫ u in η..(η + s), φ r u) - (∫ u in (0 : ℝ)..s, φ r u) := by
      have hadj : (∫ u in (0 : ℝ)..r, φ u η) + (∫ u in r..(r + s), φ u η) =
          ∫ u in (0 : ℝ)..(r + s), φ u η :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_left η 0 r hη3 h03 hr3) (hint_left η r (r + s) hη3 hr3 hrs3)
      have hshift1 : ∫ u in r..(r + s), φ u η = ∫ v in (0 : ℝ)..s, φ (r + v) η := by
        rw [intervalIntegral.integral_comp_add_left (fun u => φ u η) r, add_zero]
      have hi_rv : IntervalIntegrable (fun v => φ (r + v) η) volume 0 s := by
        apply ((hcont_left η hη3).comp (continuousOn_const.add continuousOn_id) fun v hv => ?_).intervalIntegrable
        have hv_abs : |v| ≤ η / 2 := by
          rw [Set.mem_uIcc] at hv
          have hs' := abs_le.1 hs
          rw [abs_le]
          rcases hv with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
        have hrv3 : |r + v| ≤ 3 * η := by
          calc |r + v| ≤ |r| + |v| := abs_add_le _ _
            _ ≤ η / 2 + η / 2 := add_le_add hr hv_abs
            _ ≤ 3 * η := by linarith
        exact abs_le.1 hrv3
      have hsub1 : (∫ v in (0 : ℝ)..s, φ (r + v) η) - (∫ v in (0 : ℝ)..s, φ v η) =
          ∫ v in (0 : ℝ)..s, (φ (r + v) η - φ v η) :=
        (intervalIntegral.integral_sub hi_rv (hint_left η 0 s hη3 h03 hs3)).symm
      have hcongr : ∫ v in (0 : ℝ)..s, (φ (r + v) η - φ v η) =
          ∫ v in (0 : ℝ)..s, (φ r (v + η) - φ r v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        have hv_abs : |v| ≤ η / 2 := by
          rw [Set.mem_uIcc] at hv
          have hs' := abs_le.1 hs
          rw [abs_le]
          rcases hv with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
        have hc := hcoc r v η (by linarith) (by linarith) (by rw [abs_of_pos hη]; linarith)
          (by calc |r + v| ≤ |r| + |v| := abs_add_le _ _
                _ ≤ η / 2 + η / 2 := add_le_add hr hv_abs
                _ ≤ 3 * η := by linarith)
          (by calc |v + η| ≤ |v| + |η| := abs_add_le _ _
                _ ≤ η / 2 + η := by rw [abs_of_pos hη]; linarith
                _ ≤ 3 * η := by linarith)
        linarith
      have hi_vη : IntervalIntegrable (fun v => φ r (v + η)) volume 0 s := by
        apply ((hcont_right r hr3).comp (continuousOn_id.add continuousOn_const) fun v hv => ?_).intervalIntegrable
        have hv_abs : |v| ≤ η / 2 := by
          rw [Set.mem_uIcc] at hv
          have hs' := abs_le.1 hs
          rw [abs_le]
          rcases hv with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
        have hvη3 : |v + η| ≤ 3 * η := by
          calc |v + η| ≤ |v| + |η| := abs_add_le _ _
            _ ≤ η / 2 + η := by rw [abs_of_pos hη]; linarith
            _ ≤ 3 * η := by linarith
        exact abs_le.1 hvη3
      have hsub2 : ∫ v in (0 : ℝ)..s, (φ r (v + η) - φ r v) =
          (∫ v in (0 : ℝ)..s, φ r (v + η)) - (∫ v in (0 : ℝ)..s, φ r v) :=
        intervalIntegral.integral_sub hi_vη (hint_right r 0 s hr3 h03 hs3)
      have hshift2 : ∫ v in (0 : ℝ)..s, φ r (v + η) = ∫ u in η..(η + s), φ r u := by
        rw [intervalIntegral.integral_comp_add_right (fun u => φ r u) η]
        simp [add_comm]
      linarith
    have h_step2 :
        (∫ u in (0 : ℝ)..η, φ r u) +
          ((∫ u in η..(η + s), φ r u) - (∫ u in (0 : ℝ)..s, φ r u)) =
        ∫ w in (0 : ℝ)..η, φ r (s + w) := by
      have hadj1 : (∫ u in (0 : ℝ)..η, φ r u) + (∫ u in η..(η + s), φ r u) =
          ∫ u in (0 : ℝ)..(η + s), φ r u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_right r 0 η hr3 h03 hη3) (hint_right r η (η + s) hr3 hη3 hηs3)
      have hadj2 : (∫ u in (0 : ℝ)..s, φ r u) + (∫ u in s..(s + η), φ r u) =
          ∫ u in (0 : ℝ)..(s + η), φ r u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_right r 0 s hr3 h03 hs3)
          (hint_right r s (s + η) hr3 hs3 (by rw [add_comm]; exact hηs3))
      have hshift3 : ∫ w in (0 : ℝ)..η, φ r (s + w) = ∫ u in s..(s + η), φ r u := by
        rw [intervalIntegral.integral_comp_add_left (fun u => φ r u) s, add_zero]
      have hcomm : η + s = s + η := add_comm η s
      rw [hshift3]
      rw [hcomm] at hadj1 ⊢
      linarith
    have h_step3 :
        (∫ w in (0 : ℝ)..η, φ r (s + w)) + (∫ w in (0 : ℝ)..η, φ s w) -
          (∫ w in (0 : ℝ)..η, φ (r + s) w) = η * φ r s := by
      have hi1 : IntervalIntegrable (fun w => φ r (s + w)) volume 0 η := by
        apply ((hcont_right r hr3).comp (continuousOn_const.add continuousOn_id) fun w hw => ?_).intervalIntegrable
        rw [Set.uIcc_of_le hη.le] at hw
        have hsw3 : |s + w| ≤ 3 * η := by
          calc |s + w| ≤ |s| + |w| := abs_add_le _ _
            _ ≤ η / 2 + η := by rw [abs_of_nonneg hw.1]; linarith [hw.2]
            _ ≤ 3 * η := by linarith
        exact abs_le.1 hsw3
      have hi2 : IntervalIntegrable (fun w => φ s w) volume 0 η :=
        hint_right s 0 η hs3 h03 hη3
      have hi3 : IntervalIntegrable (fun w => φ (r + s) w) volume 0 η :=
        hint_right (r + s) 0 η hrs3 h03 hη3
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_sub (hi1.add hi2) hi3]
      have hconst : ∫ w in (0 : ℝ)..η, (φ r (s + w) + φ s w - φ (r + s) w) =
          ∫ _ in (0 : ℝ)..η, φ r s := by
        apply intervalIntegral.integral_congr
        intro w hw
        have hw_abs : |w| ≤ η := by
          rw [Set.uIcc_of_le hη.le] at hw
          rw [abs_of_nonneg hw.1]; exact hw.2
        have hc := hcoc r s w (by linarith) (by linarith) (by linarith) hrs3
          (by calc |s + w| ≤ |s| + |w| := abs_add_le _ _
                _ ≤ η / 2 + η := add_le_add hs hw_abs
                _ ≤ 3 * η := by linarith)
        linarith
      rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have htotal :
        η * (θ r + θ s - θ (r + s)) = η * φ r s := by
      have hne : η ≠ 0 := ne_of_gt hη
      have hexpand : η * (θ r + θ s - θ (r + s)) =
          ((∫ u in (0 : ℝ)..η, φ r u) +
            ((∫ u in (0 : ℝ)..(r + s), φ u η) - (∫ u in (0 : ℝ)..r, φ u η) -
              (∫ u in (0 : ℝ)..s, φ u η))) +
          (∫ u in (0 : ℝ)..η, φ s u) - (∫ u in (0 : ℝ)..η, φ (r + s) u) := by
        simp only [θ]
        field_simp [hne]
        ring
      rw [hexpand, h_step1, h_step2, h_step3]
    exact mul_left_cancel₀ (ne_of_gt hη) htotal

end Cocycle

/-! ### Section 3: Global extension from a local strongly continuous unitary homomorphism -/

section GlobalExtension

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma strong_cont_pow {A : ℝ → H →L[ℂ] H} {S : Set ℝ}
    (hU : ∀ t ∈ S, A t ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ ξ : H, ContinuousOn (fun t => A t ξ) S) :
    ∀ k : ℕ, ∀ ξ : H, ContinuousOn (fun t => (A t ^ k) ξ) S := by
  intro k
  induction k with
  | zero =>
    intro ξ
    exact continuousOn_const
  | succ k ih =>
    intro ξ
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have h1 := Metric.continuousOn_iff.1 (ih ξ) t₀ ht₀ (ε / 2) (half_pos hε)
    have h2 := Metric.continuousOn_iff.1 (hcont ((A t₀ ^ k) ξ)) t₀ ht₀ (ε / 2) (half_pos hε)
    rcases h1 with ⟨δ₁, hδ₁, H₁⟩
    rcases h2 with ⟨δ₂, hδ₂, H₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro t ht hdist
    have hd1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hd2 : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have he1 := H₁ t ht hd1
    have he2 := H₂ t ht hd2
    rw [dist_eq_norm] at he1 he2 ⊢
    calc
      ‖(A t ^ (k + 1)) ξ - (A t₀ ^ (k + 1)) ξ‖
          = ‖A t ((A t ^ k) ξ) - A t₀ ((A t₀ ^ k) ξ)‖ := by
              rw [pow_succ', pow_succ']; rfl
      _ = ‖A t ((A t ^ k) ξ - (A t₀ ^ k) ξ) + (A t ((A t₀ ^ k) ξ) - A t₀ ((A t₀ ^ k) ξ))‖ := by
            rw [map_sub]; abel_nf
      _ ≤ ‖A t ((A t ^ k) ξ - (A t₀ ^ k) ξ)‖ + ‖A t ((A t₀ ^ k) ξ) - A t₀ ((A t₀ ^ k) ξ)‖ :=
            norm_add_le _ _
      _ = ‖(A t ^ k) ξ - (A t₀ ^ k) ξ‖ + ‖A t ((A t₀ ^ k) ξ) - A t₀ ((A t₀ ^ k) ξ)‖ := by
            rw [unitary_norm_apply (hU t ht)]
      _ < ε / 2 + ε / 2 := add_lt_add he1 he2
      _ = ε := add_halves ε

private lemma extend_local_unitary
    (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hgrp : ∀ s t A, σ (s + t) A = σ s (σ t A))
    {ρ : ℝ} (hρ : 0 < ρ)
    (U_loc : ℝ → H →L[ℂ] H)
    (hU_unit : ∀ t, |t| ≤ ρ → U_loc t ∈ unitary (H →L[ℂ] H))
    (hU_mul : ∀ r s, |r| ≤ ρ → |s| ≤ ρ → U_loc (r + s) = U_loc r * U_loc s)
    (hU_cont : ∀ ξ : H, ContinuousOn (fun t => U_loc t ξ) (Icc (-ρ) ρ))
    (hU_impl : ∀ t, |t| ≤ ρ → ∀ A, σ t A = U_loc t * A * star (U_loc t)) :
    ∃ U : ℝ → H →L[ℂ] H,
      (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ s t : ℝ, U (s + t) = U s * U t) ∧
      (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
      ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
  have hU0 : U_loc 0 = 1 := by
    have h0 : U_loc 0 = U_loc 0 * U_loc 0 := by
      simpa using hU_mul 0 0 (by simp [hρ.le]) (by simp [hρ.le])
    have hu := hU_unit 0 (by simp [hρ.le])
    calc
      U_loc 0 = star (U_loc 0) * (U_loc 0 * U_loc 0) := by
            rw [← mul_assoc, hu.1, one_mul]
      _ = star (U_loc 0) * U_loc 0 := by rw [← h0]
      _ = 1 := hu.1
  have hpow_nat : ∀ (h : ℝ) (k : ℕ), (k : ℝ) * |h| ≤ ρ →
      U_loc ((k : ℝ) * h) = U_loc h ^ k := by
    intro h k
    induction k with
    | zero =>
      intro _; simp [hU0]
    | succ k ih =>
      intro hk
      have h1 : |h| ≤ ρ := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have := mul_le_mul_of_nonneg_right hk1 (abs_nonneg h)
        linarith
      have h2 : (k : ℝ) * |h| ≤ ρ := by
        have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have := mul_le_mul_of_nonneg_right hkle (abs_nonneg h)
        linarith
      have h3 : |(k : ℝ) * h| ≤ ρ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; exact h2
      have heq : (((k + 1 : ℕ) : ℝ) * h) = (k : ℝ) * h + h := by
        push_cast; ring
      rw [heq, hU_mul ((k : ℝ) * h) h h3 h1, ih h2, pow_succ]
  have hscale : ∀ (t : ℝ) (m k : ℕ), 0 < m → 0 < k → |t| / (m : ℝ) ≤ ρ →
      U_loc (t / (m : ℝ)) ^ m = U_loc (t / ((m * k : ℕ) : ℝ)) ^ (m * k) := by
    intro t m k hm hk htm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hdiv : t / (m : ℝ) = (k : ℝ) * (t / ((m * k : ℕ) : ℝ)) := by
      push_cast; field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
    have hbd : (k : ℝ) * |t / ((m * k : ℕ) : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos (a := ((m * k : ℕ) : ℝ)) (by positivity)]
      have : (k : ℝ) * (|t| / ((m * k : ℕ) : ℝ)) = |t| / (m : ℝ) := by
        push_cast; field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
      rw [this]; exact htm
    rw [hdiv, hpow_nat (t / ((m * k : ℕ) : ℝ)) k hbd, ← pow_mul, mul_comm k m]
  have hindep : ∀ (t : ℝ) (m₁ m₂ : ℕ), 0 < m₁ → 0 < m₂ →
      |t| / (m₁ : ℝ) ≤ ρ → |t| / (m₂ : ℝ) ≤ ρ →
      U_loc (t / (m₁ : ℝ)) ^ m₁ = U_loc (t / (m₂ : ℝ)) ^ m₂ := by
    intro t m₁ m₂ hm₁ hm₂ h1 h2
    calc
      U_loc (t / (m₁ : ℝ)) ^ m₁ = U_loc (t / ((m₁ * m₂ : ℕ) : ℝ)) ^ (m₁ * m₂) :=
        hscale t m₁ m₂ hm₁ hm₂ h1
      _ = U_loc (t / ((m₂ * m₁ : ℕ) : ℝ)) ^ (m₂ * m₁) := by rw [mul_comm m₁ m₂]
      _ = U_loc (t / (m₂ : ℝ)) ^ m₂ := (hscale t m₂ m₁ hm₂ hm₁ h2).symm
  let steps : ℝ → ℕ := fun t => Nat.floor (|t| / ρ) + 1
  have hsteps_pos : ∀ t, 0 < steps t := fun _ => Nat.succ_pos _
  have hsteps_le : ∀ t, |t| / (steps t : ℝ) ≤ ρ := by
    intro t
    have hlt : |t| / ρ < (steps t : ℝ) := by
      simpa only [steps, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (|t| / ρ)
    have hsp : (0 : ℝ) < (steps t : ℝ) := Nat.cast_pos.2 (hsteps_pos t)
    rw [div_le_iff₀ hsp]
    have hmul : |t| < (steps t : ℝ) * ρ := by
      have := (div_lt_iff₀ hρ).1 hlt
      linarith
    linarith
  let U : ℝ → H →L[ℂ] H := fun t => U_loc (t / (steps t : ℝ)) ^ (steps t)
  have hU_eq : ∀ (t : ℝ) (m : ℕ), 0 < m → |t| / (m : ℝ) ≤ ρ →
      U t = U_loc (t / (m : ℝ)) ^ m := fun t m hm htm =>
    hindep t (steps t) m (hsteps_pos t) hm (hsteps_le t) htm
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · -- Unitarity
    intro t
    have hbd : |t / (steps t : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos (a := (steps t : ℝ)) (Nat.cast_pos.2 (hsteps_pos t))]
      exact hsteps_le t
    exact Submonoid.pow_mem (unitary (H →L[ℂ] H)) (hU_unit _ hbd) _
  · -- Homomorphism
    intro s t
    let N : ℕ := Nat.floor ((|s| + |t|) / ρ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
    have hlt : (|s| + |t|) / ρ < (N : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((|s| + |t|) / ρ)
    have hsum_le : |s| + |t| ≤ ρ * (N : ℝ) := by
      have := (div_lt_iff₀ hρ).1 hlt
      linarith
    have hsN : |s| / (N : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hN_rpos]; linarith [abs_nonneg t]
    have htN : |t| / (N : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hN_rpos]; linarith [abs_nonneg s]
    have hstN : |s + t| / (N : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hN_rpos]; linarith [abs_add_le s t]
    have hsN' : |s / (N : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos (a := (N : ℝ)) hN_rpos]; exact hsN
    have htN' : |t / (N : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos (a := (N : ℝ)) hN_rpos]; exact htN
    have hcomm : Commute (U_loc (s / (N : ℝ))) (U_loc (t / (N : ℝ))) := by
      change U_loc (s / (N : ℝ)) * U_loc (t / (N : ℝ)) =
        U_loc (t / (N : ℝ)) * U_loc (s / (N : ℝ))
      rw [← hU_mul _ _ hsN' htN', ← hU_mul _ _ htN' hsN', add_comm]
    rw [hU_eq (s + t) N hN_pos hstN, hU_eq s N hN_pos hsN, hU_eq t N hN_pos htN,
      add_div, hU_mul _ _ hsN' htN', hcomm.mul_pow]
  · -- Strong continuity
    intro ξ
    rw [continuous_iff_continuousAt]
    intro t₀
    let M : ℕ := Nat.floor ((|t₀| + 1) / ρ) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
    have hlt : (|t₀| + 1) / ρ < (M : ℝ) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((|t₀| + 1) / ρ)
    have hbd_nbhd : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), |t| / (M : ℝ) ≤ ρ := by
      intro t ht
      have ht_abs : |t| ≤ |t₀| + 1 := by
        have h1 : |t - t₀| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |t| = |(t - t₀) + t₀| := by ring_nf
          _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
          _ ≤ 1 + |t₀| := by linarith
          _ = |t₀| + 1 := by ring
      rw [div_le_iff₀ hM_rpos]
      have := (div_lt_iff₀ hρ).1 hlt
      linarith
    have hpow_cont : ContinuousOn (fun t => (U_loc (t / (M : ℝ)) ^ M) ξ) (Ioo (t₀ - 1) (t₀ + 1)) := by
      apply strong_cont_pow (A := fun t => U_loc (t / (M : ℝ)))
      · intro t ht
        apply hU_unit
        rw [abs_div, abs_of_pos (a := (M : ℝ)) hM_rpos]
        exact hbd_nbhd t ht
      · intro η₀
        have hdiv_cont : ContinuousOn (fun t : ℝ => t / (M : ℝ)) (Ioo (t₀ - 1) (t₀ + 1)) :=
          (continuous_id.div_const _).continuousOn
        exact (hU_cont η₀).comp hdiv_cont fun t ht => by
          have hb := hbd_nbhd t ht
          have hb' : |t / (M : ℝ)| ≤ ρ := by rw [abs_div, abs_of_pos (a := (M : ℝ)) hM_rpos]; exact hb
          exact abs_le.1 hb'
    have hloc_eq : (fun t => U t ξ) =ᶠ[𝓝 t₀] (fun t => (U_loc (t / (M : ℝ)) ^ M) ξ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - 1) (t₀ + 1))]
        with t ht
      rw [hU_eq t M hM_pos (hbd_nbhd t ht)]
    have hca : ContinuousAt (fun t => (U_loc (t / (M : ℝ)) ^ M) ξ) t₀ :=
      hpow_cont.continuousAt
        (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - 1) (t₀ + 1)))
    exact hca.congr hloc_eq.symm
  · -- Implementation of σ
    intro t A
    let m : ℕ := steps t
    have hm_pos : 0 < m := hsteps_pos t
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
    let s : ℝ := t / (m : ℝ)
    have hs_bd : |s| ≤ ρ := by
      dsimp only [s]
      rw [abs_div, abs_of_pos (a := (m : ℝ)) hm_rpos]
      exact hsteps_le t
    have hiter : ∀ k : ℕ, σ ((k : ℝ) * s) A = (U_loc s ^ k) * A * star (U_loc s ^ k) := by
      intro k
      induction k with
      | zero =>
        simp [sigma_zero σ hgrp A]
      | succ k ih =>
        have hadd : (((k + 1 : ℕ) : ℝ) * s) = s + (k : ℝ) * s := by push_cast; ring
        rw [hadd, hgrp s ((k : ℝ) * s) A, ih, hU_impl s hs_bd, pow_succ', star_mul]
        simp only [mul_assoc]
    have hms : (m : ℝ) * s = t := by
      dsimp only [s]; field_simp [ne_of_gt hm_rpos]
    have hfinal := hiter m
    rw [hms] at hfinal
    exact hfinal

end GlobalExtension

/-! ### Section 4: Main theorem for nontrivial and trivial Hilbert spaces -/

private lemma main_nontrivial
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hgrp : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (hcont : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η) :
    ∃ U : ℝ → H →L[ℂ] H,
      (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ s t : ℝ, U (s + t) = U s * U t) ∧
      (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
      ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
  have hne₀ : (‖e₀‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 he₀
  let e : H := (((‖e₀‖ : ℝ) : ℂ)⁻¹) • e₀
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg e₀),
      inv_mul_cancel₀ hne₀]
  let P : H →L[ℂ] H := rankOne e e
  let w : ℝ → H := fun t => σ t P e
  let g : ℝ → ℂ := fun t => inner ℂ (w t) e
  have hnorm_sq : ∀ t, ‖w t‖ ^ 2 = (g t).re := by
    intro t
    have h1 : inner ℂ (w t) (w t) = g t := by
      change inner ℂ (σ t P e) (σ t P e) = inner ℂ (σ t P e) e
      have h2 : inner ℂ (σ t P e) (σ t P e) = inner ℂ ((star (σ t P) * σ t P) e) e := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        rfl
      rw [h2, ← starAlgEquiv_map_star (σ t), ← map_mul (σ t), star_rankOne, rankOne_proj_mul e he]
    have h2 := congrArg Complex.re h1
    rw [re_inner_self] at h2
    exact h2
  have hnorm_eq : ∀ t, ‖w t‖ = Real.sqrt (g t).re := by
    intro t
    rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
  have hg_cont : Continuous g := hcont P e e
  have hre_cont : Continuous (fun t => (g t).re) := Complex.continuous_re.comp hg_cont
  have hnorm_cont : Continuous (fun t => ‖w t‖) := by
    have : (fun t => ‖w t‖) = (fun t => Real.sqrt (g t).re) := funext hnorm_eq
    rw [this]; exact Real.continuous_sqrt.comp hre_cont
  have hg0 : (g 0).re = 1 := by
    dsimp only [g, w, P]
    rw [sigma_zero σ hgrp, rankOne_apply, inner_self_one he, one_smul, inner_self_one he,
      Complex.one_re]
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → (1 : ℝ) / 2 < (g t).re := by
    have hca := Metric.continuousAt_iff.1 (hre_cont.continuousAt (x := (0 : ℝ))) ((1 : ℝ) / 2) (by norm_num)
    rcases hca with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := h (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq, hg0, abs_lt] at h1
    linarith
  rcases hδ_ex with ⟨δ, hδ, hδ_re⟩
  have hnw_pos : ∀ t, |t| < δ → 0 < ‖w t‖ := by
    intro t ht
    rw [hnorm_eq t]
    exact Real.sqrt_pos.2 (by linarith [hδ_re t ht])
  let f : ℝ → H := fun t => (((‖w t‖ : ℝ) : ℂ)⁻¹) • w t
  have hf_norm : ∀ t, |t| < δ → ‖f t‖ = 1 := by
    intro t ht
    have hp := ne_of_gt (hnw_pos t ht)
    dsimp only [f]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hp]
  have hf_fix : ∀ t, |t| < δ → σ t P (f t) = f t := by
    intro t _
    dsimp only [f, w]
    rw [map_smul]
    congr 1
    change (σ t P * σ t P) e = σ t P e
    rw [← map_mul (σ t), rankOne_proj_mul e he]
  let V : ℝ → H →L[ℂ] H := fun t =>
    if h : |t| < δ then implOp (σ t) e (f t) (hf_norm t h) (hf_fix t h) else 1
  have hV_unit : ∀ t, |t| < δ → V t ∈ unitary (H →L[ℂ] H) := by
    intro t ht
    simp only [V, dif_pos ht]
    exact implOp_mem_unitary (σ t) e (f t) (hf_norm t ht) (hf_fix t ht)
  have hV_impl : ∀ t, |t| < δ → ∀ A, σ t A = V t * A * star (V t) := by
    intro t ht A
    simp only [V, dif_pos ht]
    exact implOp_implements (σ t) e (f t) (hf_norm t ht) (hf_fix t ht) A
  have hV_apply : ∀ t, |t| < δ → ∀ x, V t x = σ t (rankOne x e) (f t) := by
    intro t ht x
    simp only [V, dif_pos ht]
    rfl
  have hV0 : V 0 = 1 := by
    have h0 : |(0 : ℝ)| < δ := by simpa using hδ
    have hw0 : w 0 = e := by
      dsimp only [w, P]
      rw [sigma_zero σ hgrp, rankOne_apply, inner_self_one he, one_smul]
    have hf0 : f 0 = e := by
      dsimp only [f]; rw [hw0, he]; simp
    ext x
    rw [hV_apply 0 h0 x, hf0, sigma_zero σ hgrp, rankOne_apply, inner_self_one he, one_smul]
    rfl
  have hV_weak : ∀ x y : H, ∀ t₀ : ℝ, |t₀| < δ →
      ContinuousAt (fun t => inner ℂ (V t x) y) t₀ := by
    intro x y t₀ ht₀
    have hform : ∀ t, |t| < δ →
        inner ℂ (V t x) y = (((‖w t‖ : ℝ) : ℂ)⁻¹) * inner ℂ (σ t (rankOne x e) e) y := by
      intro t ht
      rw [hV_apply t ht x]
      dsimp only [f, w]
      rw [map_smul, inner_smul_left]
      have hmul : σ t (rankOne x e) (σ t P e) = σ t (rankOne x e) e := by
        change (σ t (rankOne x e) * σ t P) e = σ t (rankOne x e) e
        rw [← map_mul (σ t), rankOne_mul_proj x e he]
      rw [hmul]
      simp
    have hopen : Ioo (-δ) δ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds (abs_lt.1 ht₀)
    have heq : (fun t => inner ℂ (V t x) y) =ᶠ[𝓝 t₀]
        (fun t => (((‖w t‖ : ℝ) : ℂ)⁻¹) * inner ℂ (σ t (rankOne x e) e) y) := by
      filter_upwards [hopen] with t ht
      exact hform t (abs_lt.2 ht)
    have hca_inv : ContinuousAt (fun t => (((‖w t‖ : ℝ) : ℂ)⁻¹)) t₀ := by
      have h1 : ContinuousAt (fun t => ((‖w t‖ : ℝ) : ℂ)) t₀ :=
        (Complex.continuous_ofReal.comp hnorm_cont).continuousAt
      have hne : ((‖w t₀‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (hnw_pos t₀ ht₀)
      exact h1.inv₀ hne
    exact (hca_inv.mul (hcont (rankOne x e) e y).continuousAt).congr heq.symm
  have hV_strong : ∀ x : H, ∀ t₀ : ℝ, |t₀| < δ → ContinuousAt (fun t => V t x) t₀ := by
    intro x t₀ ht₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hopen : Ioo (-δ) δ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds (abs_lt.1 ht₀)
    have hsq_eq : (fun t => ‖V t x - V t₀ x‖ ^ 2) =ᶠ[𝓝 t₀]
        (fun t => 2 * ‖x‖ ^ 2 - 2 * (inner ℂ (V t x) (V t₀ x)).re) := by
      filter_upwards [hopen] with t ht
      have h1 := norm_sub_sq (𝕜 := ℂ) (V t x) (V t₀ x)
      rw [RCLike.re_eq_complex_re, unitary_norm_apply (hV_unit t (abs_lt.2 ht)),
        unitary_norm_apply (hV_unit t₀ ht₀)] at h1
      linarith
    have hca_rhs : ContinuousAt (fun t => 2 * ‖x‖ ^ 2 - 2 * (inner ℂ (V t x) (V t₀ x)).re) t₀ :=
      continuousAt_const.sub (continuousAt_const.mul
        (Complex.continuous_re.continuousAt.comp (hV_weak x (V t₀ x) t₀ ht₀)))
    have hval0 : 2 * ‖x‖ ^ 2 - 2 * (inner ℂ (V t₀ x) (V t₀ x)).re = 0 := by
      rw [re_inner_self, unitary_norm_apply (hV_unit t₀ ht₀)]
      ring
    have htend_sq : Tendsto (fun t => ‖V t x - V t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
      have h := hca_rhs.tendsto
      rw [hval0] at h
      exact h.congr' hsq_eq.symm
    have htend_sqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at htend_sqrt
    refine htend_sqrt.congr fun t => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  -- Local 2-cocycle c(r, s)
  let c : ℝ → ℝ → ℂ := fun r s => inner ℂ (V (r + s) e) (V r (V s e))
  have hc_mul : ∀ r s, |r| < δ / 2 → |s| < δ / 2 → V r * V s = c r s • V (r + s) := by
    intro r s hr hs
    have hr' : |r| < δ := by linarith
    have hs' : |s| < δ := by linarith
    have hrs' : |r + s| < δ := by linarith [abs_add_le r s]
    have hur := hV_unit r hr'
    have hus := hV_unit s hs'
    have hurs := hV_unit (r + s) hrs'
    let W : H →L[ℂ] H := star (V (r + s)) * (V r * V s)
    have hcomm : ∀ A : H →L[ℂ] H, W * A = A * W := by
      intro A
      have h1 : σ (r + s) A = V (r + s) * A * star (V (r + s)) := hV_impl (r + s) hrs' A
      have h2 : σ (r + s) A = (V r * V s) * A * (star (V s) * star (V r)) := by
        rw [hgrp r s A, hV_impl s hs' A, hV_impl r hr']
        simp only [mul_assoc]
      have h3 : V (r + s) * A * star (V (r + s)) = (V r * V s) * A * (star (V s) * star (V r)) :=
        h1.symm.trans h2
      have h4 : star (V (r + s)) * (V (r + s) * A * star (V (r + s))) * (V r * V s) =
          star (V (r + s)) * ((V r * V s) * A * (star (V s) * star (V r))) * (V r * V s) := by
        rw [h3]
      have hl : star (V (r + s)) * (V (r + s) * A * star (V (r + s))) * (V r * V s) = A * W := by
        dsimp only [W]
        calc
          star (V (r + s)) * (V (r + s) * A * star (V (r + s))) * (V r * V s)
              = (star (V (r + s)) * V (r + s)) * A * (star (V (r + s)) * (V r * V s)) := by
                  simp only [mul_assoc]
          _ = A * (star (V (r + s)) * (V r * V s)) := by rw [hurs.1, one_mul]
      have hright : star (V (r + s)) * ((V r * V s) * A * (star (V s) * star (V r))) * (V r * V s) =
          W * A := by
        dsimp only [W]
        calc
          star (V (r + s)) * ((V r * V s) * A * (star (V s) * star (V r))) * (V r * V s)
              = star (V (r + s)) * (V r * V s) * A * (star (V s) * (star (V r) * V r) * V s) := by
                  simp only [mul_assoc]
          _ = star (V (r + s)) * (V r * V s) * A * (star (V s) * V s) := by
                rw [hur.1, mul_one]
          _ = star (V (r + s)) * (V r * V s) * A := by rw [hus.1, mul_one]
      rw [hl, hright] at h4
      exact h4.symm
    have hW_eq : W = c r s • (1 : H →L[ℂ] H) := by
      have hsc := comm_all_eq_scalar e he W hcomm
      have hinner : inner ℂ e (W e) = c r s := by
        dsimp only [W, c]
        change inner ℂ e (star (V (r + s)) (V r (V s e))) = inner ℂ (V (r + s) e) (V r (V s e))
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hinner] at hsc
      exact hsc
    calc
      V r * V s = (V (r + s) * star (V (r + s))) * (V r * V s) := by rw [hurs.2, one_mul]
      _ = V (r + s) * W := by dsimp only [W]; simp only [mul_assoc]
      _ = V (r + s) * (c r s • (1 : H →L[ℂ] H)) := by rw [hW_eq]
      _ = c r s • V (r + s) := by rw [mul_smul_comm, mul_one]
  have hc_norm : ∀ r s, |r| < δ / 2 → |s| < δ / 2 → ‖c r s‖ = 1 := by
    intro r s hr hs
    have hr' : |r| < δ := by linarith
    have hs' : |s| < δ := by linarith
    have hrs' : |r + s| < δ := by linarith [abs_add_le r s]
    have h1 := congrArg (fun T : H →L[ℂ] H => ‖T e‖) (hc_mul r s hr hs)
    change ‖V r (V s e)‖ = ‖c r s • V (r + s) e‖ at h1
    rw [norm_smul, unitary_norm_apply (hV_unit r hr'), unitary_norm_apply (hV_unit s hs'),
      unitary_norm_apply (hV_unit (r + s) hrs'), he, mul_one] at h1
    exact h1.symm
  have hc00 : c 0 0 = 1 := by
    dsimp only [c]
    rw [add_zero, hV0]
    change inner ℂ e e = 1
    exact inner_self_one he
  have hc_cont : ∀ r₀ s₀, |r₀| < δ / 2 → |s₀| < δ / 2 →
      ContinuousAt (fun p : ℝ × ℝ => c p.1 p.2) (r₀, s₀) := by
    intro r₀ s₀ hr₀ hs₀
    have hr₀' : |r₀| < δ := by linarith
    have hs₀' : |s₀| < δ := by linarith
    have hrs₀' : |r₀ + s₀| < δ := by linarith [abs_add_le r₀ s₀]
    have hcomp1 : ContinuousAt (fun p : ℝ × ℝ => V (p.1 + p.2) e) (r₀, s₀) :=
      ContinuousAt.comp (g := fun t => V t e) (f := fun p : ℝ × ℝ => p.1 + p.2)
        (hV_strong e (r₀ + s₀) hrs₀') continuous_add.continuousAt
    have hcomp2 : ContinuousAt (fun p : ℝ × ℝ => V p.1 (V p.2 e)) (r₀, s₀) := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hr_ca := Metric.continuousAt_iff.1 (hV_strong (V s₀ e) r₀ hr₀') (ε / 2) (half_pos hε)
      have hs_ca := Metric.continuousAt_iff.1 (hV_strong e s₀ hs₀') (ε / 2) (half_pos hε)
      rcases hr_ca with ⟨δ₁, hδ₁, Hr⟩
      rcases hs_ca with ⟨δ₂, hδ₂, Hs⟩
      refine ⟨min (min δ₁ δ₂) (δ - |r₀|), lt_min (lt_min hδ₁ hδ₂) (by linarith), ?_⟩
      intro p hp
      have hp1 : dist p.1 r₀ < δ₁ :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hp2 : dist p.2 s₀ < δ₂ :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (le_trans (min_le_left _ _) (min_le_right _ _)))
      have hp1_bd : |p.1| < δ := by
        have hdist : |p.1 - r₀| < δ - |r₀| := by
          have := lt_of_le_of_lt (le_max_left (dist p.1 r₀) (dist p.2 s₀))
            (lt_of_lt_of_le hp (min_le_right _ _))
          simpa [Real.dist_eq] using this
        calc |p.1| = |(p.1 - r₀) + r₀| := by ring_nf
          _ ≤ |p.1 - r₀| + |r₀| := abs_add_le _ _
          _ < δ := by linarith
      have h1 := Hr hp1
      have h2 := Hs hp2
      rw [dist_eq_norm] at h1 h2 ⊢
      calc
        ‖V p.1 (V p.2 e) - V r₀ (V s₀ e)‖
            = ‖V p.1 (V p.2 e - V s₀ e) + (V p.1 (V s₀ e) - V r₀ (V s₀ e))‖ := by
                rw [map_sub]; abel_nf
        _ ≤ ‖V p.1 (V p.2 e - V s₀ e)‖ + ‖V p.1 (V s₀ e) - V r₀ (V s₀ e)‖ :=
              norm_add_le _ _
        _ = ‖V p.2 e - V s₀ e‖ + ‖V p.1 (V s₀ e) - V r₀ (V s₀ e)‖ := by
              rw [unitary_norm_apply (hV_unit p.1 hp1_bd)]
        _ < ε / 2 + ε / 2 := add_lt_add h2 h1
        _ = ε := add_halves ε
    exact ContinuousAt.comp (g := fun q : H × H => inner ℂ q.1 q.2)
      (f := fun p : ℝ × ℝ => (V (p.1 + p.2) e, V p.1 (V p.2 e)))
      continuous_inner.continuousAt (hcomp1.prodMk hcomp2)
  -- Shrink to a neighborhood [-3η, 3η]² where Re(c(r, s)) > 1/2
  have hη_ex : ∃ η : ℝ, 0 < η ∧ 8 * η < δ ∧
      ∀ r s, |r| ≤ 3 * η → |s| ≤ 3 * η → (1 : ℝ) / 2 < (c r s).re := by
    have hre_c : ContinuousAt (fun p : ℝ × ℝ => (c p.1 p.2).re) (0, 0) :=
      ContinuousAt.comp (g := Complex.re) (f := fun p : ℝ × ℝ => c p.1 p.2)
        Complex.continuous_re.continuousAt (hc_cont 0 0 (by linarith) (by linarith))
    rcases Metric.continuousAt_iff.1 hre_c ((1 : ℝ) / 2) (by norm_num) with ⟨γ, hγ, Hγ⟩
    let η : ℝ := min (δ / 16) (γ / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    refine ⟨η, hη_pos, by linarith [min_le_left (δ / 16) (γ / 4)], ?_⟩
    intro r s hr hs
    have hdist : dist (r, s) ((0 : ℝ), (0 : ℝ)) < γ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hηγ : η ≤ γ / 4 := min_le_right _ _
      simp only [Real.dist_eq, sub_zero]
      exact ⟨by linarith, by linarith⟩
    have h1 := Hγ hdist
    rw [Real.dist_eq, hc00, Complex.one_re, abs_lt] at h1
    linarith
  rcases hη_ex with ⟨η, hη, hηδ, hη_re⟩
  let φ : ℝ → ℝ → ℝ := fun r s => (c r s).arg
  have hφ_exp : ∀ r s, |r| ≤ 3 * η → |s| ≤ 3 * η →
      Complex.exp ((φ r s : ℂ) * Complex.I) = c r s := by
    intro r s hr hs
    have hn := hc_norm r s (by linarith) (by linarith)
    have h := Complex.norm_mul_exp_arg_mul_I (c r s)
    rw [hn, Complex.ofReal_one, one_mul] at h
    exact h
  have hφ_lt : ∀ r s, |r| ≤ 3 * η → |s| ≤ 3 * η → |φ r s| < Real.pi / 3 := by
    intro r s hr hs
    exact arg_abs_lt_pi_div_three (hc_norm r s (by linarith) (by linarith)) (hη_re r s hr hs)
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2)
      (Icc (-(3 * η)) (3 * η) ×ˢ Icc (-(3 * η)) (3 * η)) := by
    intro p hp
    have hr : |p.1| ≤ 3 * η := abs_le.2 hp.1
    have hs : |p.2| ≤ 3 * η := abs_le.2 hp.2
    have hslit : c p.1 p.2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hη_re p.1 p.2 hr hs]))
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun q : ℝ × ℝ => c q.1 q.2)
      (Complex.continuousAt_arg hslit)
      (hc_cont p.1 p.2 (by linarith) (by linarith))).continuousWithinAt
  have hφ_coc : ∀ r s t, |r| ≤ 2 * η → |s| ≤ 2 * η → |t| ≤ 2 * η →
      |r + s| ≤ 3 * η → |s + t| ≤ 3 * η →
      φ r s + φ (r + s) t = φ r (s + t) + φ s t := by
    intro r s t hr hs ht hrs hst
    have hmul_eq : (c r s * c (r + s) t) • V (r + s + t) =
        (c r (s + t) * c s t) • V (r + s + t) := by
      have h1 : (V r * V s) * V t = (c r s * c (r + s) t) • V (r + s + t) := by
        rw [hc_mul r s (by linarith) (by linarith), smul_mul_assoc,
          hc_mul (r + s) t (by linarith) (by linarith), smul_smul]
      have h2 : V r * (V s * V t) = (c r (s + t) * c s t) • V (r + s + t) := by
        rw [hc_mul s t (by linarith) (by linarith), mul_smul_comm,
          hc_mul r (s + t) (by linarith) (by linarith), smul_smul, mul_comm, add_assoc]
      rw [← h1, ← h2, mul_assoc]
    have hne : V (r + s + t) e ≠ 0 := by
      have hrst : |r + s + t| < δ := by
        calc |r + s + t| ≤ |r + s| + |t| := abs_add_le _ _
          _ ≤ 3 * η + 2 * η := add_le_add hrs ht
          _ < δ := by linarith
      intro h0
      have h := unitary_norm_apply (hV_unit (r + s + t) hrst) e
      rw [h0, norm_zero, he] at h
      norm_num at h
    have hc_eq : c r s * c (r + s) t = c r (s + t) * c s t := by
      have h := congrArg (fun T : H →L[ℂ] H => T e) hmul_eq
      change (c r s * c (r + s) t) • V (r + s + t) e = (c r (s + t) * c s t) • V (r + s + t) e at h
      have hsub : (c r s * c (r + s) t - c r (s + t) * c s t) • V (r + s + t) e = 0 := by
        rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.1 hsub with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact False.elim (hne h0)
    have hexp_eq : Complex.exp (((φ r s + φ (r + s) t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ r (s + t) + φ s t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
        hφ_exp r s (by linarith) (by linarith),
        hφ_exp (r + s) t hrs (by linarith),
        hφ_exp r (s + t) (by linarith) hst,
        hφ_exp s t (by linarith) (by linarith)]
      exact hc_eq
    exact cocycle_real_eq
      (hφ_lt r s (by linarith) (by linarith))
      (hφ_lt (r + s) t hrs (by linarith))
      (hφ_lt r (s + t) (by linarith) hst)
      (hφ_lt s t (by linarith) (by linarith))
      hexp_eq
  obtain ⟨θ, hθ_cont, hθ_coc⟩ := cocycle_integral_trivialize hη hφ_cont
    (fun r s hr hs => le_of_lt (lt_trans (hφ_lt r s hr hs) (by linarith [Real.pi_pos])))
    hφ_coc
  let ρ : ℝ := η / 2
  have hρ_def : ρ = η / 2 := rfl
  have hρ : 0 < ρ := half_pos hη
  let U_loc : ℝ → H →L[ℂ] H := fun t => Complex.exp ((-(θ t) : ℂ) * Complex.I) • V t
  have hUloc_unit : ∀ t, |t| ≤ ρ → U_loc t ∈ unitary (H →L[ℂ] H) := by
    intro t ht
    have ht' : |t| < δ := by linarith
    simpa only [U_loc, Complex.ofReal_neg] using unitary_smul_exp_I (hV_unit t ht') (-θ t)
  have hUloc_mul : ∀ r s, |r| ≤ ρ → |s| ≤ ρ → U_loc (r + s) = U_loc r * U_loc s := by
    intro r s hr hs
    have hr3 : |r| ≤ 3 * η := by linarith
    have hs3 : |s| ≤ 3 * η := by linarith
    dsimp only [U_loc]
    rw [smul_mul_smul_comm, hc_mul r s (by linarith) (by linarith), smul_smul,
      ← hφ_exp r s hr3 hs3, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hc := hθ_coc r s (by linarith) (by linarith)
    have hc' : (-(θ (r + s) : ℂ)) = -(θ r : ℂ) + -(θ s : ℂ) + (φ r s : ℂ) := by
      have : -θ (r + s) = -θ r + -θ s + φ r s := by linarith
      exact_mod_cast this
    rw [hc']
    ring
  have hUloc_cont : ∀ ξ : H, ContinuousOn (fun t => U_loc t ξ) (Icc (-ρ) ρ) := by
    intro ξ
    have h1 : ContinuousOn (fun t => Complex.exp ((-(θ t) : ℂ) * Complex.I)) (Icc (-ρ) ρ) := by
      have hθ_sub : ContinuousOn θ (Icc (-ρ) ρ) :=
        hθ_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact Complex.continuous_exp.comp_continuousOn
        (((Complex.continuous_ofReal.comp_continuousOn hθ_sub).neg).mul continuousOn_const)
    have h2 : ContinuousOn (fun t => V t ξ) (Icc (-ρ) ρ) := by
      intro t ht
      have ht' : |t| < δ := by
        have := abs_le.2 ht; linarith
      exact (hV_strong ξ t ht').continuousWithinAt
    exact h1.smul h2
  have hUloc_impl : ∀ t, |t| ≤ ρ → ∀ A, σ t A = U_loc t * A * star (U_loc t) := by
    intro t ht A
    have ht' : |t| < δ := by linarith
    dsimp only [U_loc]
    have hcancel : star (Complex.exp ((-(θ t) : ℂ) * Complex.I)) *
        Complex.exp ((-(θ t) : ℂ) * Complex.I) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
      rw [← Complex.exp_add]
      simp
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hcancel, one_smul]
    exact hV_impl t ht' A
  exact extend_local_unitary σ hgrp hρ U_loc hUloc_unit hUloc_mul hUloc_cont hUloc_impl

end MO466328

theorem OMA.solution : type_of% @OMA.S_mo_466328.main := by
  intro H _ _ _ σ hgrp hcont
  by_cases hsub : Subsingleton H
  · refine ⟨fun _ => 1, fun _ => ⟨by simp, by simp⟩, fun _ _ => (mul_one 1).symm,
      fun _ => continuous_const, fun t A => Subsingleton.elim _ _⟩
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    exact MO466328.main_nontrivial H σ hgrp hcont
