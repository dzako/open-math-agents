import OMAStatements.S_mo_21598

/-!
# Proof of MathOverflow 21598: The horn torus as a quotient of the ordinary torus

We construct a continuous bijection from `Quotient OMA.S_mo_21598.collapse` onto
`OMA.S_mo_21598.Horn` induced by
`(u, v) ↦ (((1 + u.1.re : ℝ) : ℂ) * v.1, u.1.im)`,
and promote it to a homeomorphism using compactness of `UnitCircle × UnitCircle`
and Hausdorffness of `Horn ⊆ ℂ × ℝ`.
-/

namespace OMA.S_mo_21598_proof

open OMA.S_mo_21598

private lemma one_add_re_nonneg (u : UnitCircle) : 0 ≤ 1 + u.1.re := by
  have hre : -1 ≤ u.1.re := by
    have h := Complex.abs_re_le_norm u.1
    rw [u.2] at h
    exact neg_le_of_abs_le h
  linarith

private lemma norm_one_add_re_mul (u v : UnitCircle) :
    ‖((1 + u.1.re : ℝ) : ℂ) * v.1‖ = 1 + u.1.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_add_re_nonneg u), v.2, mul_one]

private def mapFun (p : UnitCircle × UnitCircle) : Horn :=
  ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), by
    rw [norm_one_add_re_mul p.1 p.2]
    ring_nf
    have hnsq : p.1.1.re ^ 2 + p.1.1.im ^ 2 = 1 := by
      have h1 : Complex.normSq p.1.1 = p.1.1.re * p.1.1.re + p.1.1.im * p.1.1.im :=
        Complex.normSq_apply p.1.1
      have h2 : Complex.normSq p.1.1 = ‖p.1.1‖ ^ 2 := Complex.normSq_eq_norm_sq p.1.1
      rw [p.1.2, one_pow] at h2
      linarith [h1, h2]
    linarith⟩

private lemma mapFun_continuous : Continuous mapFun := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ ?_
  · refine (Complex.continuous_ofReal.comp
      (continuous_const.add (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_fst)))).mul
      (continuous_subtype_val.comp continuous_snd)
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)

private lemma mapFun_respects (p q : UnitCircle × UnitCircle) (h : collapse.r p q) :
    mapFun p = mapFun q := by
  rcases h with ⟨h1, hre | h2⟩
  · apply Subtype.ext
    apply Prod.ext
    · have hqre : q.1.1.re = -1 := by rw [← h1]; exact hre
      simp [mapFun, hre, hqre]
    · simp [mapFun, h1]
  · have hpq : p = q := Prod.ext h1 h2
    rw [hpq]

private noncomputable def qMap : Quotient collapse → Horn :=
  Quotient.lift mapFun mapFun_respects

private lemma qMap_continuous : Continuous qMap :=
  mapFun_continuous.quotient_lift mapFun_respects

private lemma qMap_injective : Function.Injective qMap := by
  intro x y hxy
  induction x using Quotient.ind with
  | _ p =>
    induction y using Quotient.ind with
    | _ q =>
      change mapFun p = mapFun q at hxy
      have hpair : (((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im) =
          (((1 + q.1.1.re : ℝ) : ℂ) * q.2.1, q.1.1.im) := congrArg Subtype.val hxy
      have hw : ((1 + p.1.1.re : ℝ) : ℂ) * p.2.1 = ((1 + q.1.1.re : ℝ) : ℂ) * q.2.1 :=
        congrArg Prod.fst hpair
      have him : p.1.1.im = q.1.1.im := congrArg Prod.snd hpair
      have hnorm : ‖((1 + p.1.1.re : ℝ) : ℂ) * p.2.1‖ = ‖((1 + q.1.1.re : ℝ) : ℂ) * q.2.1‖ :=
        congrArg norm hw
      rw [norm_one_add_re_mul p.1 p.2, norm_one_add_re_mul q.1 q.2] at hnorm
      have hre : p.1.1.re = q.1.1.re := by linarith
      have hp1 : p.1 = q.1 := Subtype.ext (Complex.ext hre him)
      by_cases hneg : p.1.1.re = -1
      · exact Quotient.sound ⟨hp1, Or.inl hneg⟩
      · have hne : ((1 + p.1.1.re : ℝ) : ℂ) ≠ 0 := by
          intro hz
          have hr : (1 + p.1.1.re : ℝ) = 0 := Complex.ofReal_eq_zero.mp hz
          exact hneg (by linarith)
        rw [← hre] at hw
        have hv : p.2.1 = q.2.1 := mul_left_cancel₀ hne hw
        exact Quotient.sound ⟨hp1, Or.inr (Subtype.ext hv)⟩

private lemma qMap_surjective : Function.Surjective qMap := by
  rintro ⟨⟨w, t⟩, ht⟩
  dsimp only at ht
  have hu0_norm : ‖(⟨‖w‖ - 1, t⟩ : ℂ)‖ = 1 := by
    have hnsq : Complex.normSq (⟨‖w‖ - 1, t⟩ : ℂ) = 1 := by
      rw [Complex.normSq_apply]
      dsimp
      nlinarith [ht]
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [norm_nonneg (⟨‖w‖ - 1, t⟩ : ℂ), hnsq]
  let u : UnitCircle := ⟨⟨‖w‖ - 1, t⟩, hu0_norm⟩
  by_cases hw : w = 0
  · let v : UnitCircle := ⟨1, norm_one⟩
    refine ⟨Quotient.mk collapse (u, v), Subtype.ext (Prod.ext ?_ rfl)⟩
    have hu1 : (1 + u.1.re : ℝ) = 0 := by
      dsimp [u]
      rw [hw, norm_zero]
      ring
    change ((1 + u.1.re : ℝ) : ℂ) * v.1 = w
    rw [hu1, hw]
    simp
  · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hv_norm : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self hnw
    let v : UnitCircle := ⟨w / (‖w‖ : ℂ), hv_norm⟩
    refine ⟨Quotient.mk collapse (u, v), Subtype.ext (Prod.ext ?_ rfl)⟩
    have hu1 : (1 + u.1.re : ℝ) = ‖w‖ := by
      dsimp [u]
      ring
    change ((1 + u.1.re : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
    rw [hu1]
    exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hnw)

private lemma compactSpace_unitCircle : CompactSpace UnitCircle := by
  have hset : ({z : ℂ | ‖z‖ = 1} : Set ℂ) = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp
  have hc : IsCompact ({z : ℂ | ‖z‖ = 1} : Set ℂ) := by
    rw [hset]
    exact isCompact_sphere (0 : ℂ) 1
  exact isCompact_iff_compactSpace.mp hc

private noncomputable def hornHomeo : Quotient collapse ≃ₜ Horn := by
  letI : CompactSpace UnitCircle := compactSpace_unitCircle
  let e : Quotient collapse ≃ Horn := Equiv.ofBijective qMap ⟨qMap_injective, qMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) qMap_continuous

end OMA.S_mo_21598_proof

open OMA.S_mo_21598_proof in
theorem OMA.solution : type_of% @OMA.S_mo_21598.main := ⟨hornHomeo⟩
