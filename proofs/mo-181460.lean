import OMAStatements.S_mo_181460

open OMA.S_mo_181460

namespace OMA.P_mo_181460

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

private noncomputable def sobolevExp (n : ℕ) : ℝ :=
  if n ≤ 1 then 4 else (2 * (n : ℝ)) / ((n : ℝ) - 1)

private lemma two_lt_sobolevExp (n : ℕ) : 2 < sobolevExp n := by
  unfold sobolevExp
  split_ifs with h
  · norm_num
  · have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    rw [lt_div_iff₀ (by linarith)]
    linarith

private lemma sobolevExp_le_four (n : ℕ) : sobolevExp n ≤ 4 := by
  unfold sobolevExp
  split_ifs with h
  · norm_num
  · have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    rw [div_le_iff₀ (by linarith)]
    linarith

private lemma phi_sq_le_line_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (x : Fin n → ℝ) (i : Fin n) :
    ‖φ (WithLp.toLp 2 x)‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ t : ℝ, 2 * ‖φ (WithLp.toLp 2 (Function.update x i t))‖ₑ *
        ‖gradient φ (WithLp.toLp 2 (Function.update x i t))‖ₑ := by
  have hbdd : Bornology.IsBounded (tsupport φ) := hsupp.isCompact.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set a : ℝ := min (x i) (-max R 0) - 1
  have ha_lt : a < x i := by
    have : min (x i) (-max R 0) ≤ x i := min_le_left _ _
    linarith
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => WithLp.toLp 2 (Function.update x i t)
  have hγ_eq : ∀ t : ℝ, γ t = WithLp.toLp 2 (Function.update x i 0) + t • EuclideanSpace.single i (1 : ℝ) := by
    intro t
    ext j
    by_cases hij : j = i
    · subst hij
      simp [γ, EuclideanSpace.single_apply]
    · simp [γ, Function.update_of_ne hij, EuclideanSpace.single_apply, hij]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => WithLp.toLp 2 (Function.update x i 0) + s • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
      ((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add _
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => (φ (γ s)) ^ 2)
      (2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))) t := by
    intro t
    have h1 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (EuclideanSpace.single i (1 : ℝ))) t :=
      (hφ_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : fderiv ℝ φ (γ t) (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ)) := by
      change _ = inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ φ (γ t))) (EuclideanSpace.single i (1 : ℝ))
      rw [InnerProductSpace.toDual_symm_apply]
    rw [h2] at h1
    have h3 := h1.mul h1
    have hfun : (fun s => (φ (γ s)) ^ 2) = fun s => φ (γ s) * φ (γ s) := by
      funext s
      ring
    have hd : 2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ)) * φ (γ t) +
          φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ)) := by
      ring
    rw [hfun, hd]
    exact h3
  have hφ_a : φ (γ a) = 0 := by
    by_contra hne
    have hmem : γ a ∈ tsupport φ := subset_tsupport φ hne
    have hball : γ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord : |a| ≤ ‖γ a‖ := by
      simpa [γ, Real.norm_eq_abs] using PiLp.norm_apply_le (γ a) i
    have ha_neg : a < -max R 0 := by
      have : min (x i) (-max R 0) ≤ -max R 0 := min_le_right _ _
      linarith
    have hRle : R ≤ max R 0 := le_max_left _ _
    have : R < |a| := by
      rw [abs_of_neg (by linarith [le_max_right R 0])]
      linarith
    linarith
  have hcont_deriv : Continuous (fun t => 2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))) := by
    have hγ_cont : Continuous γ := by
      rw [show γ = fun t => WithLp.toLp 2 (Function.update x i 0) + t • EuclideanSpace.single i (1 : ℝ) from funext hγ_eq]
      fun_prop
    have hgrad_cont : Continuous (gradient φ) := by
      change Continuous (fun y => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ y))
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hφ.continuous_fderiv (by simp))
    exact (continuous_const.mul (hφ.continuous.comp hγ_cont)).mul
      ((hgrad_cont.comp hγ_cont).inner continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hcomp_deriv t) (hcont_deriv.intervalIntegrable a (x i))
  have hγ_xi : γ (x i) = WithLp.toLp 2 x := by
    simp [γ]
  rw [hγ_xi, hφ_a, zero_pow two_ne_zero, sub_zero] at hftc
  have hnorm_le : ‖(φ (WithLp.toLp 2 x)) ^ 2‖ ≤
      ∫ t in a..(x i), ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm ha_lt.le
  have hpoint : ∀ t : ℝ,
      ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ₑ ≤
      2 * ‖φ (γ t)‖ₑ * ‖gradient φ (γ t)‖ₑ := by
    intro t
    have hcs : ‖inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ ≤
        ‖gradient φ (γ t)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      norm_inner_le_norm _ _
    have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.norm_single]
    rw [hsingle, mul_one] at hcs
    have hreal : ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ ≤
        2 * ‖φ (γ t)‖ * ‖gradient φ (γ t)‖ := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    calc
      ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ₑ
        ≤ ENNReal.ofReal (2 * ‖φ (γ t)‖ * ‖gradient φ (γ t)‖) := by
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ‖φ (γ t)‖ₑ * ‖gradient φ (γ t)‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ENNReal.ofReal_ofNat]
  have hsq : ‖φ (WithLp.toLp 2 x)‖ₑ ^ (2 : ℝ) = ‖(φ (WithLp.toLp 2 x)) ^ 2‖ₑ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, enorm_pow]
  rw [hsq]
  calc
    ‖(φ (WithLp.toLp 2 x)) ^ 2‖ₑ
      ≤ ENNReal.ofReal (∫ t in a..(x i),
          ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖) := by
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal hnorm_le
    _ = ∫⁻ t in Set.Ioc a (x i),
          ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ₑ := by
        rw [intervalIntegral.integral_of_le ha_lt.le]
        rw [ofReal_integral_eq_lintegral_ofReal
          ((hcont_deriv.norm.intervalIntegrable a (x i)).1)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        simp_rw [ofReal_norm_eq_enorm]
    _ ≤ ∫⁻ t : ℝ, ‖2 * φ (γ t) * inner ℝ (gradient φ (γ t)) (EuclideanSpace.single i (1 : ℝ))‖ₑ :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ t : ℝ, 2 * ‖φ (γ t)‖ₑ * ‖gradient φ (γ t)‖ₑ :=
        lintegral_mono hpoint

private lemma lintegral_enorm_sq_eq_lp_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (u : Lp E 2 μ) :
    ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ = (‖u‖ₑ) ^ (2 : ℝ) := by
  have h1 : ‖u‖ₑ = eLpNorm u 2 μ := by
    rw [← ofReal_norm_eq_enorm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  rw [h1, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

private lemma lintegral_two_mul_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hsupp : tsupport φ ⊆ Ω)
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))
    (v : Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))
    (hu : (u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω] φ)
    (hv : (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω] fun x => gradient φ x) :
    ∫⁻ z : EuclideanSpace ℝ (Fin n), 2 * ‖φ z‖ₑ * ‖gradient φ z‖ₑ
      ≤ 2 * ‖(u, v)‖ₑ ^ (2 : ℝ) := by
  have hrestrict :
      ∫⁻ z : EuclideanSpace ℝ (Fin n), 2 * ‖φ z‖ₑ * ‖gradient φ z‖ₑ
      = ∫⁻ z : EuclideanSpace ℝ (Fin n), 2 * ‖φ z‖ₑ * ‖gradient φ z‖ₑ ∂(volume.restrict Ω) := by
    rw [← lintegral_indicator hΩ.measurableSet]
    congr 1
    ext z
    by_cases hz : z ∈ Ω
    · simp [hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsupp h))
      simp [hz, h0]
  rw [hrestrict]
  have hae : (fun z => 2 * ‖φ z‖ₑ * ‖gradient φ z‖ₑ) =ᵐ[volume.restrict Ω] (fun z => 2 * (‖u z‖ₑ * ‖v z‖ₑ)) := by
    filter_upwards [hu, hv] with z hzu hzv
    have hzv' : v z = gradient φ z := hzv
    rw [← hzu, ← hzv', mul_assoc]
  rw [lintegral_congr_ae hae]
  have hmeas_uv : AEMeasurable (fun z => ‖u z‖ₑ * ‖v z‖ₑ) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable u).enorm.mul (Lp.aestronglyMeasurable v).enorm
  rw [lintegral_const_mul'' 2 hmeas_uv]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two
    (Lp.aestronglyMeasurable u).enorm (Lp.aestronglyMeasurable v).enorm
  rw [lintegral_enorm_sq_eq_lp_norm_sq u, lintegral_enorm_sq_eq_lp_norm_sq v] at hcs
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hcs
  have hu_le : ‖u‖ₑ ≤ ‖(u, v)‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hv_le : ‖v‖ₑ ≤ ‖(u, v)‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  calc
    2 * ∫⁻ z, ‖u z‖ₑ * ‖v z‖ₑ ∂(volume.restrict Ω)
      ≤ 2 * (‖u‖ₑ * ‖v‖ₑ) := mul_le_mul' le_rfl hcs
    _ ≤ 2 * (‖(u, v)‖ₑ * ‖(u, v)‖ₑ) := mul_le_mul' le_rfl (mul_le_mul' hu_le hv_le)
    _ = 2 * ‖(u, v)‖ₑ ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]

set_option maxHeartbeats 800000 in
private lemma sobolev_testPair {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)}
    (hp : p ∈ testPairs Ω) :
    ∫⁻ x, ‖p.1 x‖ₑ ^ (sobolevExp n) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      ≤ (2 * ‖p‖ₑ) ^ (sobolevExp n) := by
  rcases hp with ⟨φ, hφ, hsupp, htsupp, hu, hv⟩
  match n with
  | 0 =>
      let μ : Measure (EuclideanSpace ℝ (Fin 0)) := volume.restrict Ω
      simp only [sobolevExp, Nat.zero_le, ↓reduceIte]
      by_cases hne : Ω.Nonempty
      · have hΩ_univ : Ω = Set.univ := by
          ext x
          simp only [Set.mem_univ, iff_true]
          rcases hne with ⟨y, hy⟩
          rwa [Subsingleton.elim x y]
        have hμ : μ = volume := by simp [μ, hΩ_univ]
        have hvol_univ : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
          rw [volume_euclideanSpace_eq_dirac]
          simp
        have hconst : ∀ x : EuclideanSpace ℝ (Fin 0), p.1 x = p.1 0 := fun x => by
          rw [Subsingleton.elim x 0]
        have h4 : ∫⁻ x, ‖p.1 x‖ₑ ^ (4 : ℝ) ∂μ = ‖p.1 0‖ₑ ^ (4 : ℝ) := by
          simp_rw [hconst, lintegral_const, hμ, hvol_univ, mul_one]
        have h2 : ∫⁻ x, ‖p.1 x‖ₑ ^ (2 : ℝ) ∂μ = ‖p.1 0‖ₑ ^ (2 : ℝ) := by
          simp_rw [hconst, lintegral_const, hμ, hvol_univ, mul_one]
        rw [lintegral_enorm_sq_eq_lp_norm_sq p.1] at h2
        rw [h4, show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.rpow_mul, ← h2, ← ENNReal.rpow_mul]
        have hle : ‖p.1‖ₑ ≤ 2 * ‖p‖ₑ := by
          have h1 : ‖p.1‖ₑ ≤ ‖p‖ₑ := by
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          calc ‖p.1‖ₑ ≤ ‖p‖ₑ := h1
            _ = 1 * ‖p‖ₑ := (one_mul _).symm
            _ ≤ 2 * ‖p‖ₑ := mul_le_mul' one_le_two le_rfl
        exact ENNReal.rpow_le_rpow hle (by norm_num)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [μ, hne]
  | 1 =>
      let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
      simp only [sobolevExp, le_refl, ↓reduceIte]
      have hpoint : ∀ z : EuclideanSpace ℝ (Fin 1), ‖φ z‖ₑ ^ (2 : ℝ) ≤ 2 * ‖p‖ₑ ^ (2 : ℝ) := by
        intro z
        have hline := phi_sq_le_line_integral φ hφ hsupp z.ofLp 0
        have hz : WithLp.toLp 2 z.ofLp = z := rfl
        rw [hz] at hline
        have hfun : ∀ t : ℝ, Function.update z.ofLp 0 t = (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t := by
          intro t
          ext j
          fin_cases j
          simp [MeasurableEquiv.funUnique]
        simp_rw [hfun] at hline
        have hmp1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
        have hmp2 := PiLp.volume_preserving_toLp (Fin 1)
        have hcomp :
            ∫⁻ t : ℝ, 2 * ‖φ (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t))‖ₑ *
              ‖gradient φ (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t))‖ₑ
            = ∫⁻ w : EuclideanSpace ℝ (Fin 1), 2 * ‖φ w‖ₑ * ‖gradient φ w‖ₑ := by
          have e1 := hmp1.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
            (fun y : Fin 1 → ℝ => 2 * ‖φ (WithLp.toLp 2 y)‖ₑ * ‖gradient φ (WithLp.toLp 2 y)‖ₑ)
          have e2 := hmp2.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
            (fun w : EuclideanSpace ℝ (Fin 1) => 2 * ‖φ w‖ₑ * ‖gradient φ w‖ₑ)
          exact e1.trans e2
        rw [hcomp] at hline
        exact hline.trans (lintegral_two_mul_le hΩ φ htsupp p.1 p.2 hu hv)
      have hae : (fun z => ‖p.1 z‖ₑ ^ (4 : ℝ)) =ᵐ[μ] (fun z => ‖φ z‖ₑ ^ (4 : ℝ)) := by
        filter_upwards [hu] with z hzu
        rw [hzu]
      rw [lintegral_congr_ae hae]
      have h4le : ∀ z : EuclideanSpace ℝ (Fin 1),
          ‖φ z‖ₑ ^ (4 : ℝ) ≤ (2 * ‖p‖ₑ ^ (2 : ℝ)) * ‖φ z‖ₑ ^ (2 : ℝ) := by
        intro z
        rw [show (4 : ℝ) = 2 + 2 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        exact mul_le_mul' (hpoint z) le_rfl
      calc
        ∫⁻ z, ‖φ z‖ₑ ^ (4 : ℝ) ∂μ
          ≤ ∫⁻ z, (2 * ‖p‖ₑ ^ (2 : ℝ)) * ‖φ z‖ₑ ^ (2 : ℝ) ∂μ := lintegral_mono h4le
        _ = (2 * ‖p‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [lintegral_const_mul _ (hφ.continuous.enorm.measurable.pow_const _)]
        _ = (2 * ‖p‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ‖p.1 z‖ₑ ^ (2 : ℝ) ∂μ := by
            congr 1
            refine lintegral_congr_ae (hu.symm.mono fun z hz => ?_)
            change ‖φ z‖ₑ ^ (2 : ℝ) = ‖p.1 z‖ₑ ^ (2 : ℝ)
            rw [hz]
        _ = (2 * ‖p‖ₑ ^ (2 : ℝ)) * ‖p.1‖ₑ ^ (2 : ℝ) := by
            rw [lintegral_enorm_sq_eq_lp_norm_sq p.1]
        _ ≤ (2 * ‖p‖ₑ ^ (2 : ℝ)) * ‖p‖ₑ ^ (2 : ℝ) := by
            refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        _ = 2 * ‖p‖ₑ ^ (4 : ℝ) := by
            rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
            norm_num
        _ ≤ (2 : ℝ≥0∞) ^ (4 : ℝ) * ‖p‖ₑ ^ (4 : ℝ) := by
            refine mul_le_mul' ?_ le_rfl
            have h2le : (2 : ℝ≥0∞) ^ (1 : ℝ) ≤ (2 : ℝ≥0∞) ^ (4 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            simpa using h2le
        _ = (2 * ‖p‖ₑ) ^ (4 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  | m + 2 =>
      let μ : Measure (EuclideanSpace ℝ (Fin (m + 2))) := volume.restrict Ω
      have hnotle : ¬ (m + 2 ≤ 1) := by omega
      have hse : sobolevExp (m + 2) = (2 * ((m + 2 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
        unfold sobolevExp
        rw [if_neg hnotle]
        push_cast
        ring
      rw [hse]
      set q : ℝ := ((m + 1 : ℕ) : ℝ) with hq
      set r : ℝ := ((m + 2 : ℕ) : ℝ) with hr
      have hq_pos : 0 < q := by positivity
      have hr_pos : 0 < r := by positivity
      have hrq : r = q + 1 := by
        rw [hq, hr]
        push_cast
        ring
      have hgrad_cont : Continuous (gradient φ) := by
        change Continuous (fun y => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 2)))).symm (fderiv ℝ φ y))
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 2)))).symm.continuous.comp
          (hφ.continuous_fderiv (by simp))
      have htoLp : Measurable (fun x : Fin (m + 2) → ℝ =>
          (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 2)))) :=
        (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurable
      have hF_meas : Measurable (fun x : Fin (m + 2) → ℝ =>
          2 * ‖φ (WithLp.toLp 2 x)‖ₑ * ‖gradient φ (WithLp.toLp 2 x)‖ₑ) :=
        (measurable_const.mul (hφ.continuous.enorm.measurable.comp htoLp)).mul
          (hgrad_cont.enorm.measurable.comp htoLp)
      have hpoint : ∀ x : Fin (m + 2) → ℝ,
          ‖φ (WithLp.toLp 2 x)‖ₑ ^ ((2 * r) / q) ≤
            ∏ i : Fin (m + 2), (∫⁻ t : ℝ, 2 * ‖φ (WithLp.toLp 2 (Function.update x i t))‖ₑ *
              ‖gradient φ (WithLp.toLp 2 (Function.update x i t))‖ₑ) ^ (1 / q) := by
        intro x
        have heq_pow : ‖φ (WithLp.toLp 2 x)‖ₑ ^ ((2 * r) / q) =
            ∏ _i : Fin (m + 2), (‖φ (WithLp.toLp 2 x)‖ₑ ^ (2 : ℝ)) ^ (1 / q) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 1
          dsimp [r]
          ring
        rw [heq_pow]
        refine Finset.prod_le_prod' fun i _ => ?_
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        exact phi_sq_le_line_integral φ hφ hsupp x i
      have hconj : Real.HolderConjugate ((Fintype.card (Fin (m + 2)) : ℕ) : ℝ) (r / q) := by
        rw [Real.holderConjugate_iff, Fintype.card_fin, ← hr]
        refine ⟨by linarith, ?_⟩
        rw [hrq]
        field_simp
        ring
      have hgrid := lintegral_prod_lintegral_pow_le
        (μ := fun _ : Fin (m + 2) => (volume : Measure ℝ)) hconj hF_meas
      have hexp : (1 : ℝ) / (((Fintype.card (Fin (m + 2)) : ℕ) : ℝ) - 1) = 1 / q := by
        rw [Fintype.card_fin, ← hr, hrq]
        congr 1
        ring
      rw [hexp] at hgrid
      have hmp2 := PiLp.volume_preserving_toLp (Fin (m + 2))
      have heq2 := hmp2.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurableEmbedding
        (fun z => 2 * ‖φ z‖ₑ * ‖gradient φ z‖ₑ)
      have hFint : ∫⁻ x : Fin (m + 2) → ℝ,
          2 * ‖φ (WithLp.toLp 2 x)‖ₑ * ‖gradient φ (WithLp.toLp 2 x)‖ₑ ≤ 2 * ‖p‖ₑ ^ (2 : ℝ) :=
        le_of_eq_of_le heq2 (lintegral_two_mul_le hΩ φ htsupp p.1 p.2 hu hv)
      have hae : (fun z => ‖p.1 z‖ₑ ^ ((2 * r) / q)) =ᵐ[μ] (fun z => ‖φ z‖ₑ ^ ((2 * r) / q)) := by
        filter_upwards [hu] with z hzu
        rw [hzu]
      rw [lintegral_congr_ae hae]
      calc
        ∫⁻ z, ‖φ z‖ₑ ^ ((2 * r) / q) ∂μ
          ≤ ∫⁻ z, ‖φ z‖ₑ ^ ((2 * r) / q) ∂volume := setLIntegral_le_lintegral Ω _
        _ = ∫⁻ x : Fin (m + 2) → ℝ, ‖φ (WithLp.toLp 2 x)‖ₑ ^ ((2 * r) / q) := by
            rw [← hmp2.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurableEmbedding]
        _ ≤ ∫⁻ x : Fin (m + 2) → ℝ, ∏ i : Fin (m + 2),
              (∫⁻ t : ℝ, 2 * ‖φ (WithLp.toLp 2 (Function.update x i t))‖ₑ *
                ‖gradient φ (WithLp.toLp 2 (Function.update x i t))‖ₑ) ^ (1 / q) :=
            lintegral_mono hpoint
        _ ≤ (∫⁻ x : Fin (m + 2) → ℝ,
              2 * ‖φ (WithLp.toLp 2 x)‖ₑ * ‖gradient φ (WithLp.toLp 2 x)‖ₑ) ^ (r / q) := hgrid
        _ ≤ (2 * ‖p‖ₑ ^ (2 : ℝ)) ^ (r / q) :=
            ENNReal.rpow_le_rpow hFint (div_nonneg hr_pos.le hq_pos.le)
        _ ≤ (2 ^ (2 : ℝ) * ‖p‖ₑ ^ (2 : ℝ)) ^ (r / q) := by
            refine ENNReal.rpow_le_rpow (mul_le_mul' ?_ le_rfl) (div_nonneg hr_pos.le hq_pos.le)
            have h2le : (2 : ℝ≥0∞) ^ (1 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            simpa using h2le
        _ = (2 * ‖p‖ₑ) ^ ((2 * r) / q) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
            congr 1
            ring

private lemma span_testPairs_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    (Submodule.span ℝ (testPairs Ω) : Set _) ⊆ testPairs Ω := by
  intro p hp
  refine Submodule.span_induction (p := fun x _ => x ∈ testPairs Ω) ?_ ?_ ?_ ?_ hp
  · intro x hx
    exact hx
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · exact Lp.coeFn_zero ℝ 2 _
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 _] with x hx
      change ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
        gradient (0 : EuclideanSpace ℝ (Fin n) → ℝ) x
      rw [hx]
      simp [gradient]
  · rintro x y _ _ ⟨φ₁, hφ₁, hs₁, ht₁, hu₁, hv₁⟩ ⟨φ₂, hφ₂, hs₂, ht₂, hu₂, hv₂⟩
    refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hs₁.add hs₂, (tsupport_add _ _).trans (Set.union_subset ht₁ ht₂), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.1 y.1, hu₁, hu₂] with z hadd h1 h2
      change ((x.1 + y.1 : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ) z = (φ₁ + φ₂) z
      rw [hadd, Pi.add_apply, h1, h2]
      rfl
    · filter_upwards [Lp.coeFn_add x.2 y.2, hv₁, hv₂] with z hadd h1 h2
      have hd1 : DifferentiableAt ℝ φ₁ z := (hφ₁.differentiable (by simp)) z
      have hd2 : DifferentiableAt ℝ φ₂ z := (hφ₂.differentiable (by simp)) z
      have hgadd : gradient (φ₁ + φ₂) z = gradient φ₁ z + gradient φ₂ z := by
        simp only [gradient, fderiv_add hd1 hd2, map_add]
      change ((x.2 + y.2 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z =
        gradient (φ₁ + φ₂) z
      rw [hadd, Pi.add_apply, h1, h2, hgadd]
  · rintro c x _ ⟨φ, hφ, hs, ht, hu, hv⟩
    refine ⟨c • φ, contDiff_const.smul hφ, hs.smul_left, (tsupport_smul_subset_right (fun _ => c) φ).trans ht, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c x.1, hu] with z hsmul h1
      change ((c • x.1 : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ) z = (c • φ) z
      rw [hsmul, Pi.smul_apply, h1]
      rfl
    · filter_upwards [Lp.coeFn_smul c x.2, hv] with z hsmul h1
      have hd : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
      have hgsmul : gradient (c • φ) z = c • gradient φ z := by
        simp only [gradient, fderiv_const_smul hd, map_smul]
      change ((c • x.2 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z =
        gradient (c • φ) z
      rw [hsmul, Pi.smul_apply, h1, hgsmul]

private lemma sobolev_V {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (hV : V = (Submodule.span ℝ (testPairs Ω)).topologicalClosure) (v : V) :
    ∫⁻ x, ‖(v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x‖ₑ ^ (sobolevExp n)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      ≤ (2 * ‖v‖ₑ) ^ (sobolevExp n) := by
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  set p : ℝ := sobolevExp n
  have hp_pos : 0 < p := lt_trans (by norm_num) (two_lt_sobolevExp n)
  have hmem : v.1 ∈ closure (Submodule.span ℝ (testPairs Ω) : Set _) := by
    subst hV
    exact v.2
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  have hu1_tend : Tendsto (fun k => (u k).1) atTop (𝓝 v.1.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu1_tend).exists_seq_tendsto_ae
  have hnorm_tend : Tendsto (fun j => (2 * ‖u (ns j)‖ₑ) ^ p) atTop (𝓝 ((2 * ‖v‖ₑ) ^ p)) := by
    have h1 : Tendsto (fun j => ‖u (ns j)‖ₑ) atTop (𝓝 ‖v.1‖ₑ) :=
      continuous_enorm.continuousAt.tendsto.comp (hu_tend.comp hns_mono.tendsto_atTop)
    have h2 : Tendsto (fun j => 2 * ‖u (ns j)‖ₑ) atTop (𝓝 (2 * ‖v.1‖ₑ)) :=
      (ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num)))
    have h3 : Tendsto (fun j => (2 * ‖u (ns j)‖ₑ) ^ p) atTop (𝓝 ((2 * ‖v.1‖ₑ) ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp h2
    have hve : ‖v.1‖ₑ = ‖v‖ₑ := by
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
      rfl
    rwa [hve] at h3
  have hae_liminf :
      (fun x => ‖v.1.1 x‖ₑ ^ p) =ᵐ[μ] (fun x => liminf (fun j => ‖(u (ns j)).1 x‖ₑ ^ p) atTop) := by
    filter_upwards [hns_ae] with x hx
    have h1 : Tendsto (fun j => ‖(u (ns j)).1 x‖ₑ ^ p) atTop (𝓝 (‖v.1.1 x‖ₑ ^ p)) :=
      ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_enorm.continuousAt.tendsto.comp hx))
    exact h1.liminf_eq.symm
  rw [lintegral_congr_ae hae_liminf]
  have hfatou : ∫⁻ x, liminf (fun j => ‖(u (ns j)).1 x‖ₑ ^ p) atTop ∂μ ≤
      liminf (fun j => ∫⁻ x, ‖(u (ns j)).1 x‖ₑ ^ p ∂μ) atTop :=
    lintegral_liminf_le' fun j => ((Lp.aestronglyMeasurable (u (ns j)).1).enorm).pow_const p
  refine hfatou.trans ?_
  have hbound : ∀ j, ∫⁻ x, ‖(u (ns j)).1 x‖ₑ ^ p ∂μ ≤ (2 * ‖u (ns j)‖ₑ) ^ p :=
    fun j => sobolev_testPair hΩ (span_testPairs_subset (hu_mem (ns j)))
  calc
    liminf (fun j => ∫⁻ x, ‖(u (ns j)).1 x‖ₑ ^ p ∂μ) atTop
      ≤ liminf (fun j => (2 * ‖u (ns j)‖ₑ) ^ p) atTop :=
        liminf_le_liminf (Filter.Eventually.of_forall hbound)
    _ = (2 * ‖v‖ₑ) ^ p := hnorm_tend.liminf_eq

private lemma pointwise_taylor_bound {g : ℝ → ℝ} (hg : InW2Inf g) {M₁ : ℝ}
    (hM₁ : ∀ x, |deriv g x| ≤ M₁) {K : ℝ≥0} (hK : LipschitzWith K (deriv g))
    {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4) (a b : ℝ) :
    |g (a + b) - g a - deriv g a * b| ≤
      (2 * max M₁ 0) ^ (2 - p / 2) * (K : ℝ) ^ (p / 2 - 1) * |b| ^ (p / 2) := by
  set M : ℝ := max M₁ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ x, |deriv g x| ≤ M := fun x => (hM₁ x).trans (le_max_left _ _)
  have hθ0 : 0 < p / 2 - 1 := by linarith
  have hθ1 : 0 ≤ 2 - p / 2 := by linarith
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero, sub_self, mul_zero, abs_zero]
    positivity
  · have hg_diff : Differentiable ℝ g := hg.1.differentiable one_ne_zero
    have hmvt : ∃ c, |c - a| ≤ |b| ∧ g (a + b) - g a = deriv g c * b := by
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (show a + b < a by linarith)
          hg_diff.continuous.continuousOn hg_diff.differentiableOn
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_neg hneg]
          rw [abs_le]
          constructor <;> linarith [hc.1, hc.2]
        · have hne : a - (a + b) ≠ 0 := by linarith
          have h1 : deriv g c * (a - (a + b)) = g a - g (a + b) := by
            rw [hslope, div_mul_cancel₀ _ hne]
          linarith
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (show a < a + b by linarith)
          hg_diff.continuous.continuousOn hg_diff.differentiableOn
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_pos hpos]
          rw [abs_le]
          constructor <;> linarith [hc.1, hc.2]
        · have hne : (a + b) - a ≠ 0 := by linarith
          have h1 : deriv g c * ((a + b) - a) = g (a + b) - g a := by
            rw [hslope, div_mul_cancel₀ _ hne]
          linarith
    obtain ⟨c, hca, hgc⟩ := hmvt
    rw [hgc, ← sub_mul, abs_mul]
    set d : ℝ := |deriv g c - deriv g a|
    have hd_nonneg : 0 ≤ d := abs_nonneg _
    have hd1 : d ≤ 2 * M := by
      calc d = |deriv g c - deriv g a| := rfl
        _ ≤ |deriv g c| + |deriv g a| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM_bound c) (hM_bound a)
        _ = 2 * M := by ring
    have hd2 : d ≤ (K : ℝ) * |b| := by
      have hlip := hK.dist_le_mul c a
      rw [Real.dist_eq, Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hca K.coe_nonneg)
    have hd_interp : d ≤ (2 * M) ^ (2 - p / 2) * ((K : ℝ) * |b|) ^ (p / 2 - 1) := by
      by_cases hd0 : d = 0
      · rw [hd0]
        positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
        calc
          d = d ^ ((2 - p / 2) + (p / 2 - 1)) := by
              rw [show (2 - p / 2) + (p / 2 - 1) = 1 by ring, Real.rpow_one]
          _ = d ^ (2 - p / 2) * d ^ (p / 2 - 1) := Real.rpow_add hd_pos _ _
          _ ≤ (2 * M) ^ (2 - p / 2) * ((K : ℝ) * |b|) ^ (p / 2 - 1) :=
              mul_le_mul (Real.rpow_le_rpow hd_nonneg hd1 hθ1)
                (Real.rpow_le_rpow hd_nonneg hd2 hθ0.le) (by positivity) (by positivity)
    calc
      d * |b|
        ≤ (2 * M) ^ (2 - p / 2) * ((K : ℝ) * |b|) ^ (p / 2 - 1) * |b| :=
          mul_le_mul_of_nonneg_right hd_interp (abs_nonneg b)
      _ = (2 * M) ^ (2 - p / 2) * (K : ℝ) ^ (p / 2 - 1) * (|b| ^ (p / 2 - 1) * |b| ^ (1 : ℝ)) := by
          rw [Real.mul_rpow K.coe_nonneg (abs_nonneg b), Real.rpow_one]
          ring
      _ = (2 * M) ^ (2 - p / 2) * (K : ℝ) ^ (p / 2 - 1) * |b| ^ (p / 2) := by
          rw [← Real.rpow_add (abs_pos.mpr hb)]
          congr 2
          ring

private lemma memLp_deriv_mul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (v h : V) :
    MemLp (fun x => deriv g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x) *
      (h.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) := by
  obtain ⟨M₁, hM₁⟩ := hg.2.2.1
  have hcont : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg.1).2
  have hmeas : AEStronglyMeasurable
      (fun x => deriv g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x) *
        (h.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) :=
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.1.1)).mul
      (Lp.aestronglyMeasurable h.1.1)
  refine MemLp.mono ((Lp.memLp h.1.1).const_mul (max M₁ 0)) hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right M₁ 0)]
  exact mul_le_mul_of_nonneg_right ((hM₁ _).trans (le_max_left _ _)) (abs_nonneg _)

private lemma derivOp_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (v h : V) :
    ‖(memLp_deriv_mul hg v h).toLp _‖ ≤ max (hg.2.2.1.choose) 0 * ‖h‖ := by
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  set M : ℝ := max (hg.2.2.1.choose) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x, |deriv g x| ≤ M := fun x => (hg.2.2.1.choose_spec x).trans (le_max_left _ _)
  have h1 : eLpNorm ((memLp_deriv_mul hg v h).toLp _) 2 μ ≤
      ENNReal.ofReal M * eLpNorm h.1.1 2 μ := by
    rw [eLpNorm_congr_ae (memLp_deriv_mul hg v h).coeFn_toLp]
    have h2 : eLpNorm (fun x => deriv g (v.1.1 x) * h.1.1 x) 2 μ ≤
        eLpNorm (fun x => M * h.1.1 x) 2 μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    calc
      eLpNorm (fun x => deriv g (v.1.1 x) * h.1.1 x) 2 μ
        ≤ eLpNorm (fun x => M * h.1.1 x) 2 μ := h2
      _ = ‖M‖ₑ * eLpNorm h.1.1 2 μ := eLpNorm_const_smul M _ 2 μ
      _ = ENNReal.ofReal M * eLpNorm h.1.1 2 μ := by
          rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hM0]
  have hle : ‖(memLp_deriv_mul hg v h).toLp _‖ ≤ M * ‖h.1.1‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h.1.1)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at htr
  exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM0)

noncomputable def derivOp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (v : V) :
    V →L[ℝ] Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun h => (memLp_deriv_mul hg v h).toLp _
      map_add' := fun h₁ h₂ => by
        apply Lp.ext
        filter_upwards [(memLp_deriv_mul hg v (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_deriv_mul hg v h₁).toLp _) ((memLp_deriv_mul hg v h₂).toLp _),
          (memLp_deriv_mul hg v h₁).coeFn_toLp,
          (memLp_deriv_mul hg v h₂).coeFn_toLp,
          Lp.coeFn_add h₁.1.1 h₂.1.1] with x h12 hadd h1 h2 hh
        simp only [Pi.add_apply] at hadd hh ⊢
        rw [h12, hadd, h1, h2]
        change deriv g (v.1.1 x) * ((h₁.1.1 + h₂.1.1 : Lp ℝ 2 _) x) = _
        rw [hh, mul_add]
      map_smul' := fun c h => by
        apply Lp.ext
        filter_upwards [(memLp_deriv_mul hg v (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_deriv_mul hg v h).toLp _),
          (memLp_deriv_mul hg v h).coeFn_toLp,
          Lp.coeFn_smul c h.1.1] with x hch hsmul h1 hh
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsmul hh ⊢
        rw [hch, hsmul, h1]
        change deriv g (v.1.1 x) * ((c • h.1.1 : Lp ℝ 2 _) x) = _
        rw [hh]
        ring }
    (max (hg.2.2.1.choose) 0)
    (fun h => derivOp_bound hg v h)

private lemma derivOp_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (v h : V) :
    derivOp hg v h = (memLp_deriv_mul hg v h).toLp _ := rfl

set_option maxHeartbeats 800000 in
lemma hasFDerivAt_N {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (hV : V = (Submodule.span ℝ (testPairs Ω)).topologicalClosure)
    {N : V → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)}
    (hN : ∀ v : V, (N v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω]
        fun x => g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x))
    (v : V) :
    HasFDerivAt N (derivOp hg v) v := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  set p : ℝ := sobolevExp n
  have hp2 : 2 < p := two_lt_sobolevExp n
  have hp4 : p ≤ 4 := sobolevExp_le_four n
  obtain ⟨M₁, hM₁⟩ := hg.2.2.1
  obtain ⟨K, hK⟩ := hg.2.2.2
  set C : ℝ := (2 * max M₁ 0) ^ (2 - p / 2) * (K : ℝ) ^ (p / 2 - 1)
  have hC_nonneg : 0 ≤ C := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : V, ‖N (v + h) - N v - derivOp hg v h‖ ≤ C * (2 * ‖h‖) ^ (p / 2) := by
    intro h
    let rem : Lp ℝ 2 μ := N (v + h) - N v - derivOp hg v h
    have hrem_ae : (rem : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
        fun x => g (v.1.1 x + h.1.1 x) - g (v.1.1 x) - deriv g (v.1.1 x) * h.1.1 x := by
      filter_upwards [Lp.coeFn_sub (N (v + h) - N v) (derivOp hg v h),
        Lp.coeFn_sub (N (v + h)) (N v),
        hN (v + h), hN v,
        (memLp_deriv_mul hg v h).coeFn_toLp,
        Lp.coeFn_add v.1.1 h.1.1] with x hsub1 hsub2 hvh hv1 hder hadd
      simp only [rem, Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd ⊢
      rw [hsub1, hsub2, hvh, hv1, derivOp_apply, hder]
      have hvh1 : ((v + h).1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x = v.1.1 x + h.1.1 x := hadd
      rw [hvh1]
    have hsq_le : ‖rem‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal C) ^ (2 : ℝ) * (2 * ‖h‖ₑ) ^ p := by
      rw [← lintegral_enorm_sq_eq_lp_norm_sq rem]
      calc
        ∫⁻ x, ‖rem x‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ x, ‖g (v.1.1 x + h.1.1 x) - g (v.1.1 x) - deriv g (v.1.1 x) * h.1.1 x‖ₑ ^ (2 : ℝ) ∂μ :=
            lintegral_congr_ae (hrem_ae.mono fun x hx => by dsimp only; rw [hx])
        _ ≤ ∫⁻ x, (ENNReal.ofReal C) ^ (2 : ℝ) * ‖h.1.1 x‖ₑ ^ p ∂μ := by
            refine lintegral_mono fun x => ?_
            have hpt := pointwise_taylor_bound hg hM₁ hK hp2 hp4 (v.1.1 x) (h.1.1 x)
            have hpt_e : ‖g (v.1.1 x + h.1.1 x) - g (v.1.1 x) - deriv g (v.1.1 x) * h.1.1 x‖ₑ ≤
                ENNReal.ofReal C * ‖h.1.1 x‖ₑ ^ (p / 2) := by
              rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
              calc
                ENNReal.ofReal |g (v.1.1 x + h.1.1 x) - g (v.1.1 x) - deriv g (v.1.1 x) * h.1.1 x|
                  ≤ ENNReal.ofReal (C * |h.1.1 x| ^ (p / 2)) := ENNReal.ofReal_le_ofReal hpt
                _ = ENNReal.ofReal C * ENNReal.ofReal (|h.1.1 x| ^ (p / 2)) :=
                    ENNReal.ofReal_mul hC_nonneg
                _ = ENNReal.ofReal C * ‖h.1.1 x‖ₑ ^ (p / 2) := by
                    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
                      ← Real.norm_eq_abs, ofReal_norm_eq_enorm]
            calc
              ‖g (v.1.1 x + h.1.1 x) - g (v.1.1 x) - deriv g (v.1.1 x) * h.1.1 x‖ₑ ^ (2 : ℝ)
                ≤ (ENNReal.ofReal C * ‖h.1.1 x‖ₑ ^ (p / 2)) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow hpt_e (by norm_num)
              _ = (ENNReal.ofReal C) ^ (2 : ℝ) * ‖h.1.1 x‖ₑ ^ p := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
                  congr 2
                  ring
        _ = (ENNReal.ofReal C) ^ (2 : ℝ) * ∫⁻ x, ‖h.1.1 x‖ₑ ^ p ∂μ := by
            rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable h.1.1).enorm.pow_const p)]
        _ ≤ (ENNReal.ofReal C) ^ (2 : ℝ) * (2 * ‖h‖ₑ) ^ p :=
            mul_le_mul' le_rfl (sobolev_V hΩ hV h)
    have hnorm_e : ‖rem‖ₑ ≤ ENNReal.ofReal C * (2 * ‖h‖ₑ) ^ (p / 2) := by
      have h1 := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
      simpa [div_eq_mul_inv] using h1
    have hreal_rhs : ENNReal.ofReal C * (2 * ‖h‖ₑ) ^ (p / 2) = ENNReal.ofReal (C * (2 * ‖h‖) ^ (p / 2)) := by
      rw [ENNReal.ofReal_mul hC_nonneg]
      congr 1
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ofReal_norm_eq_enorm]
      simp
    rw [hreal_rhs, ← ofReal_norm_eq_enorm] at hnorm_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm_e
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hpower : Tendsto (fun h : V => C * 2 ^ (p / 2) * ‖h‖ ^ (p / 2 - 1)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : V => ‖h‖ ^ (p / 2 - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p / 2 - 1))) :=
      (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp
        (continuous_norm.tendsto 0 |>.trans (by simp))
    rw [Real.zero_rpow (by linarith)] at h0
    simpa using h0.const_mul (C * 2 ^ (p / 2))
  filter_upwards [hpower.eventually (gt_mem_nhds hε)] with h hh
  by_cases h0 : h = 0
  · subst h0
    have h1 := hbound 0
    simp only [add_zero, sub_self, map_zero, norm_zero, mul_zero,
      Real.zero_rpow (by linarith : p / 2 ≠ 0)] at h1 ⊢
    exact h1.trans (by positivity)
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
    calc
      ‖N (v + h) - N v - derivOp hg v h‖
        ≤ C * (2 * ‖h‖) ^ (p / 2) := hbound h
      _ = (C * 2 ^ (p / 2) * ‖h‖ ^ (p / 2 - 1)) * ‖h‖ := by
          rw [Real.mul_rpow (by norm_num) hpos.le]
          have hmul : ‖h‖ ^ (p / 2 - 1) * ‖h‖ = ‖h‖ ^ (p / 2) := by
            conv_lhs => arg 2; rw [← Real.rpow_one ‖h‖]
            rw [← Real.rpow_add hpos]
            congr 1
            ring
          rw [← hmul]
          ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le hpos.le

private lemma enorm_holder_algebra {A B H q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hq : 0 < q) :
    ((ENNReal.ofReal A * ENNReal.ofReal B ^ (2 : ℝ)) ^ (1 / q) * (2 * ENNReal.ofReal H) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (2 * A ^ (1 / (2 * q)) * B ^ (1 / q) * H) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hmul_exp : 1 / q * (1 / 2) = 1 / (2 * q) := by ring
  rw [hmul_exp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  have h2exp : 2 * (1 / (2 * q)) = 1 / q := by field_simp [hq.ne']
  rw [h2exp]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hA (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hB (by positivity)]
  simp only [ENNReal.ofReal_ofNat]
  ring

set_option maxHeartbeats 800000 in
private lemma lintegral_deriv_sub_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} {M₁ : ℝ} (hM₁ : ∀ x, |deriv g x| ≤ M₁) {K : ℝ≥0} (hK : LipschitzWith K (deriv g))
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    {q : ℝ} (hq1 : 1 < q) (v w : V) :
    ∫⁻ x, (‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ)) ^ q
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ≤
      ENNReal.ofReal ((2 * max M₁ 0) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v - w‖ₑ ^ (2 : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  set M : ℝ := max M₁ 0
  have hM : ∀ x, |deriv g x| ≤ M := fun x => (hM₁ x).trans (le_max_left _ _)
  have hpoint : ∀ x, (‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ)) ^ q ≤
      ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v.1.1 x - w.1.1 x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_mul, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (deriv g (v.1.1 x) - deriv g (w.1.1 x))) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (v.1.1 x - w.1.1 x)) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := |deriv g (v.1.1 x) - deriv g (w.1.1 x)|
    have ht1 : t ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM (v.1.1 x), hM (w.1.1 x)])
    have ht2 : t ≤ (K : ℝ) * |v.1.1 x - w.1.1 x| := by
      have := hK.dist_le_mul (v.1.1 x) (w.1.1 x)
      rwa [Real.dist_eq, Real.dist_eq] at this
    by_cases ht0 : t = 0
    · rw [ht0, Real.zero_rpow (by positivity)]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0)
      calc
        t ^ (2 * q) = t ^ ((2 * q - 2) + 2) := by congr 1; ring
        _ = t ^ (2 * q - 2) * t ^ (2 : ℝ) := Real.rpow_add ht_pos _ _
        _ ≤ (2 * M) ^ (2 * q - 2) * ((K : ℝ) * |v.1.1 x - w.1.1 x|) ^ (2 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) ht1 (by linarith))
              (Real.rpow_le_rpow (abs_nonneg _) ht2 (by norm_num)) (by positivity) (by positivity)
        _ = (2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2 * |v.1.1 x - w.1.1 x| ^ (2 : ℝ) := by
            rw [Real.mul_rpow K.coe_nonneg (abs_nonneg _),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
  calc
    ∫⁻ x, (‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ)) ^ q ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v.1.1 x - w.1.1 x‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) *
        ∫⁻ x, ‖(v.1.1 - w.1.1 : Lp ℝ 2 μ) x‖ₑ ^ (2 : ℝ) ∂μ := by
        have hsub_meas : AEMeasurable (fun x => ‖v.1.1 x - w.1.1 x‖ₑ ^ (2 : ℝ)) μ :=
          ((Lp.aestronglyMeasurable v.1.1).sub (Lp.aestronglyMeasurable w.1.1)).enorm.pow_const 2
        rw [lintegral_const_mul'' _ hsub_meas]
        congr 1
        exact lintegral_congr_ae ((Lp.coeFn_sub v.1.1 w.1.1).symm.mono fun x hx => by
          simp only [Pi.sub_apply] at hx
          dsimp only
          rw [hx])
    _ = ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v.1.1 - w.1.1‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_enorm_sq_eq_lp_norm_sq (v.1.1 - w.1.1)]
    _ ≤ ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v - w‖ₑ ^ (2 : ℝ) := by
        refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

set_option maxHeartbeats 1200000 in
lemma continuous_derivOp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {g : ℝ → ℝ} (hg : InW2Inf g)
    {V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))}
    (hV : V = (Submodule.span ℝ (testPairs Ω)).topologicalClosure) :
    Continuous (derivOp (Ω := Ω) (V := V) hg) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  set p : ℝ := sobolevExp n
  have hp2 : 2 < p := two_lt_sobolevExp n
  set r : ℝ := p / 2
  set q : ℝ := p / (p - 2)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hq1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div (by linarith)]
    linarith
  have hconj : Real.HolderConjugate q r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    dsimp [q, r]
    field_simp [show p ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]
    ring
  obtain ⟨M₁, hM₁⟩ := hg.2.2.1
  obtain ⟨K, hK⟩ := hg.2.2.2
  set M : ℝ := max M₁ 0
  have hM : ∀ x, |deriv g x| ≤ M := fun x => (hM₁ x).trans (le_max_left _ _)
  set C : ℝ := 2 * ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) ^ (1 / (2 * q))
  have hC_nonneg : 0 ≤ C := by positivity
  have hlip_op : ∀ v w : V, ‖derivOp hg v - derivOp hg w‖ ≤ C * ‖v - w‖ ^ (1 / q) := by
    intro v w
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    let d : Lp ℝ 2 μ := (derivOp hg v - derivOp hg w) h
    have hd_ae : (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
        fun x => (deriv g (v.1.1 x) - deriv g (w.1.1 x)) * h.1.1 x := by
      filter_upwards [Lp.coeFn_sub (derivOp hg v h) (derivOp hg w h),
        (memLp_deriv_mul hg v h).coeFn_toLp,
        (memLp_deriv_mul hg w h).coeFn_toLp] with x hsub hv hw
      simp only [d, ContinuousLinearMap.sub_apply, Pi.sub_apply] at hsub ⊢
      rw [hsub, derivOp_apply, derivOp_apply, hv, hw, sub_mul]
    have hcont : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg.1).2
    have hmeas1 : AEMeasurable (fun x => ‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ)) μ :=
      (((hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.1.1)).sub
        (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.1.1))).enorm).pow_const 2
    have hmeas2 : AEMeasurable (fun x => ‖h.1.1 x‖ₑ ^ (2 : ℝ)) μ :=
      (Lp.aestronglyMeasurable h.1.1).enorm.pow_const 2
    have hsq_le : ‖d‖ₑ ^ (2 : ℝ) ≤
        ((ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2)) * ‖v - w‖ₑ ^ (2 : ℝ)) ^ (1 / q) *
          (2 * ‖h‖ₑ) ^ (2 : ℝ) := by
      rw [← lintegral_enorm_sq_eq_lp_norm_sq d]
      have hrew : ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) ∂μ =
          ∫⁻ x, ‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ) * ‖h.1.1 x‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hd_ae] with x hx
        rw [hx, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [hrew]
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hmeas1 hmeas2
      have hf1 : ∫⁻ x, (‖deriv g (v.1.1 x) - deriv g (w.1.1 x)‖ₑ ^ (2 : ℝ)) ^ q ∂μ ≤
          ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2) * ‖v - w‖ₑ ^ (2 : ℝ) :=
        lintegral_deriv_sub_le hM₁ hK hq1 v w
      have hf2 : (∫⁻ x, (‖h.1.1 x‖ₑ ^ (2 : ℝ)) ^ r ∂μ) ^ (1 / r) ≤ (2 * ‖h‖ₑ) ^ (2 : ℝ) := by
        have h2r_eq : (2 : ℝ) * r = p := by dsimp [r]; ring
        simp_rw [← ENNReal.rpow_mul, h2r_eq]
        calc
          (∫⁻ x, ‖h.1.1 x‖ₑ ^ p ∂μ) ^ (1 / r)
            ≤ ((2 * ‖h‖ₑ) ^ p) ^ (1 / r) := ENNReal.rpow_le_rpow (sobolev_V hΩ hV h) (by positivity)
          _ = (2 * ‖h‖ₑ) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul]
              congr 1
              dsimp [r]
              field_simp [show p ≠ 0 by linarith]
      exact hhol.trans (mul_le_mul' (ENNReal.rpow_le_rpow hf1 (by positivity)) hf2)
    have hnorm_e : ‖d‖ₑ ≤ ENNReal.ofReal (C * ‖v - w‖ ^ (1 / q) * ‖h‖) := by
      have hA_nonneg : 0 ≤ (2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (le_max_right M₁ 0)) _) (sq_nonneg _)
      calc
        ‖d‖ₑ = (‖d‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        _ ≤ (((ENNReal.ofReal ((2 * M) ^ (2 * q - 2) * (K : ℝ) ^ 2)) * ‖v - w‖ₑ ^ (2 : ℝ)) ^ (1 / q) *
              (2 * ‖h‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_le (by norm_num)
        _ = ENNReal.ofReal (C * ‖v - w‖ ^ (1 / q) * ‖h‖) := by
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
            exact enorm_holder_algebra hA_nonneg (norm_nonneg (v - w)) (norm_nonneg h) (by linarith)
    rw [← ofReal_norm_eq_enorm] at hnorm_e
    have hrhs_nonneg : 0 ≤ C * ‖v - w‖ ^ (1 / q) * ‖h‖ :=
      mul_nonneg (mul_nonneg hC_nonneg (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (norm_nonneg h)
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hnorm_e
  rw [continuous_iff_continuousAt]
  intro v
  refine (tendsto_iff_norm_sub_tendsto_zero (f := derivOp hg) (a := 𝓝 v) (b := derivOp hg v)).mpr ?_
  refine squeeze_zero (fun w => ContinuousLinearMap.opNorm_nonneg (derivOp hg w - derivOp hg v))
    (fun w => hlip_op w v) ?_
  have h0 : Tendsto (fun w : V => ‖w - v‖ ^ (1 / q)) (𝓝 v) (𝓝 ((0 : ℝ) ^ (1 / q))) :=
    (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
      ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto v |>.trans (by simp))
  rw [Real.zero_rpow (by positivity)] at h0
  simpa using h0.const_mul C

end OMA.P_mo_181460

theorem OMA.solution : type_of% @OMA.S_mo_181460.main := by
  intro n Ω hΩ _hbd g _hg0 hg V hV N hN
  rw [contDiff_one_iff_fderiv]
  have hfd : ∀ v : V, HasFDerivAt N (OMA.P_mo_181460.derivOp hg v) v :=
    fun v => OMA.P_mo_181460.hasFDerivAt_N hΩ hg hV hN v
  refine ⟨fun v => (hfd v).differentiableAt, ?_⟩
  have heq : fderiv ℝ N = OMA.P_mo_181460.derivOp hg := by
    funext v
    exact (hfd v).fderiv
  rw [heq]
  exact OMA.P_mo_181460.continuous_derivOp hΩ hg hV
