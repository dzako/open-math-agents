import OMAStatements.S_mo_414036

/-!
# Proof for mo-414036

We exhibit the explicit real-coefficient (indeed integer-coefficient) quadratic polynomial vector
field `P(x, y) = x²`, `Q(x, y) = y`, i.e., `X₀(z, w) = (z², w)` on `ℂ²`:

1. `P₀ = X 0 ^ 2` and `Q₀ = X 1` are relatively prime in `ℝ[x, y]`, with unique singularity `(0, 0)`.
2. The punctured axis `L₁ = {(0, w) : w ≠ 0}` is a complex limit cycle: along the closed leaf loop
   `γ(s) = (0, exp(2πi s))` on the transversal `σ(u) = (u, 1)`, the holonomy map is the explicit
   nontrivial parabolic germ `h(u) = u / (1 - 2πi u)`, realized by the exact lifting
   `Γ(s, u) = (u / (1 - 2πi s u), exp(2πi s))` through flow-box foliation charts
   `Ψ_{s₀}(t, w) = (w / (1 - t w), exp(2πi s₀ + t))`.
3. Every leaf with `z = 0` contains `(0, 1) ∈ ℝ²`, via the leaf path `s ↦ (0, exp((1 - s) log w₀))`.
4. Every leaf with `z ≠ 0` stays inside `{z ≠ 0}` (by ODE zero-uniqueness for `z' = z²`) and
   admits the global holomorphic first integral `H(z, w) = w exp(1 / z)` with `dH(X₀) = 0` and
   `dH ≠ 0`. Hence `H(σ(h(u))) = H(σ(u))` near `0`, and transversality makes `(H ∘ σ)'(0) ≠ 0`,
   forcing `h(u) = u` near `0`. Thus no leaf in `{z ≠ 0}` is a complex limit cycle.
-/

open OMA.S_mo_414036

namespace OMA.P_mo_414036

private noncomputable def P0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2

private noncomputable def Q0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1

private def X0 (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2, p.2)

private lemma evalVec_P0_Q0 : evalVec P0 Q0 = X0 := by
  funext p
  simp [evalVec, P0, Q0, X0]

private lemma isRelPrime_P0_Q0 : IsRelPrime P0 Q0 := by
  intro d hdP hdQ
  let e := MvPolynomial.finSuccEquiv ℝ 1
  have heP : e P0 = Polynomial.X ^ 2 := by
    simp [e, P0, MvPolynomial.finSuccEquiv_X_zero]
  have heQ : e Q0 = Polynomial.C (MvPolynomial.X 0) := by
    change MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))) =
      Polynomial.C (MvPolynomial.X 0)
    exact MvPolynomial.finSuccEquiv_X_succ
  have h1 : e d ∣ Polynomial.X ^ 2 := by
    rw [← heP]
    exact map_dvd e hdP
  have h2 : e d ∣ Polynomial.C (MvPolynomial.X 0) := by
    rw [← heQ]
    exact map_dvd e hdQ
  rcases h2 with ⟨g, hg⟩
  have hCne : (Polynomial.C (MvPolynomial.X (0 : Fin 1)) : Polynomial (MvPolynomial (Fin 1) ℝ)) ≠ 0 := by
    simp [MvPolynomial.X_ne_zero]
  have hed_ne : e d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hg
    exact hCne hg
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    exact hCne hg
  have hdeg : (e d).natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hed_ne hg_ne
    rw [← hg, Polynomial.natDegree_C] at hmul
    omega
  have hed_eq : e d = Polynomial.C ((e d).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rcases h1 with ⟨f, hf⟩
  rw [hed_eq] at hf
  have hcoeff : (1 : MvPolynomial (Fin 1) ℝ) = (e d).coeff 0 * f.coeff 2 := by
    have h := congr_arg (fun p => p.coeff 2) hf
    simpa [Polynomial.coeff_X_pow] using h
  have hunit_c : IsUnit ((e d).coeff 0) := isUnit_iff_exists_inv.mpr ⟨f.coeff 2, hcoeff.symm⟩
  have hunit_ed : IsUnit (e d) := by
    rw [hed_eq]
    exact hunit_c.map Polynomial.C
  exact (MulEquiv.isUnit_map (f := e.toMulEquiv)).mp hunit_ed

private lemma ode_sq_zero_unique {r : ℝ} {φ : ℂ → ℂ} (h0 : φ 0 = 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ (φ z ^ 2) z) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, φ z = 0 := by
  intro z hz
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let g : ℝ → ℂ := fun t => φ ((t : ℂ) * z)
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((t : ℂ) * z) ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < r := hzr
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (z * g t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using hof.mul_const z
    have h2 : HasDerivAt φ (φ ((t : ℂ) * z) ^ 2) ((t : ℂ) * z) := hderiv _ (hg_mem t ht)
    have h3 : HasDerivAt (fun s : ℝ => φ ((s : ℂ) * z)) (z • (φ ((t : ℂ) * z) ^ 2)) t :=
      h2.scomp t h1
    simpa [g, smul_eq_mul] using h3
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hM 0 ⟨le_rfl, zero_le_one⟩)
  let L : ℝ := ‖z‖ * M
  let u : ℝ → ℝ := fun t => Real.exp (-2 * L * t) * ((g t).re ^ 2 + (g t).im ^ 2)
  have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt u
        (Real.exp (-2 * L * t) *
          (2 * ((g t).re * (z * g t ^ 2).re + (g t).im * (z * g t ^ 2).im) -
            2 * L * ((g t).re ^ 2 + (g t).im ^ 2))) t := by
    intro t ht
    have hgt := hg_deriv t ht
    have hre : HasDerivAt (fun s : ℝ => (g s).re) (z * g t ^ 2).re t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hgt)
    have him : HasDerivAt (fun s : ℝ => (g s).im) (z * g t ^ 2).im t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hgt)
    have hsq : HasDerivAt (fun s : ℝ => (g s).re ^ 2 + (g s).im ^ 2)
        (2 * (g t).re * (z * g t ^ 2).re + 2 * (g t).im * (z * g t ^ 2).im) t := by
      refine ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * L * s))
        (Real.exp (-2 * L * t) * (-2 * L)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -2 * L * s) (-2 * L) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * L)
      exact hlin.exp
    refine (hexp.fun_mul hsq).congr_deriv ?_
    ring
  have hu_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t ≤ 0 := by
    intro t ht
    rw [(hu_deriv t ht).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hnormsq : (g t).re ^ 2 + (g t).im ^ 2 = ‖g t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hinner : (g t).re * (z * g t ^ 2).re + (g t).im * (z * g t ^ 2).im =
        (star (g t) * (z * g t ^ 2)).re := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hle : (star (g t) * (z * g t ^ 2)).re ≤ L * ‖g t‖ ^ 2 := by
      calc (star (g t) * (z * g t ^ 2)).re
          ≤ ‖star (g t) * (z * g t ^ 2)‖ := Complex.re_le_norm _
        _ = ‖g t‖ * (‖z‖ * ‖g t‖ ^ 2) := by
            rw [norm_mul, norm_star, norm_mul, norm_pow]
        _ = (‖z‖ * ‖g t‖) * ‖g t‖ ^ 2 := by ring
        _ ≤ (‖z‖ * M) * ‖g t‖ ^ 2 := by
            gcongr
            exact hM t ht
    rw [hinner, hnormsq]
    linarith
  have hu_anti : AntitoneOn u (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hu_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => hu_nonpos t (interior_subset ht)
  have hu1_le : u 1 ≤ u 0 := hu_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hu0 : u 0 = 0 := by simp [u, g, h0]
  have hu1_nonneg : 0 ≤ u 1 :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu1_zero : u 1 = 0 := le_antisymm (hu1_le.trans_eq hu0) hu1_nonneg
  have hsum_zero : (g 1).re ^ 2 + (g 1).im ^ 2 = 0 := by
    have hexp_ne : Real.exp (-2 * L * 1) ≠ 0 := (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hu1_zero).resolve_left hexp_ne
  have hre0 : (g 1).re = 0 := by nlinarith [sq_nonneg (g 1).re, sq_nonneg (g 1).im]
  have him0 : (g 1).im = 0 := by nlinarith [sq_nonneg (g 1).re, sq_nonneg (g 1).im]
  have hg1 : g 1 = 0 := Complex.ext hre0 him0
  simpa [g] using hg1

private lemma leafPath_fst_ne_zero {γ : ℝ → ℂ × ℂ} (hγ : IsLeafPath X0 γ)
    (h0 : (γ 0).1 ≠ 0) : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ≠ 0 := by
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | (γ t.1).1 = 0}
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (γ t.1).1) :=
      continuous_fst.comp (continuousOn_iff_continuous_domRestrict.mp hγ.1)
    exact isClosed_singleton.preimage hcont
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro ⟨s₀, hs₀⟩ hS
    obtain ⟨δ, hδ, r, hr, φ, τ, hφ0, hφd, hτc, hτ0, hτeq⟩ := hγ.2.2 s₀ hs₀
    have hφ1_0 : (φ 0).1 = 0 := by
      rw [hφ0]
      exact hS
    have hφ1_d : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun w => (φ w).1) ((φ z).1 ^ 2) z := by
      intro z hz
      exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hφd z hz)
    have hφ1_zero : ∀ z ∈ Metric.ball (0 : ℂ) r, (φ z).1 = 0 :=
      ode_sq_zero_unique hφ1_0 hφ1_d
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, ?_⟩
    intro ⟨s, hs⟩ hdist
    have hs_ball : s ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ :=
      ⟨hs, by simpa [Metric.mem_ball, Subtype.dist_eq] using hdist⟩
    obtain ⟨hτball, hγeq⟩ := hτeq s hs_ball
    change (γ s).1 = 0
    rw [hγeq]
    exact hφ1_zero _ hτball
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · intro s hs hzero
    have hmem : (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hzero
    rw [hemp] at hmem
    exact hmem
  · exfalso
    have hmem : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
      rw [huniv]
      trivial
    exact h0 hmem

private noncomputable def H (p : ℂ × ℂ) : ℂ := p.2 * Complex.exp p.1⁻¹

private lemma first_integral_const_on_ball {c : ℂ} {ε : ℝ} {φ : ℂ → ℂ × ℂ}
    (hderiv : ∀ z ∈ Metric.ball c ε, HasDerivAt φ (X0 (φ z)) z)
    (hne : ∀ z ∈ Metric.ball c ε, (φ z).1 ≠ 0) :
    ∀ z ∈ Metric.ball c ε, H (φ z) = H (φ c) := by
  intro z hz
  have hHderiv : ∀ w ∈ Metric.ball c ε, HasDerivAt (fun x => H (φ x)) 0 w := by
    intro w hw
    have hd := hderiv w hw
    have h1 : HasDerivAt (fun x => (φ x).1) ((φ w).1 ^ 2) w :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hd
    have h2 : HasDerivAt (fun x => (φ x).2) (φ w).2 w :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hd).congr_deriv rfl
    have hinv : HasDerivAt (fun x => (φ x).1⁻¹) (-((φ w).1 ^ 2) / (φ w).1 ^ 2) w :=
      h1.fun_inv (hne w hw)
    have hinv' : HasDerivAt (fun x => (φ x).1⁻¹) (-1) w := by
      refine hinv.congr_deriv ?_
      have hne1 : (φ w).1 ≠ 0 := hne w hw
      field_simp [hne1]
    have hexp : HasDerivAt (fun x => Complex.exp (φ x).1⁻¹) (Complex.exp (φ w).1⁻¹ * (-1)) w :=
      hinv'.cexp
    refine (h2.fun_mul hexp).congr_deriv ?_
    ring
  have hdiff : DifferentiableOn ℂ (fun x => H (φ x)) (Metric.ball c ε) :=
    fun w hw => (hHderiv w hw).differentiableAt.differentiableWithinAt
  have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self (by
    have := Metric.mem_ball.mp hz
    linarith [dist_nonneg (x := z) (y := c)])
  exact (convex_ball c ε).is_const_of_fderivWithin_eq_zero hdiff (fun w hw => by
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw)
      (hHderiv w hw).differentiableAt]
    rw [(hHderiv w hw).hasFDerivAt.fderiv]
    ext
    simp) hz hc

private lemma hasDerivAt_H_comp {p : ℂ × ℂ} (hp1 : p.1 ≠ 0) {σ : ℂ → ℂ × ℂ}
    (hσ0 : σ 0 = p) (hσd : DifferentiableAt ℂ σ 0) :
    HasDerivAt (fun u => H (σ u))
      (((deriv σ 0).2 * p.1 ^ 2 - (deriv σ 0).1 * p.2) * (p.1 ^ 2)⁻¹ * Complex.exp p.1⁻¹) 0 := by
  have hd : HasDerivAt σ (deriv σ 0) 0 := hσd.hasDerivAt
  have h1 : HasDerivAt (fun u => (σ u).1) (deriv σ 0).1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : HasDerivAt (fun u => (σ u).2) (deriv σ 0).2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hσ01 : (σ 0).1 ≠ 0 := by rwa [hσ0]
  have hinv : HasDerivAt (fun u => (σ u).1⁻¹) (-(deriv σ 0).1 / (σ 0).1 ^ 2) 0 :=
    h1.fun_inv hσ01
  have hexp : HasDerivAt (fun u => Complex.exp (σ u).1⁻¹)
      (Complex.exp (σ 0).1⁻¹ * (-(deriv σ 0).1 / (σ 0).1 ^ 2)) 0 := hinv.cexp
  refine (h2.fun_mul hexp).congr_deriv ?_
  rw [hσ0]
  have hsq : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp1
  field_simp [hsq]
  ring

private lemma local_inj_of_hasStrictDerivAt {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : HasStrictDerivAt f c 0) :
    ∃ δ > 0, ∀ u ∈ Metric.ball (0 : ℂ) δ, ∀ v ∈ Metric.ball (0 : ℂ) δ, f u = f v → u = v := by
  have hbound : ∀ᶠ p : ℂ × ℂ in nhds (0, 0), ‖f p.1 - f p.2 - (p.1 - p.2) * c‖ ≤ (‖c‖ / 2) * ‖p.1 - p.2‖ := by
    have h1 := hf.isLittleO.bound (half_pos (norm_pos_iff.mpr hc))
    simpa [smul_eq_mul] using h1
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hball⟩ := hbound
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv heq
  have hdist : dist (u, v) ((0 : ℂ), (0 : ℂ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Metric.mem_ball] using hu, by simpa [Metric.mem_ball] using hv⟩
  have hineq := hball hdist
  rw [heq, sub_self, zero_sub, norm_neg, norm_mul] at hineq
  have hnorm0 : ‖u - v‖ = 0 := by
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma not_isComplexLimitCycle_of_fst_ne_zero {p₀ : ℂ × ℂ} (hp₀ : p₀.1 ≠ 0) :
    ¬ IsComplexLimitCycle X0 p₀ := by
  intro ⟨_, p, hp_leaf, γ, σ, h, hγ, hγ0, hγ1, hσ, hh, hnt⟩
  -- Step 1: p.1 ≠ 0 and ∀ s ∈ [0, 1], (γ s).1 ≠ 0
  obtain ⟨α, hα, hα0, hα1⟩ := hp_leaf
  have hp1 : p.1 ≠ 0 := by
    rw [← hα1]
    exact leafPath_fst_ne_zero hα (by rwa [hα0]) 1 ⟨zero_le_one, le_rfl⟩
  have hγ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ≠ 0 :=
    leafPath_fst_ne_zero hγ (by rwa [hγ0])
  -- Step 2: unpack holonomy lifting
  obtain ⟨ρ, hρ, hh_diff, hh0, Γ, hΓ_cont, hΓ_ne, hΓ0, hΓ_end, hcharts⟩ := hh
  -- Step 3: tube lemma — find ρ₁ ≤ ρ so (Γ (s, u)).1 ≠ 0 on [0, 1] × ball 0 ρ₁
  have htube : ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball (0 : ℂ) ρ₁,
      (Γ (s, u)).1 ≠ 0 := by
    have hopen_pre : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ > 0, ∃ ρs > 0, ρs ≤ ρ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.ball s δ, ∀ u ∈ Metric.ball (0 : ℂ) ρs,
            (Γ (t, u)).1 ≠ 0 := by
      intro s hs
      have hne0 : (Γ (s, 0)).1 ≠ 0 := by rw [hΓ0 s hs]; exact hγ_ne s hs
      have hcont_at : ContinuousWithinAt (fun q : ℝ × ℂ => (Γ q).1)
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) ρ) (s, 0) :=
        continuous_fst.continuousAt.comp_continuousWithinAt (hΓ_cont (s, 0) ⟨hs, Metric.mem_ball_self hρ⟩)
      have hnhds : {z : ℂ | z ≠ 0} ∈ nhds ((Γ (s, 0)).1) := isOpen_ne.mem_nhds hne0
      have hpre := hcont_at.preimage_mem_nhdsWithin hnhds
      rw [Metric.mem_nhdsWithin_iff] at hpre
      obtain ⟨ε, hε, hsub⟩ := hpre
      refine ⟨ε, hε, min ε ρ, lt_min hε hρ, min_le_right _ _, ?_⟩
      intro t ⟨htI, htB⟩ u hu
      have hmem : (t, u) ∈ Metric.ball (s, (0 : ℂ)) ε ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) ρ) := by
        refine ⟨?_, htI, Metric.ball_subset_ball (min_le_right ε ρ) hu⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp htB, Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left ε ρ) hu)⟩
      exact hsub hmem
    choose δ_f hδ_f ρ_f hρ_f hρ_fle hne_f using hopen_pre
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ s : Set.Icc (0 : ℝ) 1, Metric.ball s.1 (δ_f s.1 s.2) := by
      intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_f t ht)⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : Set.Icc (0 : ℝ) 1 => Metric.ball s.1 (δ_f s.1 s.2))
      (fun _ => Metric.isOpen_ball) hcov
    let ρ₁ := F.inf' (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have := hF h0mem
      simp [hempty] at this) (fun s => ρ_f s.1 s.2)
    have hρ₁_pos : 0 < ρ₁ := (Finset.lt_inf'_iff _).mpr (fun s _ => hρ_f s.1 s.2)
    have hρ₁_le : ρ₁ ≤ ρ := by
      obtain ⟨s, hsF⟩ : F.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have := hF (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        simp [hempty] at this
      exact (Finset.inf'_le _ hsF).trans (hρ_fle s.1 s.2)
    refine ⟨ρ₁, hρ₁_pos, hρ₁_le, ?_⟩
    intro t ht u hu
    have ht_cov := hF ht
    simp only [Set.mem_iUnion] at ht_cov
    obtain ⟨s, hsF, hts⟩ := ht_cov
    have hu' : u ∈ Metric.ball (0 : ℂ) (ρ_f s.1 s.2) :=
      Metric.ball_subset_ball (Finset.inf'_le _ hsF) hu
    exact hne_f s.1 s.2 t ⟨ht, hts⟩ u hu'
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hΓ_fst_ne⟩ := htube
  -- Step 4: finite subcover of foliation charts to get uniform ρ₂ ≤ ρ₁
  have hconst_H : ∃ ρ₂ > 0, ρ₂ ≤ ρ₁ ∧ ∀ u ∈ Metric.ball (0 : ℂ) ρ₂,
      H (Γ (1, u)) = H (Γ (0, u)) := by
    choose δ_c hδ_c r_c hr_c ρ_c hρ_c hρ_cle Ψ_c τ_c η_c hΨd hΨ0 hΨode hΨdet hτc hηc hτ0 hη0 hΓeq
      using hcharts
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ s : Set.Icc (0 : ℝ) 1, Metric.ball s.1 (δ_c s.1 s.2) := by
      intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_c t ht)⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : Set.Icc (0 : ℝ) 1 => Metric.ball s.1 (δ_c s.1 s.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := hF (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      simp [hempty] at this
    let ρ₂ := min ρ₁ (F.inf' hFne (fun s => ρ_c s.1 s.2))
    have hρ₂_pos : 0 < ρ₂ := lt_min hρ₁_pos ((Finset.lt_inf'_iff _).mpr (fun s _ => hρ_c s.1 s.2))
    refine ⟨ρ₂, hρ₂_pos, min_le_left _ _, ?_⟩
    intro u hu
    have hu1 : u ∈ Metric.ball (0 : ℂ) ρ₁ := Metric.ball_subset_ball (min_le_left _ _) hu
    -- Show s ↦ H (Γ (s, u)) is locally constant on Icc 0 1
    let gH : Set.Icc (0 : ℝ) 1 → ℂ := fun t => H (Γ (t.1, u))
    have hloc : IsLocallyConstant gH := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro ⟨s₀, hs₀⟩
      have hs₀_cov := hF hs₀
      simp only [Set.mem_iUnion] at hs₀_cov
      obtain ⟨sk, hskF, hs₀k⟩ := hs₀_cov
      have hu_k : u ∈ Metric.ball (0 : ℂ) (ρ_c sk.1 sk.2) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ hskF)) hu
      have hτ0_mem := (hΓeq sk.1 sk.2 s₀ ⟨hs₀, hs₀k⟩ u hu_k).1
      have hη_mem := (hΓeq sk.1 sk.2 s₀ ⟨hs₀, hs₀k⟩ u hu_k).2.1
      have hΓ0_eq := (hΓeq sk.1 sk.2 s₀ ⟨hs₀, hs₀k⟩ u hu_k).2.2
      let z₀ := τ_c sk.1 sk.2 (s₀, u)
      let w₀ := η_c sk.1 sk.2 u
      have hΨ_cont : ContinuousAt (fun z => (Ψ_c sk.1 sk.2 (z, w₀)).1) z₀ :=
        continuous_fst.continuousAt.comp
          (hΨode sk.1 sk.2 z₀ hτ0_mem w₀ hη_mem).continuousAt
      have hΨ_ne0 : (Ψ_c sk.1 sk.2 (z₀, w₀)).1 ≠ 0 := by
        rw [← hΓ0_eq]
        exact hΓ_fst_ne s₀ hs₀ u hu1
      have hopen_z : {z : ℂ | z ∈ Metric.ball (0 : ℂ) (r_c sk.1 sk.2) ∧
          (Ψ_c sk.1 sk.2 (z, w₀)).1 ≠ 0} ∈ nhds z₀ :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds hτ0_mem)
          (hΨ_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hΨ_ne0))
      obtain ⟨εz, hεz, hball_z⟩ := Metric.mem_nhds_iff.mp hopen_z
      have hconst_ball : ∀ z ∈ Metric.ball z₀ εz,
          H (Ψ_c sk.1 sk.2 (z, w₀)) = H (Ψ_c sk.1 sk.2 (z₀, w₀)) :=
        first_integral_const_on_ball
          (fun z hz => hΨode sk.1 sk.2 z (hball_z hz).1 w₀ hη_mem)
          (fun z hz => (hball_z hz).2)
      -- Continuity of s ↦ τ_c sk (s, u) at s₀ within Icc 0 1 ∩ ball sk δ_c
      have hτ_s_cont : ContinuousWithinAt (fun s : ℝ => τ_c sk.1 sk.2 (s, u))
          (Set.Icc (0 : ℝ) 1 ∩ Metric.ball sk.1 (δ_c sk.1 sk.2)) s₀ := by
        have hcomp : ContinuousWithinAt (fun s : ℝ => (s, u))
            (Set.Icc (0 : ℝ) 1 ∩ Metric.ball sk.1 (δ_c sk.1 sk.2)) s₀ :=
          (continuous_id.prodMk continuous_const).continuousWithinAt
        have hmaps : Set.MapsTo (fun s : ℝ => (s, u))
            (Set.Icc (0 : ℝ) 1 ∩ Metric.ball sk.1 (δ_c sk.1 sk.2))
            ((Set.Icc (0 : ℝ) 1 ∩ Metric.ball sk.1 (δ_c sk.1 sk.2)) ×ˢ Metric.ball (0 : ℂ) (ρ_c sk.1 sk.2)) :=
          fun s hs => ⟨hs, hu_k⟩
        exact ContinuousWithinAt.comp (f := fun s : ℝ => (s, u)) (g := τ_c sk.1 sk.2)
          (hτc sk.1 sk.2 (s₀, u) ⟨⟨hs₀, hs₀k⟩, hu_k⟩) hcomp hmaps
      have hpre_τ := hτ_s_cont.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hεz))
      rw [Metric.mem_nhdsWithin_iff] at hpre_τ
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := hpre_τ
      -- Also stay inside ball sk δ_c
      obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs₀k)
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨Metric.ball (⟨s₀, hs₀⟩ : Set.Icc (0 : ℝ) 1) (min δ₁ δ₂),
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hδ₁ hδ₂)), ?_⟩
      intro ⟨s, hs⟩ hdist
      have hs_d1 : s ∈ Metric.ball s₀ δ₁ := by
        have := Metric.mem_ball.mp hdist
        exact Metric.mem_ball.mpr (lt_of_lt_of_le (by simpa [Subtype.dist_eq] using this) (min_le_left _ _))
      have hs_d2 : s ∈ Metric.ball s₀ δ₂ := by
        have := Metric.mem_ball.mp hdist
        exact Metric.mem_ball.mpr (lt_of_lt_of_le (by simpa [Subtype.dist_eq] using this) (min_le_right _ _))
      have hs_k : s ∈ Metric.ball sk.1 (δ_c sk.1 sk.2) := hsub₂ hs_d2
      have hτ_in : τ_c sk.1 sk.2 (s, u) ∈ Metric.ball z₀ εz :=
        hsub₁ ⟨hs_d1, ⟨hs, hs_k⟩⟩
      change H (Γ (s, u)) = H (Γ (s₀, u))
      rw [(hΓeq sk.1 sk.2 s ⟨hs, hs_k⟩ u hu_k).2.2, hΓ0_eq]
      exact hconst_ball _ hτ_in
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    exact IsLocallyConstant.apply_eq_of_isPreconnected hloc isPreconnected_univ
      (Set.mem_univ ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (Set.mem_univ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, hH_eq⟩ := hconst_H
  -- Step 5: local injectivity of H ∘ σ at 0
  obtain ⟨rσ, hrσ, hσ_diff, hσ0, hσ_trans⟩ := hσ
  have hσ_diff0 : DifferentiableAt ℂ σ 0 := hσ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrσ))
  have hσ_cont0 : ContinuousAt (fun u => (σ u).1) 0 :=
    continuous_fst.continuousAt.comp hσ_diff0.continuousAt
  have hσ_ne_nhds : {u : ℂ | u ∈ Metric.ball (0 : ℂ) rσ ∧ (σ u).1 ≠ 0} ∈ nhds (0 : ℂ) :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrσ))
      (hσ_cont0.preimage_mem_nhds (isOpen_ne.mem_nhds (by rwa [hσ0])))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hσ_ne_nhds
  have hHσ_diff : DifferentiableOn ℂ (fun u => H (σ u)) (Metric.ball (0 : ℂ) r₁) := by
    intro u hu
    have hσu : DifferentiableAt ℂ σ u :=
      hσ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hr₁_sub hu).1)
    have h1 : DifferentiableAt ℂ (fun x => (σ x).1) u :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.comp u hσu
    have h2 : DifferentiableAt ℂ (fun x => (σ x).2) u :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp u hσu
    exact (h2.mul ((h1.inv (hr₁_sub hu).2).cexp)).differentiableWithinAt
  have hHσ_ana : AnalyticAt ℂ (fun u => H (σ u)) 0 :=
    hHσ_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  have hHσ_deriv := hasDerivAt_H_comp hp1 hσ0 hσ_diff0
  have hHσ_strict : HasStrictDerivAt (fun u => H (σ u))
      (((deriv σ 0).2 * p.1 ^ 2 - (deriv σ 0).1 * p.2) * (p.1 ^ 2)⁻¹ * Complex.exp p.1⁻¹) 0 := by
    have hs := hHσ_ana.hasStrictDerivAt
    have heq := hs.hasDerivAt.unique hHσ_deriv
    rwa [heq] at hs
  have hc_ne : ((deriv σ 0).2 * p.1 ^ 2 - (deriv σ 0).1 * p.2) * (p.1 ^ 2)⁻¹ * Complex.exp p.1⁻¹ ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h0
        apply hσ_trans
        simp only [X0]
        linear_combination -h0
      · exact inv_ne_zero (pow_ne_zero 2 hp1)
    · exact Complex.exp_ne_zero _
  obtain ⟨δ, hδ, hinj⟩ := local_inj_of_hasStrictDerivAt hc_ne hHσ_strict
  -- Step 6: continuity of h at 0 forces h u = u on a small ball around 0
  have hh_cont0 : ContinuousAt h 0 :=
    (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).continuousAt
  have hh_pre : h ⁻¹' Metric.ball (0 : ℂ) δ ∈ nhds (0 : ℂ) :=
    hh_cont0.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hh0]; exact Metric.mem_ball_self hδ))
  obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hh_pre
  let ε := min (min ρ₂ δ) ε₀
  have hε : 0 < ε := lt_min (lt_min hρ₂_pos hδ) hε₀
  obtain ⟨u, hu, hne⟩ := hnt ε hε
  have hu_ρ₂ : u ∈ Metric.ball (0 : ℂ) ρ₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu
  have hu_ρ : u ∈ Metric.ball (0 : ℂ) ρ :=
    Metric.ball_subset_ball (hρ₂_le.trans hρ₁_le) hu_ρ₂
  have hu_δ : u ∈ Metric.ball (0 : ℂ) δ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu
  have hhu_δ : h u ∈ Metric.ball (0 : ℂ) δ :=
    hε₀_sub (Metric.ball_subset_ball (min_le_right _ _) hu)
  have hHeq : H (σ (h u)) = H (σ u) := by
    have h1 := (hΓ_end u hu_ρ).1
    have h2 := (hΓ_end u hu_ρ).2
    rw [← h2, ← h1]
    exact hH_eq u hu_ρ₂
  exact hne (hinj (h u) hhu_δ u hu_δ hHeq)

private lemma leaf_intersects_real_of_fst_eq_zero {p₀ : ℂ × ℂ} (hne : X0 p₀ ≠ 0) (hp1 : p₀.1 = 0) :
    (((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)) ∈ Leaf X0 p₀ := by
  have hp2 : p₀.2 ≠ 0 := by
    intro h2
    apply hne
    exact Prod.ext (by simp [X0, hp1]) (by simp [X0, h2])
  let c : ℂ := Complex.log p₀.2
  have hexpc : Complex.exp c = p₀.2 := Complex.exp_log hp2
  let γ : ℝ → ℂ × ℂ := fun s => (0, Complex.exp ((1 - (s : ℂ)) * c))
  refine ⟨γ, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hcont : Continuous γ :=
        continuous_const.prodMk
          (Complex.continuous_exp.comp ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const))
      exact hcont.continuousOn
    · intro s _ h0
      have h2 := congr_arg Prod.snd h0
      simp only [X0, γ, Prod.snd_zero] at h2
      exact Complex.exp_ne_zero ((1 - (s : ℂ)) * c) h2
    · intro s₀ _
      refine ⟨1, one_pos, 1 + ‖c‖, by positivity,
        fun z => (0, Complex.exp ((1 - (s₀ : ℂ)) * c + z)),
        fun s => -(((s : ℂ) - (s₀ : ℂ)) * c), ?_, ?_, ?_, ?_, ?_⟩
      · simp [γ]
      · intro z _
        have h1 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z := hasDerivAt_const z 0
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp ((1 - (s₀ : ℂ)) * c + w))
            (Complex.exp ((1 - (s₀ : ℂ)) * c + z)) z := by
          simpa using ((hasDerivAt_id z).const_add ((1 - (s₀ : ℂ)) * c)).cexp
        simpa [X0] using h1.prodMk h2
      · exact (continuous_neg.comp
          (((Complex.continuous_ofReal.sub continuous_const).mul continuous_const))).continuousOn
      · simp
      · intro s ⟨_, hs_ball⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_mul, ← Complex.ofReal_sub,
            Complex.norm_real]
          have hdist : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
          have hmul : |s - s₀| * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg c)
          simpa [Real.norm_eq_abs] using hmul.trans_lt (by linarith)
        · ext
          · simp [γ]
          · simp only [γ]
            congr 1
            ring
  · ext
    · simp [γ, hp1]
    · simp [γ, hexpc]
  · simp [γ]

private lemma norm_two_pi_mul_lt_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (1 / 10)) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * u‖ < 1 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hu' : ‖u‖ < 1 / 10 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hs.1]
  have hs1 : s ≤ 1 := hs.2
  have h1 : 2 * Real.pi * s ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
  nlinarith [norm_nonneg u]

private lemma one_sub_two_pi_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (1 / 10)) :
    1 - 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * u ≠ 0 := by
  intro h0
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * u = 1 := (sub_eq_zero.mp h0).symm
  have hlt := norm_two_pi_mul_lt_one hs hu
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma isComplexLimitCycle_01 : IsComplexLimitCycle X0 (0, 1) := by
  have hX01 : X0 (0, 1) ≠ 0 := by
    intro h0
    have := congr_arg Prod.snd h0
    simp [X0] at this
  refine ⟨hX01, (0, 1), ?_,
    fun s => (0, Complex.exp (2 * Real.pi * Complex.I * s)),
    fun u => (u, 1),
    fun u => u / (1 - 2 * Real.pi * Complex.I * u),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. (0, 1) ∈ Leaf X0 (0, 1) via leaf_intersects_real_of_fst_eq_zero
  · simpa using leaf_intersects_real_of_fst_eq_zero hX01 rfl
  -- 2. IsLeafPath X0 γ
  · refine ⟨?_, ?_, ?_⟩
    · exact (continuous_const.prodMk (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    · intro s _ h0
      exact Complex.exp_ne_zero (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))
        (by simpa [X0] using congr_arg Prod.snd h0)
    · intro s₀ _
      refine ⟨1, one_pos, 10, by norm_num,
        fun z => (0, Complex.exp (2 * Real.pi * Complex.I * s₀ + z)),
        fun s => 2 * Real.pi * Complex.I * ((s : ℂ) - s₀), ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro z _
        have h1 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z := hasDerivAt_const z 0
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * s₀ + w))
            (Complex.exp (2 * Real.pi * Complex.I * s₀ + z)) z := by
          simpa using ((hasDerivAt_id z).const_add (2 * Real.pi * Complex.I * s₀)).cexp
        simpa [X0] using h1.prodMk h2
      · exact (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).continuousOn
      · simp
      · intro s ⟨_, hs_ball⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, norm_mul,
            ← Complex.ofReal_sub, Complex.norm_real]
          simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
          have hdist : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith [abs_nonneg (s - s₀)]
        · ext
          · simp
          · congr 1
            ring
  -- 3. γ 0 = (0, 1)
  · simp
  -- 4. γ 1 = (0, 1)
  · simp [Complex.exp_two_pi_mul_I]
  -- 5. IsTransversal X0 (0, 1) σ
  · refine ⟨1, one_pos, ?_, rfl, ?_⟩
    · exact (differentiable_id.prodMk (differentiable_const (1 : ℂ))).differentiableOn
    · have hd : HasDerivAt (fun u : ℂ => (u, (1 : ℂ))) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (1 : ℂ))
      rw [hd.deriv]
      simp [X0]
  -- 6. IsHolonomyMap X0 γ σ h
  · refine ⟨1 / 10, by norm_num, ?_, by simp,
      fun q => (q.2 / (1 - 2 * Real.pi * Complex.I * (q.1 : ℂ) * q.2),
                Complex.exp (2 * Real.pi * Complex.I * (q.1 : ℂ))),
      ?_, ?_, ?_, ?_, ?_⟩
    -- 6a. h differentiable on ball 0 (1/10)
    · intro u hu
      have hne : 1 - 2 * (Real.pi : ℂ) * Complex.I * u ≠ 0 := by
        simpa using one_sub_two_pi_ne_zero (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hu
      have hden : DifferentiableAt ℂ (fun x : ℂ => 1 - 2 * (Real.pi : ℂ) * Complex.I * x) u :=
        (differentiableAt_const (1 : ℂ)).fun_sub
          ((differentiableAt_const (2 * (Real.pi : ℂ) * Complex.I)).fun_mul differentiableAt_id)
      exact (differentiableAt_id.fun_div hden hne).differentiableWithinAt
    -- 6b. Γ continuous on [0, 1] × ball 0 (1/10)
    · intro ⟨s, u⟩ ⟨hs, hu⟩
      have hne := one_sub_two_pi_ne_zero hs hu
      have hden : ContinuousAt (fun q : ℝ × ℂ => 1 - 2 * Real.pi * Complex.I * (q.1 : ℂ) * q.2) (s, u) :=
        continuousAt_const.sub (((continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt)).mul
          continuous_snd.continuousAt))
      have h1 : ContinuousAt (fun q : ℝ × ℂ => q.2 / (1 - 2 * Real.pi * Complex.I * (q.1 : ℂ) * q.2)) (s, u) :=
        continuous_snd.continuousAt.div hden hne
      have h2 : ContinuousAt (fun q : ℝ × ℂ => Complex.exp (2 * Real.pi * Complex.I * (q.1 : ℂ))) (s, u) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousAt
      exact (h1.prodMk h2).continuousWithinAt
    -- 6c. X0 (Γ (s, u)) ≠ 0
    · intro s _ u _ h0
      exact Complex.exp_ne_zero (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))
        (by simpa [X0] using congr_arg Prod.snd h0)
    -- 6d. Γ (s, 0) = γ s
    · intro s _
      simp
    -- 6e. Γ (0, u) = σ u ∧ Γ (1, u) = σ (h u)
    · intro u _
      constructor
      · simp
      · simp [Complex.exp_two_pi_mul_I]
    -- 6f. foliation charts along γ
    · intro s₀ hs₀
      refine ⟨1 / 20, by norm_num, 1 / 2, by norm_num, 1 / 10, by norm_num, le_rfl,
        fun tw => (tw.2 / (1 - tw.1 * tw.2), Complex.exp (2 * Real.pi * Complex.I * s₀ + tw.1)),
        fun su => 2 * Real.pi * Complex.I * ((su.1 : ℂ) - s₀),
        fun u => u / (1 - 2 * Real.pi * Complex.I * s₀ * u),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      -- Ψ differentiable on ball 0 (1/2) ×ˢ ball 0 (1/2)
      · intro ⟨t, w⟩ ⟨ht, hw⟩
        have hne : 1 - t * w ≠ 0 := by
          intro h0
          have heq : t * w = 1 := (sub_eq_zero.mp h0).symm
          have ht' : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
          have hw' : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hlt : ‖t * w‖ < 1 := by
            rw [norm_mul]
            nlinarith [norm_nonneg t, norm_nonneg w]
          rw [heq, norm_one] at hlt
          exact lt_irrefl 1 hlt
        have hden : DifferentiableAt ℂ (fun tw : ℂ × ℂ => 1 - tw.1 * tw.2) (t, w) :=
          (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_fst.fun_mul differentiableAt_snd)
        have h1 : DifferentiableAt ℂ (fun tw : ℂ × ℂ => tw.2 / (1 - tw.1 * tw.2)) (t, w) := by
          simpa [div_eq_mul_inv] using
            (differentiableAt_snd (𝕜 := ℂ) (p := (t, w))).fun_mul (hden.fun_inv hne)
        have h2 : DifferentiableAt ℂ (fun tw : ℂ × ℂ => Complex.exp (2 * Real.pi * Complex.I * s₀ + tw.1)) (t, w) :=
          ((differentiableAt_const _).fun_add differentiableAt_fst).cexp
        exact (h1.prodMk h2).differentiableWithinAt
      -- Ψ (0, 0) = γ s₀
      · simp
      -- ∂_t Ψ (t, w) = X0 (Ψ (t, w))
      · intro t ht w hw
        have hne : 1 - t * w ≠ 0 := by
          intro h0
          have heq : t * w = 1 := (sub_eq_zero.mp h0).symm
          have ht' : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
          have hw' : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hlt : ‖t * w‖ < 1 := by
            rw [norm_mul]
            nlinarith [norm_nonneg t, norm_nonneg w]
          rw [heq, norm_one] at hlt
          exact lt_irrefl 1 hlt
        have h1 : HasDerivAt (fun z : ℂ => w / (1 - z * w)) ((w / (1 - t * w)) ^ 2) t := by
          have hden : HasDerivAt (fun z : ℂ => 1 - z * w) (-w) t := by
            have hmul : HasDerivAt (fun z : ℂ => z * w) (1 * w) t :=
              (hasDerivAt_id t).mul_const w
            have hsub := (hasDerivAt_const t (1 : ℂ)).fun_sub hmul
            simpa using hsub
          refine ((hasDerivAt_const t w).fun_div hden hne).congr_deriv ?_
          field_simp [hne]
          ring
        have h2 : HasDerivAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * s₀ + z))
            (Complex.exp (2 * Real.pi * Complex.I * s₀ + t)) t := by
          simpa using ((hasDerivAt_id t).const_add (2 * Real.pi * Complex.I * s₀)).cexp
        simpa [X0] using h1.prodMk h2
      -- det [∂_t Ψ (0, 0), ∂_w Ψ (0, 0)] ≠ 0
      · have hd1 : HasDerivAt (fun z : ℂ => ((0 : ℂ) / (1 - z * 0),
            Complex.exp (2 * Real.pi * Complex.I * s₀ + z)))
            (0, Complex.exp (2 * Real.pi * Complex.I * s₀)) 0 := by
          have h1 : HasDerivAt (fun z : ℂ => (0 : ℂ) / (1 - z * 0)) 0 0 := by
            simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
          have h2 : HasDerivAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * s₀ + z))
              (Complex.exp (2 * Real.pi * Complex.I * s₀)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).const_add (2 * Real.pi * Complex.I * s₀)).cexp
          exact h1.prodMk h2
        have hd2 : HasDerivAt (fun w : ℂ => (w / (1 - 0 * w),
            Complex.exp (2 * Real.pi * Complex.I * s₀ + 0))) (1, 0) 0 := by
          have h1 : HasDerivAt (fun w : ℂ => w / (1 - 0 * w)) 1 0 := by
            have heq : (fun w : ℂ => w / (1 - 0 * w)) = id := by funext w; simp
            rw [heq]
            exact hasDerivAt_id (0 : ℂ)
          have h2 : HasDerivAt (fun _ : ℂ => Complex.exp (2 * Real.pi * Complex.I * s₀ + 0)) 0 0 :=
            hasDerivAt_const 0 _
          exact h1.prodMk h2
        rw [hd1.deriv, hd2.deriv]
        simp [Complex.exp_ne_zero]
      -- τ continuous
      · exact (continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const)).continuousOn
      -- η continuous
      · intro u hu
        have hne := one_sub_two_pi_ne_zero hs₀ hu
        exact (continuousAt_id.div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hne).continuousWithinAt
      -- τ (s₀, 0) = 0
      · simp
      -- η 0 = 0
      · simp
      -- τ, η ∈ ball 0 (1/2) and Γ (s, u) = Ψ (τ (s, u), η u)
      · intro s ⟨hs, hs_ball⟩ u hu
        have hne0 := one_sub_two_pi_ne_zero hs₀ hu
        have hnes := one_sub_two_pi_ne_zero hs hu
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, norm_mul,
            ← Complex.ofReal_sub, Complex.norm_real]
          simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
          have hdist : |s - s₀| < 1 / 20 := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith [abs_nonneg (s - s₀)]
        · rw [Metric.mem_ball, dist_zero_right, norm_div]
          have hu' : ‖u‖ < 1 / 10 := by simpa [Metric.mem_ball, dist_zero_right] using hu
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          have hterm : ‖2 * (Real.pi : ℂ) * Complex.I * (s₀ : ℂ) * u‖ < 7 / 10 := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
            simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hs₀.1]
            have h1 : 2 * Real.pi * s₀ ≤ 2 * Real.pi := by nlinarith [Real.pi_pos, hs₀.2]
            nlinarith [norm_nonneg u]
          have hden_ge : 3 / 10 < ‖1 - 2 * (Real.pi : ℂ) * Complex.I * (s₀ : ℂ) * u‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) (2 * (Real.pi : ℂ) * Complex.I * (s₀ : ℂ) * u)
            rw [norm_one] at htri
            linarith
          rw [div_lt_iff₀ (by linarith)]
          linarith
        · ext
          · simp only
            have hsimp : (1 - 2 * (Real.pi : ℂ) * Complex.I * s₀ * u) *
                (1 - 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) - s₀) *
                  (u / (1 - 2 * (Real.pi : ℂ) * Complex.I * s₀ * u))) =
                1 - 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * u := by
              field_simp [hne0]
              ring
            have hden2 : 1 - 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) - s₀) *
                (u / (1 - 2 * (Real.pi : ℂ) * Complex.I * s₀ * u)) ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hsimp
              exact hnes hsimp.symm
            rw [div_div, hsimp]
          · simp only
            congr 1
            ring
  -- 7. h is not locally the identity near 0
  · intro ε hε
    let r0 : ℝ := min (ε / 2) (1 / 20)
    have hr0_pos : 0 < r0 := lt_min (half_pos hε) (by norm_num)
    refine ⟨(r0 : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · intro heq
      have hball : (r0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 10) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le]
        exact (min_le_right _ _).trans_lt (by norm_num)
      have hden : 1 - 2 * (Real.pi : ℂ) * Complex.I * (r0 : ℂ) ≠ 0 := by
        simpa using one_sub_two_pi_ne_zero (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hball
      have hmul := (div_eq_iff hden).mp heq
      have hzero : 2 * (Real.pi : ℂ) * Complex.I * (r0 : ℂ) ^ 2 = 0 := by
        linear_combination hmul
      have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hprod_ne : 2 * (Real.pi : ℂ) * Complex.I * (r0 : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero)
          (pow_ne_zero 2 hr0_ne)
      exact hprod_ne hzero

private lemma main_proof :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      IsRelPrime P Q ∧
      (∃ p₀ : ℂ × ℂ, IsComplexLimitCycle (evalVec P Q) p₀) ∧
      (∀ p₀ : ℂ × ℂ, IsComplexLimitCycle (evalVec P Q) p₀ →
        ∃ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ Leaf (evalVec P Q) p₀) := by
  refine ⟨P0, Q0, isRelPrime_P0_Q0, ?_, ?_⟩
  · rw [evalVec_P0_Q0]
    exact ⟨(0, 1), isComplexLimitCycle_01⟩
  · rw [evalVec_P0_Q0]
    intro p₀ hp₀
    by_cases h1 : p₀.1 = 0
    · exact ⟨0, 1, leaf_intersects_real_of_fst_eq_zero hp₀.1 h1⟩
    · exact (not_isComplexLimitCycle_of_fst_ne_zero h1 hp₀).elim

end OMA.P_mo_414036

theorem OMA.solution : type_of% @OMA.S_mo_414036.main := OMA.P_mo_414036.main_proof
