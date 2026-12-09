import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2
import Mathlib

/-!
# Step proof: `RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R2.H1`

Hypothesis `H1` of the merged reduction `...R1.H4.R1.H2.R1.H2.R2` asks that for every prime
`p ≠ 3`,
  `39801600 ∣ 600 * τ p - (600 + 1382 * p^7 - 691 * p^3 - 91 * p^11)`.

The main new input is the exact Eisenstein-series identity
`600 Δ - 1382 A₇ + 691 A₃ + 91 A₁₁ = 13267200 * A₃^3`, where `A_k = ∑_{n≥1} σ_k(n) q^n`
(`Δ` is the discriminant and `σ_k` the divisor-sum function).  With `E₄ = 1 + 240 A₃` this is
`(691/720) * (E₄ - 1)^3`.  It follows from `E₄² = E₈`, `E₄³ = E₁₂ + (432000/691) Δ` and the
`q`-expansions of `E₄, E₈, E₁₂`.  At a prime `p ≠ 3` the right hand side is divisible by
`39801600 = 3 * 13267200`, because in `F₃[[q]]` the cube `A₃^3` is the Frobenius pullback
`∑ σ₃(n) q^{3n}` and hence has no coefficient at `p`.

To connect Mathlib's analytic discriminant `η^24 = q ∏ (1 - qⁿ)^24` with the formal Euler
product `X * ∏' (1 - Xⁿ)^24` of the problem statement, we prove the `q`-expansion bridge from
scratch: the finite partial products are polynomials whose Taylor coefficients at `0` are their
coefficients, and they converge locally uniformly on the unit disc to the infinite product, so
the coefficients converge in the `q`-adic (Pi) topology to the coefficients of the formal
product.

The Ramanujan τ-function itself is not proved non-vanishing: Lehmer's conjecture remains open.
-/

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R2.H1

namespace OMA.LehmerR2H1

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries Filter
open PowerSeries PowerSeries.WithPiTopology
open scoped ArithmeticFunction.sigma Topology

/-- `bernoulli 4 = -1/30`. -/
private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel
/-- `bernoulli 8 = -1/30`. -/
private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by decide +kernel
/-- `bernoulli 12 = -691/2730`. -/
private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by decide +kernel



noncomputable section

/-! ## The two sides -/

/-- The factors of the analytic product, as power series. -/
noncomputable def fc (m : ℕ) : PowerSeries ℂ := ((1 : PowerSeries ℂ) - X ^ m) ^ 24

/-- The formal power series `X * ∏' i, (1 - X ^ (i+1)) ^ 24`. -/
noncomputable def Pser : PowerSeries ℂ := X * ∏' i, fc (i + 1)

/-- `q * (∏' i, (1 - q ^ (i+1))) ^ 24`, the limit of the finite-product approximations. -/
noncomputable def Gang : ℂ → ℂ := fun q => q * (∏' i, (1 - q ^ (i + 1))) ^ 24

/-- The same function as it appears in `ModularForm.discriminant_cuspFunction_eqOn`. -/
noncomputable def Gang' : ℂ → ℂ := fun q => q * ∏' i, (1 - q ^ (i + 1)) ^ 24

/-- The `s`-th partial product, as a polynomial. -/
noncomputable def ps (s : Finset ℕ) : Polynomial ℂ :=
  Polynomial.X * ∏ i ∈ s, ((1 : Polynomial ℂ) - Polynomial.X ^ (i + 1)) ^ 24

/-- The `s`-th partial product, as a power series. -/
noncomputable def Pu (s : Finset ℕ) : PowerSeries ℂ := X * ∏ i ∈ s, fc (i + 1)

/-! ## Polynomials versus power series -/

lemma coe_prod (s : Finset ℕ) (f : ℕ → Polynomial ℂ) :
    ((∏ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) = ∏ i ∈ s, (f i : PowerSeries ℂ) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

lemma ps_eval (s : Finset ℕ) (q : ℂ) :
    (ps s).eval q = q * ∏ i ∈ s, (1 - q ^ (i + 1)) ^ 24 := by
  rw [ps, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]

lemma Pu_coe (s : Finset ℕ) : ((ps s : Polynomial ℂ) : PowerSeries ℂ) = Pu s := by
  simp only [ps, Pu, fc]
  push_cast
  rw [coe_prod]
  simp

lemma Pu_coeff (s : Finset ℕ) (m : ℕ) : PowerSeries.coeff m (Pu s) = (ps s).coeff m := by
  rw [← Pu_coe]
  simp

/-! ## Taylor coefficients of polynomial functions -/

lemma iteratedDeriv_poly_eval_fun (p : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => p.eval z)
      = fun z => ((Polynomial.derivative^[m]) p).eval z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    simp [Function.iterate_succ_apply']

/-- The `m`-th Taylor coefficient at `0` of a polynomial function is `m !` times the `m`-th
coefficient of the polynomial. -/
lemma iteratedDeriv_poly_eval (p : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => p.eval z) 0 = (m.factorial : ℂ) * p.coeff m := by
  rw [iteratedDeriv_poly_eval_fun]
  beta_reduce
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.coeff_iterate_derivative (k := m) (m := 0), Nat.zero_add,
    Nat.descFactorial_self]
  simp

/-! ## Local uniform convergence of the finite products -/

lemma tlu_base :
    TendstoLocallyUniformlyOn (fun (s : Finset ℕ) (q : ℂ) => ∏ i ∈ s, (1 - q ^ (i + 1)))
      (fun q : ℂ => ∏' i, (1 - q ^ (i + 1))) atTop (Metric.ball 0 1) :=
  hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn

lemma contOn_tprod :
    ContinuousOn (fun q : ℂ => ∏' i, (1 - q ^ (i + 1))) (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn

lemma tlu_const_one : TendstoLocallyUniformlyOn (fun (_ : Finset ℕ) (_ : ℂ) => (1 : ℂ))
    (fun _ : ℂ => 1) atTop (Metric.ball 0 1) := by
  intro u hu x _
  exact ⟨Set.univ, Filter.univ_mem,
    Filter.Eventually.of_forall fun n => fun y _ => refl_mem_uniformity hu⟩

lemma contOn_tprod_pow (k : ℕ) :
    ContinuousOn (fun q : ℂ => (∏' i, (1 - q ^ (i + 1))) ^ k) (Metric.ball 0 1) := by
  induction k with
  | zero => simpa using continuousOn_const
  | succ k ih =>
      refine (ih.mul contOn_tprod).congr fun q _ => ?_
      simp [pow_succ]

lemma tlu_pow (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) => (∏ i ∈ s, (1 - q ^ (i + 1))) ^ k)
      (fun q : ℂ => (∏' i, (1 - q ^ (i + 1))) ^ k) atTop (Metric.ball 0 1) := by
  induction k with
  | zero =>
      refine tlu_const_one.congr (fun s => fun q _ => ?_)
      simp
  | succ k ih =>
      have h1 := ih.mul₀ tlu_base (contOn_tprod_pow k) contOn_tprod
      refine (h1.congr (fun s => fun q _ => ?_)).congr_right (fun q _ => ?_)
      · simp [pow_succ]
      · simp [pow_succ]

lemma tlu_G :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) => (ps s).eval q)
      Gang atTop (Metric.ball 0 1) := by
  have hid : TendstoLocallyUniformlyOn (fun (_ : Finset ℕ) (q : ℂ) => q) (fun q : ℂ => q)
      atTop (Metric.ball 0 1) := by
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem,
      Filter.Eventually.of_forall fun n y _ => refl_mem_uniformity hu⟩
  have h := hid.mul₀ (tlu_pow 24) continuousOn_id (contOn_tprod_pow 24)
  refine (h.congr (fun s => fun q _ => ?_)).congr_right (fun q _ => ?_)
  · simp only [Pi.mul_apply]
    rw [ps_eval, Finset.prod_pow]
  · rfl

lemma tlu_iteratedDeriv (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) => iteratedDeriv m (fun q : ℂ => (ps s).eval q))
      (iteratedDeriv m Gang) atTop (Metric.ball 0 1) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using tlu_G
  | succ m ih =>
      have hdF : ∀ᶠ s in (atTop : Filter (Finset ℕ)), DifferentiableOn ℂ
          (iteratedDeriv m (fun q : ℂ => (ps s).eval q)) (Metric.ball 0 1) := by
        filter_upwards with s
        rw [iteratedDeriv_poly_eval_fun]
        exact (Polynomial.differentiable _).differentiableOn
      have h := ih.deriv hdF Metric.isOpen_ball
      simpa only [Function.comp_def, iteratedDeriv_succ] using h

lemma tendsto_iteratedDeriv (m : ℕ) :
    Tendsto (fun (s : Finset ℕ) => iteratedDeriv m (fun q : ℂ => (ps s).eval q) 0) atTop
      (𝓝 (iteratedDeriv m Gang 0)) :=
  (tlu_iteratedDeriv m).tendsto_at (by simp)

/-! ## Coefficientwise convergence of the partial products -/

lemma tendsto_coeff_Pu (m : ℕ) :
    Tendsto (fun (s : Finset ℕ) => PowerSeries.coeff m (Pu s)) atTop
      (𝓝 (PowerSeries.coeff m Pser)) := by
  have hM : Multipliable (fun i : ℕ => fc (i + 1)) := (multipliable_one_sub_X_pow ℂ).pow 24
  have h1 : Tendsto (fun s : Finset ℕ => ∏ i ∈ s, fc (i + 1)) atTop (𝓝 (∏' i, fc (i + 1))) :=
    hM.hasProd
  have h2 : Tendsto (fun s : Finset ℕ => X * ∏ i ∈ s, fc (i + 1)) atTop
      (𝓝 (X * ∏' i, fc (i + 1))) := tendsto_const_nhds.mul h1
  exact ((WithPiTopology.continuous_coeff ℂ m).tendsto _).comp h2

/-- **The key identity**: the `m`-th iterated derivative at `0` of `q ∏' (1 - q ^ (i+1)) ^ 24`
is `m !` times the `m`-th coefficient of the formal product `X ∏' (1 - X ^ (i+1)) ^ 24`. -/
theorem iteratedDeriv_Gang_zero (m : ℕ) :
    iteratedDeriv m Gang 0 = (m.factorial : ℂ) * PowerSeries.coeff m Pser := by
  have hsame : (fun (s : Finset ℕ) => iteratedDeriv m (fun q : ℂ => (ps s).eval q) 0)
      = fun (s : Finset ℕ) => (m.factorial : ℂ) * PowerSeries.coeff m (Pu s) := by
    funext s
    rw [iteratedDeriv_poly_eval, Pu_coeff]
  refine tendsto_nhds_unique (tendsto_iteratedDeriv m) ?_
  rw [hsame]
  exact (tendsto_coeff_Pu m).const_mul _

/-! ## The `q`-expansion of the discriminant equals the formal product -/

theorem qExpansion_discriminant_eq_Pser :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ModularForm.discriminant)
      = PowerSeries.coeff n Pser := by
  have hball : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have htrans : iteratedDeriv n (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0
      = iteratedDeriv n Gang' 0 :=
    Set.EqOn.iteratedDeriv_of_isOpen ModularForm.discriminant_cuspFunction_eqOn
      Metric.isOpen_ball n hball
  have hpow : iteratedDeriv n Gang' 0 = iteratedDeriv n Gang 0 := by
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with q hq
    simp only [Gang', Gang]
    rw [ModularForm.multipliable_one_sub_pow (by simpa using hq) |>.tprod_pow]
  rw [UpperHalfPlane.qExpansion_coeff, htrans, hpow, iteratedDeriv_Gang_zero]
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-! ## The formal product is the image of `RamanujanTau.Δ` -/

lemma continuous_map_intCast :
    Continuous (PowerSeries.map (Int.castRingHom ℂ) : PowerSeries ℤ → PowerSeries ℂ) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have h1 : Tendsto (fun g : PowerSeries ℤ => PowerSeries.coeff n g) (𝓝 f)
      (𝓝 (PowerSeries.coeff n f)) := (WithPiTopology.continuous_coeff ℤ n).continuousAt
  have h2 : ContinuousAt (Int.castRingHom ℂ) (PowerSeries.coeff n f) :=
    continuous_of_discreteTopology.continuousAt
  have h := h2.tendsto.comp h1
  simpa only [Function.comp_def, PowerSeries.coeff_map] using h

/-- The image of the formal power series `RamanujanTau.Δ` under `ℤ → ℂ` is the formal product
`X * ∏' i, (1 - X ^ (i+1)) ^ 24`. -/
theorem map_delta_eq_Pser :
    PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ = Pser := by
  have hZ : Multipliable (fun n : ℕ+ => ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) :=
    RamanujanTau.multipliable
  have hstep : (fun n : ℕ+ =>
      PowerSeries.map (Int.castRingHom ℂ) (((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24))
      = fun n : ℕ+ => fc (n : ℕ) := by
    funext n
    simp [fc]
  calc PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ
      = PowerSeries.map (Int.castRingHom ℂ) X *
          PowerSeries.map (Int.castRingHom ℂ)
            (∏' (n : ℕ+), ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) := by
        rw [RamanujanTau.Δ, map_mul]
    _ = X * ∏' (n : ℕ+),
          PowerSeries.map (Int.castRingHom ℂ) (((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) := by
        rw [map_X, hZ.map_tprod (PowerSeries.map (Int.castRingHom ℂ)) continuous_map_intCast]
    _ = X * ∏' (n : ℕ+), fc (n : ℕ) := by rw [hstep]
    _ = Pser := by
        rw [Pser, tprod_pnat_eq_tprod_succ (f := fc)]

/-- The main bridge: the `q`-expansion of Mathlib's modular discriminant is the image of the
formal power series `RamanujanTau.Δ` defining the Ramanujan τ-function. -/
theorem qExpansion_discriminant_eq_map_delta :
    UpperHalfPlane.qExpansion 1 ModularForm.discriminant
      = PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ := by
  ext n
  rw [qExpansion_discriminant_eq_Pser, ← map_delta_eq_Pser]

theorem discriminant_qExpansion_coeff_eq_tau (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ModularForm.discriminant)
      = ((RamanujanTau.τ n : ℤ) : ℂ) := by
  rw [qExpansion_discriminant_eq_map_delta, PowerSeries.coeff_map]
  rfl


end


/-! ## The σ-power series and the Eisenstein q-expansions -/

/-- `A_k = ∑_{n} σ_k(n) q^n` (the constant term is `σ_k(0) = 0`). -/
private noncomputable def Q (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (σ k n : ℂ)

private lemma Q_coeff (k m : ℕ) : (Q k).coeff m = (σ k m : ℂ) :=
  PowerSeries.coeff_mk m _

@[simp] private lemma Q_coeff_zero (k : ℕ) : (Q k).coeff 0 = 0 := by
  rw [Q_coeff, ArithmeticFunction.sigma_apply, Nat.divisors_zero]
  simp

private lemma Q_constantCoeff (k : ℕ) : PowerSeries.constantCoeff (Q k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Q_coeff_zero]

/-- General q-expansion formula for the normalised Eisenstein series. -/
private theorem E_qExpansion_general {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    qExpansion 1 (E hk : ℍ → ℂ) = 1 + (-(2 * k / bernoulli k : ℂ)) • Q (k - 1) := by
  ext m
  rcases m with _ | m
  · rw [E_qExpansion_coeff hk hk2, if_pos rfl]
    simp [Q_constantCoeff]
  · rw [E_qExpansion_coeff hk hk2, if_neg (Nat.succ_ne_zero m)]
    simp only [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
      PowerSeries.coeff_smul, Q_coeff, zero_add, smul_eq_mul]

private lemma c4 : -(2 * 4 / bernoulli 4 : ℂ) = 240 := by
  rw [bernoulli_four]; norm_num

private lemma c8 : -(2 * 8 / bernoulli 8 : ℂ) = 480 := by
  rw [bernoulli_eight]; norm_num

private lemma c12 : -(2 * 12 / bernoulli 12 : ℂ) = 65520 / 691 := by
  rw [bernoulli_twelve]; norm_num

private theorem E₄_qExpansion :
    qExpansion 1 (E₄ : ℍ → ℂ) = 1 + (240 : ℂ) • Q 3 := by
  simpa [c4] using E_qExpansion_general (k := 4) (by norm_num) ⟨2, rfl⟩

private theorem E₈_qExpansion :
    qExpansion 1 (E (by norm_num : 3 ≤ 8) : ℍ → ℂ) = 1 + (480 : ℂ) • Q 7 := by
  simpa [c8] using E_qExpansion_general (k := 8) (by norm_num) ⟨4, rfl⟩

private theorem E₁₂_qExpansion :
    qExpansion 1 (E (by norm_num : 3 ≤ 12) : ℍ → ℂ) = 1 + (65520 / 691 : ℂ) • Q 11 := by
  simpa [c12] using E_qExpansion_general (k := 12) (by norm_num) ⟨6, rfl⟩

/-! ## `E₄² = E₈` -/

/-- The space of level-one modular forms of weight eight is one-dimensional. -/
private theorem rank_weight_eight : Module.rank ℂ (ModularForm 𝒮ℒ (8 : ℤ)) = 1 := by
  have h8 : ¬ (8 ≡ 2 [MOD 12]) := by decide
  simpa [h8] using dimension_level_one 8 ⟨4, rfl⟩

/-- The q-expansion of `E₄²` (a weight-eight form) equals that of `E₈`. -/
private theorem E₄_sq_qExpansion_eq_E₈ :
    qExpansion 1 ((E₄.pow 2 : ModularForm 𝒮ℒ (8 : ℤ)) : ℍ → ℂ)
      = qExpansion 1 (E (by norm_num : 3 ≤ 8) : ℍ → ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      c • (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ (8 : ℤ)) = (E₄.pow 2 : ModularForm 𝒮ℒ (8 : ℤ)) :=
    (finrank_eq_one_iff_of_nonzero' _ (E_ne_zero (by norm_num : 3 ≤ 8) ⟨4, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp rank_weight_eight) _
  have h0 : c = 1 := by
    have h := congr_arg
      (fun f : ModularForm 𝒮ℒ (8 : ℤ) => (qExpansion 1 (f : ℍ → ℂ)).coeff 0) hc
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul, smul_eq_mul,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 8) ⟨4, rfl⟩, mul_one] at h
    have hsq : (qExpansion 1 ((E₄.pow 2 : ModularForm 𝒮ℒ (8 : ℤ)) : ℍ → ℂ)).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, E₄_qExpansion, map_pow]
      rw [show PowerSeries.constantCoeff (1 + (240 : ℂ) • Q 3) = 1 by simp [Q_constantCoeff]]
      norm_num
    rw [hsq] at h
    simpa using h
  have hFE : (E₄.pow 2 : ModularForm 𝒮ℒ (8 : ℤ)) = (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ (8 : ℤ)) := by
    rw [← hc, h0, one_smul]
  rw [hFE]

/-- `A₇ = A₃ + 120 A₃²`, the coefficient form of `E₄² = E₈`. -/
private theorem Q7_eq : Q 7 = Q 3 + (120 : ℂ) • (Q 3) ^ 2 := by
  have hsq : (1 + (240 : ℂ) • Q 3) ^ 2 = 1 + (480 : ℂ) • Q 7 := by
    rw [← E₄_qExpansion, ← E₈_qExpansion, ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      E₄_sq_qExpansion_eq_E₈]
  have key : (480 : ℂ) • Q 7 = (480 : ℂ) • (Q 3 + (120 : ℂ) • (Q 3) ^ 2) := by
    have h' : (480 : ℂ) • Q 7 = (1 + (240 : ℂ) • Q 3) ^ 2 - 1 := by
      rw [hsq]; ring
    rw [h']
    simp only [Algebra.smul_def, map_ofNat, map_add, map_one, map_pow]
    norm_num
    ring
  have := congrArg (fun z : PowerSeries ℂ => (480 : ℂ)⁻¹ • z) key
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (480 : ℂ) ≠ 0), one_smul] using this

/-! ## The relation `E₄³ = E₁₂ + (432000/691) Δ` -/

/-- The weight-twelve Eisenstein series. -/
private noncomputable def E₁₂form : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

private theorem E₁₂form_qExpansion :
    qExpansion 1 (E₁₂form : ℍ → ℂ) = 1 + (65520 / 691 : ℂ) • Q 11 := E₁₂_qExpansion

/-- `E₄³ - E₁₂`, a cusp form of weight twelve. -/
private noncomputable def E₄CubeSubE₁₂ : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - E₁₂form

private lemma E₄CubeSubE₁₂_qExpansion_eq :
    qExpansion 1 E₄CubeSubE₁₂ = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₁₂form := by
  simp only [E₄CubeSubE₁₂, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma E₄CubeSubE₁₂_isCuspForm : IsCuspForm E₄CubeSubE₁₂ := by
  rw [isCuspForm_iff_coeffZero_eq_zero, E₄CubeSubE₁₂_qExpansion_eq, map_sub]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have h4 : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have h12 : PowerSeries.constantCoeff (qExpansion 1 E₁₂form) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact E_qExpansion_coeff_zero (by norm_num : 3 ≤ 12) ⟨6, rfl⟩
  rw [h4, h12]
  norm_num

private lemma E₄CubeSubE₁₂_qExpansion_coeff_one :
    (qExpansion 1 E₄CubeSubE₁₂).coeff 1 = 432000 / 691 := by
  rw [E₄CubeSubE₁₂_qExpansion_eq, map_sub, pow_succ, pow_two]
  have h12 : (qExpansion 1 E₁₂form).coeff 1 = 65520 / 691 := by
    rw [E₁₂form_qExpansion]
    norm_num [Q_coeff, ArithmeticFunction.sigma_apply]
  rw [h12]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]

/-- `(432000/691) Δ = E₄³ - E₁₂` at the level of q-expansions. -/
private lemma qExpansion_relation :
    (432000 / 691 : ℂ) • qExpansion 1 ModularForm.discriminant =
      qExpansion 1 E₄ ^ 3 - qExpansion 1 E₁₂form := by
  obtain ⟨g, hg⟩ := E₄CubeSubE₁₂_isCuspForm
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = E₄CubeSubE₁₂ := congrArg DFunLike.coe hg
  have hcΔ : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hq : qExpansion 1 E₄CubeSubE₁₂ = c • qExpansion 1 ModularForm.discriminant := by
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
    rw [hcΔ, hgE] at hsmul
    simpa [CuspForm.coe_discriminant] using hsmul
  have hc_eq : c = 432000 / 691 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hq
    rw [E₄CubeSubE₁₂_qExpansion_coeff_one, PowerSeries.coeff_smul,
      ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at h1
    exact h1.symm
  rw [← hc_eq, ← hq, E₄CubeSubE₁₂_qExpansion_eq]

/-! ## The coefficientwise identity -/

/-- `A₃` as an integral power series. -/
noncomputable def A3 : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((σ 3 n : ℕ) : ℤ)

private lemma Q3_eq_map_A3 : Q 3 = PowerSeries.map (Int.castRingHom ℂ) A3 := by
  ext m
  rw [Q_coeff, PowerSeries.coeff_map, A3, PowerSeries.coeff_mk]
  push_cast
  rfl

private theorem hid_complex (m : ℕ) :
    (600 : ℂ) * (RamanujanTau.τ m : ℂ) - 1382 * (σ 7 m : ℂ) + 691 * (σ 3 m : ℂ)
        + 91 * (σ 11 m : ℂ)
      = 13267200 * ((PowerSeries.coeff m (A3 ^ 3) : ℤ) : ℂ) := by
  have hQ3pow : (Q 3) ^ 3 = PowerSeries.map (Int.castRingHom ℂ) (A3 ^ 3) := by
    rw [Q3_eq_map_A3, map_pow]
  set T : PowerSeries ℂ :=
    (1382 : ℂ) • Q 7 - (691 : ℂ) • Q 3 - (91 : ℂ) • Q 11
      + (13267200 : ℂ) • (Q 3) ^ 3 with hTdef
  have hE12scaled : (691 : ℂ) • qExpansion 1 (E₁₂form : ℍ → ℂ)
      = (691 : ℂ) • 1 + (65520 : ℂ) • Q 11 := by
    rw [E₁₂form_qExpansion, smul_add, smul_smul,
      show (691 : ℂ) * (65520 / 691) = 65520 by norm_num]
  have hexp : ((1 + (240 : ℂ) • Q 3) ^ 3 : PowerSeries ℂ)
      = 1 + (720 : ℂ) • Q 3 + (172800 : ℂ) • (Q 3) ^ 2
        + (13824000 : ℂ) • (Q 3) ^ 3 := by
    simp only [Algebra.smul_def, map_ofNat, map_one, map_add, map_pow]
    ring
  have hInt : (720 : ℂ) • T
      = (691 : ℂ) • qExpansion 1 (E₄ : ℍ → ℂ) ^ 3
        - ((691 : ℂ) • 1 + (65520 : ℂ) • Q 11) := by
    rw [hTdef, Q7_eq, E₄_qExpansion, hexp]
    simp only [Algebra.smul_def, map_ofNat, map_one, map_add, map_pow]
    ring
  have hrel : (432000 : ℂ) • qExpansion 1 ModularForm.discriminant
      = (691 : ℂ) • qExpansion 1 (E₄ : ℍ → ℂ) ^ 3
        - ((691 : ℂ) • 1 + (65520 : ℂ) • Q 11) := by
    have h1 : (432000 : ℂ) • qExpansion 1 ModularForm.discriminant
        = (691 : ℂ) • (qExpansion 1 (E₄ : ℍ → ℂ) ^ 3 - qExpansion 1 (E₁₂form : ℍ → ℂ)) := by
      rw [← qExpansion_relation, smul_smul]
      norm_num
    rw [h1, smul_sub, hE12scaled]
  have hInt2 : (720 : ℂ) • T = (432000 : ℂ) • qExpansion 1 ModularForm.discriminant := by
    rw [hInt, ← hrel]
  have hcanc : PowerSeries.coeff m T
      = (600 : ℂ) * (qExpansion 1 ModularForm.discriminant).coeff m := by
    have hcoe := congr_arg (PowerSeries.coeff m) hInt2
    simp only [PowerSeries.coeff_smul, smul_eq_mul] at hcoe
    have hEq : (720 : ℂ) * PowerSeries.coeff m T
        = (720 : ℂ) * ((600 : ℂ) * (qExpansion 1 ModularForm.discriminant).coeff m) := by
      rw [hcoe]; ring
    exact mul_left_cancel₀ (by norm_num : (720 : ℂ) ≠ 0) hEq
  have hTcoeff : PowerSeries.coeff m T
      = (1382 : ℂ) * (σ 7 m : ℂ) - 691 * (σ 3 m : ℂ) - 91 * (σ 11 m : ℂ)
        + 13267200 * ((PowerSeries.coeff m (A3 ^ 3) : ℤ) : ℂ) := by
    rw [hTdef, hQ3pow]
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, Q_coeff, map_add, map_sub,
      smul_eq_mul]
    simp
  rw [hTcoeff, discriminant_qExpansion_coeff_eq_tau m] at hcanc
  linear_combination -hcanc

/-- The identity in integral form. -/
theorem hid_int (m : ℕ) :
    600 * RamanujanTau.τ m - 1382 * ((σ 7 m : ℕ) : ℤ) + 691 * ((σ 3 m : ℕ) : ℤ)
        + 91 * ((σ 11 m : ℕ) : ℤ)
      = 13267200 * PowerSeries.coeff m (A3 ^ 3) := by
  have h := hid_complex m
  push_cast at h ⊢
  exact_mod_cast h

/-! ## Frobenius modulo three and final assembly -/

/-- The coefficient `coeff n (A₃³)` is divisible by `3` when `3 ∤ n`. -/
theorem three_dvd_coeff_cube (n : ℕ) (h3 : ¬ 3 ∣ n) :
    (3 : ℤ) ∣ PowerSeries.coeff n (A3 ^ 3) := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f : PowerSeries (ZMod 3) := PowerSeries.map (Int.castRingHom (ZMod 3)) A3
  have hcoe : ((PowerSeries.coeff n (A3 ^ 3) : ℤ) : ZMod 3) =
      PowerSeries.coeff n (f ^ 3) := by
    rw [show f ^ 3 = PowerSeries.map (Int.castRingHom (ZMod 3)) (A3 ^ 3) by
      simp only [f, map_pow]]
    rw [PowerSeries.coeff_map]
    rfl
  rw [hcoe]
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfr : PowerSeries.map (frobenius (ZMod 3) 3)
      (PowerSeries.expand 3 (by decide) f) = f ^ 3 :=
    MvPowerSeries.map_frobenius_expand (f := f) 3 (by decide)
  have hfe : f ^ 3 = PowerSeries.expand 3 (by decide) f := by
    rw [← hfr, ZMod.frobenius_zmod (p := 3)]
    rfl
  rw [hfe]
  exact PowerSeries.coeff_expand_of_not_dvd (p := 3) (hp := by decide) (φ := f) h3

/-- `39801600 = 3 * 13267200`. -/
lemma h39801600 : (39801600 : ℤ) = 3 * 13267200 := by norm_num

/-- At a prime `p`, `σ k p = 1 + p ^ k`. -/
lemma sigma_prime (k p : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma k p = 1 + p ^ k := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm)]
  simp

/-- Assembly of `R2.H1` from the coefficientwise identity. -/
theorem H1_from_identity
    (hid : ∀ n : ℕ, 600 * RamanujanTau.τ n
        - 1382 * ((ArithmeticFunction.sigma 7 n : ℕ) : ℤ)
        + 691 * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ)
        + 91 * ((ArithmeticFunction.sigma 11 n : ℕ) : ℤ)
      = 13267200 * PowerSeries.coeff n (A3 ^ 3)) :
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H1 := by
  intro p hp hp3
  have h3 : ¬ 3 ∣ p := by
    rintro hdvd
    exact hp3 ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hdvd)
  have hc : (3 : ℤ) ∣ PowerSeries.coeff p (A3 ^ 3) := three_dvd_coeff_cube p h3
  have h7 : ((ArithmeticFunction.sigma 7 p : ℕ) : ℤ) = 1 + (p : ℤ) ^ 7 := by
    rw [sigma_prime 7 p hp]; push_cast; ring
  have h3s : ((ArithmeticFunction.sigma 3 p : ℕ) : ℤ) = 1 + (p : ℤ) ^ 3 := by
    rw [sigma_prime 3 p hp]; push_cast; ring
  have h11 : ((ArithmeticFunction.sigma 11 p : ℕ) : ℤ) = 1 + (p : ℤ) ^ 11 := by
    rw [sigma_prime 11 p hp]; push_cast; ring
  have key : 600 * RamanujanTau.τ p - (600 + 1382 * (p : ℤ) ^ 7 - 691 * (p : ℤ) ^ 3
      - 91 * (p : ℤ) ^ 11)
      = 600 * RamanujanTau.τ p - 1382 * ((ArithmeticFunction.sigma 7 p : ℕ) : ℤ)
        + 691 * ((ArithmeticFunction.sigma 3 p : ℕ) : ℤ)
        + 91 * ((ArithmeticFunction.sigma 11 p : ℕ) : ℤ) := by
    rw [h7, h3s, h11]; ring
  rw [key, hid p, h39801600]
  obtain ⟨d, hd⟩ := hc
  exact ⟨d, by rw [hd]; ring⟩

end OMA.LehmerR2H1

theorem OMA.solution :
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H1 :=
  OMA.LehmerR2H1.H1_from_identity OMA.LehmerR2H1.hid_int
