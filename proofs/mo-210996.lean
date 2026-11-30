import OMAStatements.S_mo_210996
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Proof of `OMA.S_mo_210996.main` (MathOverflow 210996 — An algebraic Hamiltonian vector field
with a finite number of periodic orbits (2)).

Consider the degree-5 polynomial Hamiltonian `H₀ : ℝ⁴ → ℝ` in Darboux coordinates
`(q₁, p₁, q₂, p₂)`:
  `H₀(q₁, p₁, q₂, p₂) = (1/2)(q₁² + p₁²) + q₂((q₁² + p₁² - 1)² + p₂²) + (1/3)q₂³`.
Its Hamiltonian vector field is:
  `q₁' =  p₁ + 4 q₂ p₁ (q₁² + p₁² - 1)`
  `p₁' = -q₁ - 4 q₂ q₁ (q₁² + p₁² - 1)`
  `q₂' =  2 q₂ p₂`
  `p₂' = -((q₁² + p₁² - 1)² + p₂² + q₂²)`.

1. The curve `γ₀(t) = (cos t, -sin t, 0, 0)` is a `2π`-periodic, non-constant integral curve of
   `X_{H₀}`, so `Set.range γ₀ ∈ nontrivialPeriodicOrbits H₀`.
2. Conversely, along ANY periodic integral curve `γ` of `X_{H₀}` (with period `T > 0`), the
   coordinate `t ↦ γ t 3` has everywhere nonpositive derivative `p₂' ≤ 0`, hence is antitone.
   Since it is `T`-periodic, it must be constant on all of `ℝ`, forcing `p₂' ≡ 0`, and therefore
     `γ t 2 = 0`, `γ t 3 = 0`, and `(γ t 0)² + (γ t 1)² = 1` for all `t ∈ ℝ`.
3. Substituting `q₂ = p₂ = 0` yields the linear harmonic oscillator `q₁' = p₁`, `p₁' = -q₁`,
   whose solution is `γ(t) = γ₀(t + θ₀)` for some phase `θ₀ ∈ ℝ`. Thus `Set.range γ = Set.range γ₀`.

Therefore `nontrivialPeriodicOrbits H₀ = {Set.range γ₀}`, which is finite (cardinality 1) and
nonempty.
-/

namespace OMA.P_mo_210996

open OMA.S_mo_210996 MvPolynomial

private noncomputable def H₀ : MvPolynomial (Fin 4) ℝ :=
  C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) +
  X 2 * ((X 0 ^ 2 + X 1 ^ 2 - 1) ^ 2 + X 3 ^ 2) +
  C (1 / 3 : ℝ) * X 2 ^ 3

private noncomputable def γ₀ (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos t, -Real.sin t, 0, 0]

private lemma eval_pderiv_0 (x : Fin 4 → ℝ) :
    eval x (pderiv (0 : Fin 4) H₀) =
      x 0 + 4 * x 2 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  simp [H₀, map_add, map_mul, map_sub, map_pow, pderiv_X]
  ring

private lemma eval_pderiv_1 (x : Fin 4 → ℝ) :
    eval x (pderiv (1 : Fin 4) H₀) =
      x 1 + 4 * x 2 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  simp [H₀, map_add, map_mul, map_sub, map_pow, pderiv_X]
  ring

private lemma eval_pderiv_2 (x : Fin 4 → ℝ) :
    eval x (pderiv (2 : Fin 4) H₀) =
      (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 + x 3 ^ 2 + x 2 ^ 2 := by
  simp [H₀, map_add, map_mul, map_sub, map_pow, pderiv_X]

private lemma eval_pderiv_3 (x : Fin 4 → ℝ) :
    eval x (pderiv (3 : Fin 4) H₀) = 2 * x 2 * x 3 := by
  simp [H₀, map_add, map_mul, map_sub, pderiv_X]
  ring

private lemma hasDerivAt_pi_iff {γ : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin 4, HasDerivAt (fun s => γ s i) (v i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi (fun i => ContinuousLinearMap.toSpanSingleton ℝ (v i)) := by
    ext s
    simp
  rw [hpi]
  exact hasFDerivAt_pi (φ := fun i s => γ s i)
    (φ' := fun i => ContinuousLinearMap.toSpanSingleton ℝ (v i))

private lemma vf_0 (x : Fin 4 → ℝ) :
    hamiltonianVF H₀ x 0 = x 1 + 4 * x 2 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  simp [hamiltonianVF, eval_pderiv_1]

private lemma vf_1 (x : Fin 4 → ℝ) :
    hamiltonianVF H₀ x 1 = -(x 0 + 4 * x 2 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1)) := by
  simp [hamiltonianVF, eval_pderiv_0]

private lemma vf_2 (x : Fin 4 → ℝ) :
    hamiltonianVF H₀ x 2 = 2 * x 2 * x 3 := by
  simp [hamiltonianVF, eval_pderiv_3]

private lemma vf_3 (x : Fin 4 → ℝ) :
    hamiltonianVF H₀ x 3 = -((x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 + x 3 ^ 2 + x 2 ^ 2) := by
  simp [hamiltonianVF, eval_pderiv_2]

private lemma γ₀_mem : Set.range γ₀ ∈ nontrivialPeriodicOrbits H₀ := by
  refine ⟨γ₀, ?_, ⟨2 * Real.pi, by positivity, ?_⟩, ⟨Real.pi, ?_⟩, rfl⟩
  · intro t
    rw [hasDerivAt_pi_iff]
    intro i
    fin_cases i
    · have h : HasDerivAt (fun s => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
      simpa [γ₀, vf_0] using h
    · have h : HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
      simpa [γ₀, vf_1] using h
    · simpa [γ₀, vf_2] using hasDerivAt_const t (0 : ℝ)
    · change HasDerivAt (fun s => γ₀ s 3) (hamiltonianVF H₀ (γ₀ t) 3) t
      have hv : hamiltonianVF H₀ (γ₀ t) 3 = 0 := by
        rw [vf_3]
        simp [γ₀]
      rw [hv]
      simpa [γ₀] using hasDerivAt_const t (0 : ℝ)
  · intro t
    funext i
    fin_cases i <;> simp [γ₀, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro h
    have h0 := congrFun h 0
    simp [γ₀] at h0
    norm_num at h0

private lemma periodic_antitone_const {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, f (t + T) = f t) (hanti : Antitone f) :
    ∀ t : ℝ, f t = f 0 := by
  have hmul : ∀ (k : ℕ) (a : ℝ), f (a + (k : ℝ) * T) = f a := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have heq : a + ((k + 1 : ℕ) : ℝ) * T = (a + (k : ℝ) * T) + T := by push_cast; ring
      rw [heq, hper, ih]
  have hle_eq : ∀ a b : ℝ, a ≤ b → f b = f a := by
    intro a b hab
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / T)
    have hbk : b ≤ a + (k : ℝ) * T := by
      have h1 : b - a < (k : ℝ) * T := (div_lt_iff₀ hT).1 hk
      linarith
    have h1 : f b ≤ f a := hanti hab
    have h2 : f (a + (k : ℝ) * T) ≤ f b := hanti hbk
    rw [hmul k a] at h2
    exact le_antisymm h1 h2
  intro t
  rcases le_total 0 t with ht | ht
  · exact hle_eq 0 t ht
  · exact (hle_eq t 0 ht).symm

private lemma eq_range_γ₀ {O : Set (Fin 4 → ℝ)} (hO : O ∈ nontrivialPeriodicOrbits H₀) :
    O = Set.range γ₀ := by
  rcases hO with ⟨γ, hode, ⟨T, hT, hper⟩, _, rfl⟩
  have hcoord : ∀ (i : Fin 4) (t : ℝ),
      HasDerivAt (fun s => γ s i) (hamiltonianVF H₀ (γ t) i) t :=
    fun i t => (hasDerivAt_pi_iff.1 (hode t)) i
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => γ s 3)
        (-((γ t 0 ^ 2 + γ t 1 ^ 2 - 1) ^ 2 + γ t 3 ^ 2 + γ t 2 ^ 2)) t := by
    intro t
    simpa [vf_3] using hcoord 3 t
  have hf_anti : Antitone (fun s => γ s 3) := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hf_deriv t).differentiableAt
    · intro t
      rw [(hf_deriv t).deriv]
      nlinarith [sq_nonneg (γ t 0 ^ 2 + γ t 1 ^ 2 - 1), sq_nonneg (γ t 3), sq_nonneg (γ t 2)]
  have hf_const : ∀ t : ℝ, γ t 3 = γ 0 3 :=
    periodic_antitone_const hT (fun t => by rw [hper t]) hf_anti
  have hzero : ∀ t : ℝ, γ t 2 = 0 ∧ γ t 3 = 0 ∧ γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := by
    intro t
    have hc : HasDerivAt (fun s => γ s 3) 0 t := by
      have : (fun s => γ s 3) = fun _ => γ 0 3 := funext hf_const
      rw [this]
      exact hasDerivAt_const t (γ 0 3)
    have huniq := (hf_deriv t).unique hc
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (γ t 0 ^ 2 + γ t 1 ^ 2 - 1),
      sq_nonneg (γ t 3), sq_nonneg (γ t 2)]
  have h0_deriv : ∀ t : ℝ, HasDerivAt (fun s => γ s 0) (γ t 1) t := by
    intro t
    have h := hcoord 0 t
    rw [vf_0, (hzero t).1] at h
    simpa using h
  have h1_deriv : ∀ t : ℝ, HasDerivAt (fun s => γ s 1) (-(γ t 0)) t := by
    intro t
    have h := hcoord 1 t
    rw [vf_1, (hzero t).1] at h
    simpa using h
  let g₁ : ℝ → ℝ := fun t => γ t 0 * Real.cos t - γ t 1 * Real.sin t
  let g₂ : ℝ → ℝ := fun t => γ t 0 * Real.sin t + γ t 1 * Real.cos t
  have hg₁_const : ∀ t : ℝ, g₁ t = γ 0 0 := by
    have hd : ∀ t : ℝ, HasDerivAt g₁ 0 t := by
      intro t
      have h := ((h0_deriv t).mul (Real.hasDerivAt_cos t)).sub
        ((h1_deriv t).mul (Real.hasDerivAt_sin t))
      refine h.congr_deriv ?_
      ring
    intro t
    have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [g₁] using heq
  have hg₂_const : ∀ t : ℝ, g₂ t = γ 0 1 := by
    have hd : ∀ t : ℝ, HasDerivAt g₂ 0 t := by
      intro t
      have h := ((h0_deriv t).mul (Real.hasDerivAt_sin t)).add
        ((h1_deriv t).mul (Real.hasDerivAt_cos t))
      refine h.congr_deriv ?_
      ring
    intro t
    have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [g₂] using heq
  let a : ℝ := γ 0 0
  let b : ℝ := γ 0 1
  have hab : a ^ 2 + b ^ 2 = 1 := (hzero 0).2.2
  let z : ℂ := ⟨a, -b⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]
    have : a * a + (-b) * (-b) = 1 := by nlinarith
    rw [this, Real.sqrt_one]
  let θ₀ : ℝ := z.arg
  have hcos : Real.cos θ₀ = a := by
    have h := Complex.cos_arg (show z ≠ 0 by intro hz; rw [hz, norm_zero] at hz_norm; norm_num at hz_norm)
    simpa [θ₀, hz_norm, z] using h
  have hsin : Real.sin θ₀ = -b := by
    have h := Complex.sin_arg z
    simpa [θ₀, hz_norm, z] using h
  have hγ_eq : ∀ t : ℝ, γ t = γ₀ (t + θ₀) := by
    intro t
    have h1 := hg₁_const t
    have h2 := hg₂_const t
    dsimp only [g₁, g₂] at h1 h2
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hγ0 : γ t 0 = a * Real.cos t + b * Real.sin t := by
      dsimp only [a, b]
      linear_combination Real.cos t * h1 + Real.sin t * h2 - γ t 0 * htrig
    have hγ1 : γ t 1 = b * Real.cos t - a * Real.sin t := by
      dsimp only [a, b]
      linear_combination -Real.sin t * h1 + Real.cos t * h2 - γ t 1 * htrig
    funext i
    fin_cases i
    · change γ t 0 = Real.cos (t + θ₀)
      rw [hγ0, Real.cos_add, hcos, hsin]
      ring
    · change γ t 1 = -Real.sin (t + θ₀)
      rw [hγ1, Real.sin_add, hcos, hsin]
      ring
    · simpa [γ₀] using (hzero t).1
    · simpa [γ₀] using (hzero t).2.1
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + θ₀, (hγ_eq t).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s - θ₀, ?_⟩
    rw [hγ_eq (s - θ₀), sub_add_cancel]

end OMA.P_mo_210996

theorem OMA.solution : type_of% @OMA.S_mo_210996.main := by
  open OMA.S_mo_210996 OMA.P_mo_210996 in
  refine ⟨H₀, ?_, ?_⟩
  · have hsub : nontrivialPeriodicOrbits H₀ ⊆ {Set.range γ₀} :=
      fun O hO => Set.mem_singleton_iff.2 (eq_range_γ₀ hO)
    exact (Set.finite_singleton _).subset hsub
  · exact ⟨Set.range γ₀, γ₀_mem⟩
