import OMAStatements.S_mo_136770

/-!
# Proof for MO 136770: Every continuous circle action on `M_n(ℂ)` is inner

We prove `OMA.S_mo_136770.main`: for every `n : ℕ` and every continuous action
`α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)`, there exists a
continuous group homomorphism `u : Circle →* Matrix.unitaryGroup (Fin n) ℂ` implementing `α`.

Proof outline:
- For `n = 0`, `Matrix (Fin 0) (Fin 0) ℂ` is a subsingleton, so `u = 1` works immediately.
- For `n = m + 1`:
  1. Transfer `t ↦ α (Circle.exp t)` to a continuous one-parameter family `Φ : ℝ → EndV (m + 1)`
     on `Vec (m + 1) = (Fin (m + 1) × Fin (m + 1)) → ℂ`. Integrating `Φ` over a small `[0, δ]`
     yields an invertible operator `B`, whence `HasDerivAt Φ (Φ s * L) s` for all `s : ℝ`.
  2. The corresponding infinitesimal generator `D : Mat (m + 1) →ₗ[ℂ] Mat (m + 1)` is a `ℂ`-linear
     `★`-derivation. Setting `X = ∑ j, D (E j 0) * E 0 j` and `K = (1 / 2 : ℂ) • (X - star X)`
     gives `star K = -K` and `D A = K * A - A * K` for all `A`.
  3. Exponentiating `K` via `(Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)` produces a continuous
     one-parameter unitary subgroup `U : ℝ → Mat (m + 1)` such that
     `α (Circle.exp t) A = U t * A * star (U t)` for all `t : ℝ` and `A`, checked by showing
     `t ↦ Φ (-t) (toVec (U t * A * star (U t)))` has zero derivative.
  4. Since `U (2 * π)` commutes with all matrices and is unitary, `U (2 * π) = lam • 1` with
     `‖lam‖ = 1`. Twisting `U t` by `Complex.exp (-(t * (Complex.arg lam / (2 * π))) * I)` gives
     a `2π`-periodic unitary subgroup `u₀` implementing `α ∘ Circle.exp`, which descends along
     `Circle.exp` via `Complex.arg` to a continuous homomorphism `u : Circle →* unitaryGroup`.
-/

namespace OMA.P_mo_136770

open scoped Topology

noncomputable section

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vec (n : ℕ) := (Fin n × Fin n) → ℂ
private abbrev EndV (n : ℕ) := Vec n →L[ℂ] Vec n
private abbrev EndH (n : ℕ) := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)

private lemma unit_circle_exp_add_int {G : Type*} [Group G] (f : ℝ → G)
    (hf_add : ∀ s t, f (s + t) = f s * f t) (hf_zero : f 0 = 1) (hf_per : f (2 * Real.pi) = 1) :
    ∀ s t : ℝ, Circle.exp s = Circle.exp t → f s = f t := by
  intro s t hst
  have h1 : Complex.exp ((s - t : ℝ) * Complex.I) = 1 := by
    have hc : (Circle.exp s : ℂ) = (Circle.exp t : ℂ) := congrArg Subtype.val hst
    simp only [Circle.coe_exp] at hc
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hst_eq : s - t = (k : ℝ) * (2 * Real.pi) := by
    have hk' : ((s - t : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      exact mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hk)
    exact Complex.ofReal_injective hk'
  have hpow_nat : ∀ (n : ℕ) (x : ℝ), f ((n : ℝ) * x) = (f x) ^ n := by
    intro n x
    induction n with
    | zero => simp [hf_zero]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf_add, ih, pow_succ]
  have hpow : ∀ (z : ℤ) (x : ℝ), f ((z : ℝ) * x) = (f x) ^ z := by
    intro z x
    cases z with
    | ofNat n => simpa using hpow_nat n x
    | negSucc n =>
      have hmul : f (((-(↑(n + 1) : ℝ)) : ℝ) * x) * f ((↑(n + 1) : ℝ) * x) = 1 := by
        rw [← hf_add, ← add_mul]
        simp [hf_zero]
      have hinv : f (((-(↑(n + 1) : ℝ)) : ℝ) * x) = (f ((↑(n + 1) : ℝ) * x))⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul
      rw [Int.cast_negSucc, hinv, hpow_nat (n + 1) x, zpow_negSucc]
  have hs : s = t + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [hs, hf_add, hpow k (2 * Real.pi), hf_per, one_zpow, mul_one]

private lemma circle_exp_arg_eq (ζ : Circle) : Circle.exp (Complex.arg (ζ : ℂ)) = ζ := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  have hn : ‖(ζ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
  have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
  rw [hn, Complex.ofReal_one, one_mul] at h
  exact h

private lemma circle_exp_zero : Circle.exp 0 = 1 := by
  apply Subtype.ext
  simp

private def toVec (n : ℕ) : Mat n ≃ₗ[ℂ] Vec n where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma continuous_toVec (n : ℕ) : Continuous (toVec n) :=
  continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

private def phiFun {n : ℕ} (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n)) (t : ℝ) : EndV n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toVec n (α (Circle.exp t) ((toVec n).symm v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smul] }

private lemma phiFun_zero {n : ℕ} (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n)) : phiFun α 0 = 1 := by
  ext v p
  simp [phiFun]

private lemma phiFun_add {n : ℕ} (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n)) (s t : ℝ) :
    phiFun α (s + t) = phiFun α s * phiFun α t := by
  ext v p
  simp [phiFun, Circle.exp_add, map_mul]

private lemma phiFun_continuous {n : ℕ} (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n))
    (hα : ∀ A : Mat n, Continuous fun ζ : Circle => α ζ A) : Continuous (phiFun α) := by
  let P := Fin n × Fin n
  let assemble : (P → Vec n) →ₗ[ℂ] EndV n :=
    { toFun := fun f =>
        LinearMap.toContinuousLinearMap
          (∑ p : P, (LinearMap.proj (R := ℂ) p).smulRight (f p))
      map_add' := fun f g => by
        ext v q
        simp [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext v q
        simp [Finset.sum_apply, Finset.smul_sum, smul_comm c] }
  have hasm_cont : Continuous assemble := LinearMap.continuous_of_finiteDimensional _
  have heval_cont : Continuous fun t : ℝ => fun p : P =>
      toVec n (α (Circle.exp t) ((toVec n).symm (Pi.single p 1))) := by
    refine continuous_pi fun p => ?_
    exact (continuous_toVec n).comp ((hα _).comp Circle.exp.continuous)
  have hΦ_eq : phiFun α = fun t =>
      assemble (fun p => toVec n (α (Circle.exp t) ((toVec n).symm (Pi.single p 1)))) := by
    funext t
    ext v q
    have hv : v = ∑ p : P, v p • Pi.single p (1 : ℂ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (phiFun α t) v = ∑ p : P, v p • (phiFun α t) (Pi.single p 1) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    have hq := congrFun h1 q
    simpa [assemble, Finset.sum_apply, LinearMap.proj_apply, phiFun] using hq
  rw [hΦ_eq]
  exact hasm_cont.comp heval_cont

private lemma clm_mul_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (A B : E →L[ℂ] E) : (r • A) * B = r • (A * B) := by
  ext v
  rfl

private lemma clm_smul_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (A B : E →L[ℂ] E) : A * (r • B) = r • (A * B) := by
  ext v
  change A (r • B v) = r • A (B v)
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

private lemma clm_mul_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (A B : E →L[ℂ] E) : (c • A) * B = c • (A * B) := by
  ext v
  rfl

private lemma clm_smul_mul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (A B : E →L[ℂ] E) : A * (c • B) = c • (A * B) := by
  ext v
  change A (c • B v) = c • A (B v)
  rw [map_smul]

private lemma one_param_deriv {n : ℕ} (Φ : ℝ → EndV n)
    (hΦ_zero : Φ 0 = 1) (hΦ_add : ∀ s t, Φ (s + t) = Φ s * Φ t) (hΦ_cont : Continuous Φ) :
    ∃ L : EndV n, ∀ s : ℝ, HasDerivAt Φ (Φ s * L) s := by
  let F : ℝ → EndV n := fun b => ∫ t in (0 : ℝ)..b, Φ t
  have hΦ_intable : ∀ a b : ℝ, IntervalIntegrable Φ MeasureTheory.volume a b :=
    fun a b => hΦ_cont.intervalIntegrable a b
  have hF_deriv : ∀ b : ℝ, HasDerivAt F (Φ b) b := fun b =>
    intervalIntegral.integral_hasDerivAt_right
      (hΦ_intable 0 b)
      (hΦ_cont.stronglyMeasurableAtFilter _ _)
      hΦ_cont.continuousAt
  have htend : Filter.Tendsto (fun δ : ℝ => δ⁻¹ • F δ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hd0 : HasDerivAt F 1 0 := hΦ_zero ▸ hF_deriv 0
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hslope' : Filter.Tendsto (fun δ : ℝ => δ⁻¹ • F δ) (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
      simpa [hF0] using hslope
    exact hslope'.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
  have hδ_exists : ∃ δ : ℝ, IsUnit (δ⁻¹ • F δ) ∧ 0 < δ := by
    have hmem : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (δ⁻¹ • F δ) :=
      htend.eventually (Units.isOpen.mem_nhds isUnit_one)
    exact (hmem.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδunit, hδpos⟩ := hδ_exists
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  let B : EndV n := F δ
  let uB : (EndV n)ˣ := hδunit.unit
  let Binv : EndV n := δ⁻¹ • ((uB⁻¹ : (EndV n)ˣ) : EndV n)
  have huB : (uB : EndV n) = δ⁻¹ • F δ := hδunit.unit_spec
  have hB_eq : B = δ • (uB : EndV n) := by
    rw [huB]
    exact (smul_inv_smul₀ hδne (F δ)).symm
  have hBBinv : B * Binv = 1 := by
    rw [hB_eq]
    change (δ • (uB : EndV n)) * (δ⁻¹ • ((uB⁻¹ : (EndV n)ˣ) : EndV n)) = 1
    rw [clm_mul_smul_real, clm_smul_mul_real, smul_smul, mul_inv_cancel₀ hδne, Units.mul_inv, one_smul]
  have hΦ_int : ∀ s : ℝ, Φ s * B = F (s + δ) - F s := by
    intro s
    let mL : EndV n →L[ℝ] EndV n :=
      { toFun := fun T => Φ s * T
        map_add' := fun T S => mul_add (Φ s) T S
        map_smul' := fun r T => clm_smul_mul_real r (Φ s) T
        cont := continuous_const.mul continuous_id }
    have h1 : Φ s * B = ∫ t in (0 : ℝ)..δ, Φ s * Φ t := by
      change mL (∫ t in (0 : ℝ)..δ, Φ t ∂MeasureTheory.volume) =
        ∫ t in (0 : ℝ)..δ, mL (Φ t) ∂MeasureTheory.volume
      exact (mL.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (hΦ_intable 0 δ)).symm
    have h2 : (∫ t in (0 : ℝ)..δ, Φ s * Φ t) = ∫ u in s..(s + δ), Φ u := by
      have hadd : (fun t : ℝ => Φ s * Φ t) = fun t : ℝ => Φ (s + t) := by
        funext t; exact (hΦ_add s t).symm
      rw [hadd, intervalIntegral.integral_comp_add_left Φ s, add_zero]
    have h3 : (∫ u in s..(s + δ), Φ u) = F (s + δ) - F s := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_intable 0 s) (hΦ_intable s (s + δ))
      exact eq_sub_of_add_eq' hadj
    exact h1.trans (h2.trans h3)
  have hΦ_eq_diff : Φ = fun s => (F (s + δ) - F s) * Binv := by
    funext s
    calc
      Φ s = Φ s * (B * Binv) := by rw [hBBinv, mul_one]
      _ = (Φ s * B) * Binv := by rw [mul_assoc]
      _ = (F (s + δ) - F s) * Binv := by rw [hΦ_int s]
  refine ⟨(Φ δ - 1) * Binv, fun s => ?_⟩
  let mR : EndV n →L[ℝ] EndV n :=
    { toFun := fun T => T * Binv
      map_add' := fun T S => add_mul T S Binv
      map_smul' := fun r T => clm_mul_smul_real r T Binv
      cont := continuous_id.mul continuous_const }
  have hshift : HasDerivAt (fun x : ℝ => F (x + δ)) (Φ (s + δ)) s := by
    have hd := (hF_deriv (s + δ)).scomp s ((hasDerivAt_id' s).add_const δ)
    simpa [Function.comp_def] using hd
  have hsub : HasDerivAt (fun x : ℝ => F (x + δ) - F x) (Φ (s + δ) - Φ s) s :=
    hshift.sub (hF_deriv s)
  have hcomp : HasDerivAt (fun x : ℝ => (F (x + δ) - F x) * Binv) ((Φ (s + δ) - Φ s) * Binv) s := by
    simpa [mR, Function.comp_def] using mR.hasFDerivAt.comp_hasDerivAt s hsub
  rw [← hΦ_eq_diff] at hcomp
  have hrhs : (Φ (s + δ) - Φ s) * Binv = Φ s * ((Φ δ - 1) * Binv) := by
    rw [hΦ_add s δ, sub_mul, sub_mul, mul_assoc, one_mul, mul_sub]
  rwa [hrhs] at hcomp

private def stdE (n : ℕ) (i j : Fin n) : Mat n :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

private lemma stdE_mul (n : ℕ) (a b c d : Fin n) :
    stdE n a b * stdE n c d = if b = c then stdE n a d else 0 := by
  ext i j
  simp only [stdE, Matrix.mul_apply, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl]
    have hterm : ∀ r : Fin n,
        (if i = a ∧ r = b then (1 : ℂ) else 0) * (if r = b ∧ j = d then (1 : ℂ) else 0) =
        if r = b then (if i = a ∧ j = d then 1 else 0) else 0 := by
      intro r
      by_cases hrb : r = b <;> by_cases hia : i = a <;> by_cases hjd : j = d <;>
        simp [hrb, hia, hjd]
    simp_rw [hterm]
    simp
  · rw [if_neg hbc]
    simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : i = a ∧ r = b <;> by_cases h2 : r = c ∧ j = d <;> simp_all

private lemma stdE_sum_one (n : ℕ) : ∑ j : Fin n, stdE n j j = (1 : Mat n) := by
  ext i k
  simp only [Matrix.sum_apply, stdE, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ j : Fin n, (if i = j ∧ k = j then (1 : ℂ) else 0) =
      if j = i then (if i = k then 1 else 0) else 0 := by
    intro j
    by_cases h1 : i = j ∧ k = j <;> by_cases hji : j = i <;> by_cases hik : i = k <;>
      simp_all [eq_comm]
  simp_rw [hterm]
  simp

private lemma mat_eq_sum_stdE {n : ℕ} (A : Mat n) :
    A = ∑ a : Fin n, ∑ b : Fin n, A a b • stdE n a b := by
  ext i k
  rw [Matrix.sum_apply]
  have hinner : ∀ a : Fin n,
      (∑ b : Fin n, A a b • stdE n a b) i k = if a = i then A i k else 0 := by
    intro a
    rw [Matrix.sum_apply]
    have hterm : ∀ b : Fin n,
        (A a b • stdE n a b) i k = if b = k then (if a = i then A i k else 0) else 0 := by
      intro b
      simp only [Matrix.smul_apply, stdE, Matrix.of_apply, smul_eq_mul]
      by_cases h1 : i = a <;> by_cases h2 : k = b <;> simp [h1, h2, eq_comm]
    calc
      (∑ b : Fin n, (A a b • stdE n a b) i k)
        = ∑ b : Fin n, if b = k then (if a = i then A i k else 0) else 0 :=
          Finset.sum_congr rfl fun b _ => hterm b
      _ = if a = i then A i k else 0 := by simp
  calc
    A i k = ∑ a : Fin n, if a = i then A i k else 0 := by simp
    _ = ∑ a : Fin n, (∑ b : Fin n, A a b • stdE n a b) i k :=
      (Finset.sum_congr rfl fun a _ => hinner a).symm

private lemma skew_gen_of_derivation (m : ℕ) (D : Mat (m + 1) →ₗ[ℂ] Mat (m + 1))
    (hD_mul : ∀ A B, D (A * B) = D A * B + A * D B)
    (hD_star : ∀ A, D (star A) = star (D A)) :
    ∃ K : Mat (m + 1), star K = -K ∧ ∀ A : Mat (m + 1), D A = K * A - A * K := by
  let E := stdE (m + 1)
  let X : Mat (m + 1) := ∑ j : Fin (m + 1), D (E j 0) * E 0 j
  have hX_basis : ∀ a b : Fin (m + 1), D (E a b) = X * E a b - E a b * X := by
    intro a b
    have h1 : X * E a b = D (E a 0) * E 0 b := by
      rw [Finset.sum_mul]
      calc
        ∑ j : Fin (m + 1), D (E j 0) * E 0 j * E a b
          = ∑ j : Fin (m + 1), D (E j 0) * (E 0 j * E a b) := by
            refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = ∑ j : Fin (m + 1), (if j = a then D (E j 0) * E 0 b else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [stdE_mul (m + 1) 0 j a b]
            by_cases hja : j = a
            · subst hja; simp [E]
            · simp [hja]
        _ = D (E a 0) * E 0 b := by simp
    have h2 : E a b * X = D (E a 0) * E 0 b - D (E a b) := by
      rw [Finset.mul_sum]
      calc
        ∑ j : Fin (m + 1), E a b * (D (E j 0) * E 0 j)
          = ∑ j : Fin (m + 1), (E a b * D (E j 0)) * E 0 j := by
            refine Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
        _ = ∑ j : Fin (m + 1), (D (E a b * E j 0) - D (E a b) * E j 0) * E 0 j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsub : E a b * D (E j 0) = D (E a b * E j 0) - D (E a b) * E j 0 :=
              eq_sub_of_add_eq' (hD_mul (E a b) (E j 0)).symm
            rw [hsub]
        _ = ∑ j : Fin (m + 1), (D (E a b * E j 0) * E 0 j - D (E a b) * (E j 0 * E 0 j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sub_mul, mul_assoc]
        _ = (∑ j : Fin (m + 1), D (E a b * E j 0) * E 0 j) -
              ∑ j : Fin (m + 1), D (E a b) * (E j 0 * E 0 j) := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ j : Fin (m + 1), (if j = b then D (E a 0) * E 0 j else 0)) -
              ∑ j : Fin (m + 1), D (E a b) * E j j := by
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [stdE_mul (m + 1) a b j 0]
              by_cases hbj : b = j
              · subst hbj; simp [E]
              · have hjb : j ≠ b := fun h => hbj h.symm
                simp [hbj, hjb]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [stdE_mul (m + 1) j 0 0 j, if_pos rfl]
        _ = D (E a 0) * E 0 b - D (E a b) := by
            have hb : (∑ j : Fin (m + 1), (if j = b then D (E a 0) * E 0 j else 0)) =
                D (E a 0) * E 0 b := by
              simp [E]
            rw [hb, ← Finset.mul_sum, stdE_sum_one (m + 1), mul_one]
    rw [h1, h2]
    abel
  have hD_X : ∀ A : Mat (m + 1), D A = X * A - A * X := by
    intro A
    conv_lhs => rw [mat_eq_sum_stdE A]
    conv_rhs => rw [mat_eq_sum_stdE A]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_sub, hX_basis a b]
  let K : Mat (m + 1) := ((1 / 2 : ℂ)) • (X - star X)
  refine ⟨K, ?_, fun A => ?_⟩
  · have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    change star ((1 / 2 : ℂ) • (X - star X)) = - ((1 / 2 : ℂ) • (X - star X))
    rw [star_smul, hc, star_sub, star_star, ← smul_neg, neg_sub]
  · have hstarX : star X * A - A * star X = - D A := by
      have hst : star (D (star A)) = star (X * star A - star A * X) := congrArg star (hD_X (star A))
      rw [hD_star, star_star] at hst
      simp only [star_sub, star_mul, star_star] at hst
      rw [hst]
      abel
    have hsum : (X - star X) * A - A * (X - star X) = (2 : ℂ) • D A := by
      have h1 : (X - star X) * A - A * (X - star X) =
          (X * A - A * X) - (star X * A - A * star X) := by
        rw [sub_mul, mul_sub]
        abel
      rw [h1, ← hD_X A, hstarX, sub_neg_eq_add, ← two_smul ℂ (D A)]
    calc
      D A = (1 / 2 : ℂ) • ((2 : ℂ) • D A) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • ((X - star X) * A - A * (X - star X)) := by rw [← hsum]
      _ = K * A - A * K := by
        dsimp [K]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]

private def matToEnd (n : ℕ) : Mat n →ₗ[ℂ] EndH n where
  toFun A := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  map_add' A B := by ext v i; simp [Matrix.toLin'_apply]
  map_smul' c A := by ext v i; simp [Matrix.toLin'_apply]

private def endToMat (n : ℕ) : EndH n →ₗ[ℂ] Mat n where
  toFun T := LinearMap.toMatrix' T.toLinearMap
  map_add' T S := by ext i j; simp [LinearMap.toMatrix'_apply]
  map_smul' c T := by ext i j; simp [LinearMap.toMatrix'_apply]

private lemma matToEnd_one (n : ℕ) : matToEnd n 1 = 1 :=
  ContinuousLinearMap.ext fun v => congrFun (congrArg DFunLike.coe Matrix.toLin'_one) v

private lemma matToEnd_mul (n : ℕ) (A B : Mat n) :
    matToEnd n (A * B) = matToEnd n A * matToEnd n B :=
  ContinuousLinearMap.ext fun v => congrFun (congrArg DFunLike.coe (Matrix.toLin'_mul A B)) v

private lemma endToMat_matToEnd (n : ℕ) (A : Mat n) : endToMat n (matToEnd n A) = A :=
  LinearMap.toMatrix'_toLin' A

private lemma matToEnd_endToMat (n : ℕ) (T : EndH n) : matToEnd n (endToMat n T) = T :=
  ContinuousLinearMap.ext fun v => congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' T.toLinearMap)) v

private lemma endToMat_one (n : ℕ) : endToMat n 1 = 1 := by
  rw [← matToEnd_one n, endToMat_matToEnd]

private lemma endToMat_mul (n : ℕ) (T S : EndH n) :
    endToMat n (T * S) = endToMat n T * endToMat n S := by
  calc
    endToMat n (T * S) = endToMat n (matToEnd n (endToMat n T) * matToEnd n (endToMat n S)) := by
      rw [matToEnd_endToMat, matToEnd_endToMat]
    _ = endToMat n (matToEnd n (endToMat n T * endToMat n S)) := by rw [matToEnd_mul]
    _ = endToMat n T * endToMat n S := endToMat_matToEnd _ _

private lemma commute_exp_smul {n : ℕ} (k : EndH n) (z : ℂ) :
    k * NormedSpace.exp (z • k) = NormedSpace.exp (z • k) * k := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hone : ‖(1 : EndH n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hpow_bound : ∀ m : ℕ, ‖(z • k) ^ m‖ ≤ ‖z • k‖ ^ m := by
    intro m
    induction m with
    | zero => simpa using hone
    | succ m ih =>
      rw [pow_succ, pow_succ]
      calc
        ‖(z • k) ^ m * (z • k)‖ ≤ ‖(z • k) ^ m‖ * ‖z • k‖ := norm_mul_le _ _
        _ ≤ ‖z • k‖ ^ m * ‖z • k‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
  have hs : Summable fun m : ℕ => ((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z • k‖) fun m => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hpow_bound m) (inv_nonneg.mpr (Nat.cast_nonneg _))
  let mL : EndH n →L[ℂ] EndH n :=
    { toFun := fun T => k * T
      map_add' := fun T S => mul_add k T S
      map_smul' := fun c T => clm_smul_mul_complex c k T
      cont := continuous_const.mul continuous_id }
  let mR : EndH n →L[ℂ] EndH n :=
    { toFun := fun T => T * k
      map_add' := fun T S => add_mul T S k
      map_smul' := fun c T => clm_mul_smul_complex c T k
      cont := continuous_id.mul continuous_const }
  have hL : mL (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) =
      ∑' m : ℕ, mL (((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) := mL.map_tsum hs
  have hR : mR (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) =
      ∑' m : ℕ, mR (((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) := mR.map_tsum hs
  change mL (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) =
    mR (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m)
  rw [hL, hR]
  refine tsum_congr fun m => ?_
  change k * (((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) =
    (((Nat.factorial m : ℂ)⁻¹) • (z • k) ^ m) * k
  rw [clm_smul_mul_complex, clm_mul_smul_complex]
  congr 1
  have h1_mul : k * (z • k) = (z • k) * k := by
    rw [clm_smul_mul_complex, clm_mul_smul_complex]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (z • k) m, ← mul_assoc, h1_mul, mul_assoc, ih, ← mul_assoc]

private lemma exp_smul_add_complex {n : ℕ} (k : EndH n) (z w : ℂ) :
    NormedSpace.exp ((z + w) • k) = NormedSpace.exp (z • k) * NormedSpace.exp (w • k) := by
  let a := z + w
  let g : ℂ → EndH n := fun u => NormedSpace.exp (u • k) * NormedSpace.exp ((a - u) • k)
  have hg_deriv : ∀ u : ℂ, HasDerivAt g 0 u := by
    intro u
    have hd1 : HasDerivAt (fun x : ℂ => NormedSpace.exp (x • k))
        (k * NormedSpace.exp (u • k)) u := hasDerivAt_exp_smul_const' k u
    have hd2_base : HasDerivAt (fun x : ℂ => NormedSpace.exp (x • k))
        (k * NormedSpace.exp ((a - u) • k)) (a - u) := hasDerivAt_exp_smul_const' k (a - u)
    have hsub : HasDerivAt (fun x : ℂ => a - x) (-1) u := (hasDerivAt_id' u).const_sub a
    have hd2 : HasDerivAt (fun x : ℂ => NormedSpace.exp ((a - x) • k))
        (-(k * NormedSpace.exp ((a - u) • k))) u := by
      have hc := hd2_base.scomp u hsub
      simpa [Function.comp_def, neg_one_smul] using hc
    have hm := hd1.mul hd2
    have hzero : (k * NormedSpace.exp (u • k)) * NormedSpace.exp ((a - u) • k) +
        NormedSpace.exp (u • k) * (-(k * NormedSpace.exp ((a - u) • k))) = 0 := by
      rw [mul_neg (NormedSpace.exp (u • k)), ← mul_assoc (NormedSpace.exp (u • k)) k _,
        ← commute_exp_smul k u, add_neg_cancel]
    rwa [hzero] at hm
  have hconst : g a = g z :=
    is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
      (fun u => (hg_deriv u).deriv) a z
  have hga : g a = NormedSpace.exp ((z + w) • k) := by
    dsimp [g, a]
    rw [sub_self, zero_smul ℂ k, NormedSpace.exp_zero, mul_one]
  have hgz : g z = NormedSpace.exp (z • k) * NormedSpace.exp (w • k) := by
    simp [g, a, add_sub_cancel_left]
  rw [← hga, hconst, hgz]

private def matExp {n : ℕ} (K : Mat n) (t : ℝ) : Mat n :=
  endToMat n (NormedSpace.exp ((t : ℂ) • matToEnd n K))

private lemma matExp_zero {n : ℕ} (K : Mat n) : matExp K 0 = 1 := by
  dsimp [matExp]
  rw [zero_smul ℂ (matToEnd n K), NormedSpace.exp_zero, endToMat_one]

private lemma matExp_add {n : ℕ} (K : Mat n) (s t : ℝ) :
    matExp K (s + t) = matExp K s * matExp K t := by
  simp only [matExp, Complex.ofReal_add]
  rw [exp_smul_add_complex, endToMat_mul]

private lemma matExp_comm {n : ℕ} (K : Mat n) (t : ℝ) : K * matExp K t = matExp K t * K := by
  calc
    K * matExp K t = endToMat n (matToEnd n K) * endToMat n (NormedSpace.exp ((t : ℂ) • matToEnd n K)) := by
      rw [endToMat_matToEnd]; rfl
    _ = endToMat n (matToEnd n K * NormedSpace.exp ((t : ℂ) • matToEnd n K)) := (endToMat_mul _ _ _).symm
    _ = endToMat n (NormedSpace.exp ((t : ℂ) • matToEnd n K) * matToEnd n K) := by rw [commute_exp_smul]
    _ = matExp K t * K := by rw [endToMat_mul, endToMat_matToEnd]; rfl

private lemma matExp_deriv_entry {n : ℕ} (K : Mat n) (i j : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => matExp K t i j) ((K * matExp K s) i j) s := by
  let k := matToEnd n K
  let evalCLM : EndH n →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T => (endToMat n T) i j
        map_add' := fun T S => by simp [map_add]
        map_smul' := fun c T => by simp [map_smul] }
  have hexpC : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • k))
      (k * NormedSpace.exp ((s : ℂ) • k)) (s : ℂ) := hasDerivAt_exp_smul_const' k (s : ℂ)
  have hcompC : HasDerivAt (fun z : ℂ => evalCLM (NormedSpace.exp (z • k)))
      (evalCLM (k * NormedSpace.exp ((s : ℂ) • k))) (s : ℂ) :=
    evalCLM.hasFDerivAt.comp_hasDerivAt (s : ℂ) hexpC
  have hcompR : HasDerivAt (fun t : ℝ => evalCLM (NormedSpace.exp ((t : ℂ) • k)))
      (evalCLM (k * NormedSpace.exp ((s : ℂ) • k))) s := by
    simpa [Function.comp_def] using HasDerivAt.comp_ofReal hcompC
  have hrhs : evalCLM (k * NormedSpace.exp ((s : ℂ) • k)) = (K * matExp K s) i j := by
    change (endToMat n (k * NormedSpace.exp ((s : ℂ) • k))) i j = (K * matExp K s) i j
    rw [endToMat_mul, endToMat_matToEnd]
    rfl
  rw [hrhs] at hcompR
  exact hcompR

private lemma matExp_cont {n : ℕ} (K : Mat n) : Continuous (matExp K) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun s => (matExp_deriv_entry K i j s).continuousAt

private lemma matExp_unitary {n : ℕ} (K : Mat n) (hK : star K = -K) (t : ℝ) :
    matExp K t ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hfun : (fun r : ℝ => (star (matExp K r) * matExp K r) i j) =
      fun r : ℝ => ∑ p : Fin n, Complex.conjCLE (matExp K r p i) * matExp K r p j := by
    funext r
    simp [Matrix.mul_apply]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (star (matExp K r) * matExp K r) i j) 0 s := by
    intro s
    have hterm : ∀ p : Fin n,
        HasDerivAt (fun r : ℝ => Complex.conjCLE (matExp K r p i) * matExp K r p j)
          (Complex.conjCLE ((K * matExp K s) p i) * matExp K s p j +
            Complex.conjCLE (matExp K s p i) * (K * matExp K s) p j) s := by
      intro p
      have hd1 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s
        (matExp_deriv_entry K p i s)
      exact hd1.mul (matExp_deriv_entry K p j s)
    have hdsum := HasDerivAt.sum (u := Finset.univ) fun p _ => hterm p
    have hzero : (∑ p : Fin n,
          (Complex.conjCLE ((K * matExp K s) p i) * matExp K s p j +
            Complex.conjCLE (matExp K s p i) * (K * matExp K s) p j)) = 0 := by
      have hcalc : (∑ p : Fin n,
          (Complex.conjCLE ((K * matExp K s) p i) * matExp K s p j +
            Complex.conjCLE (matExp K s p i) * (K * matExp K s) p j)) =
          (star (K * matExp K s) * matExp K s + star (matExp K s) * (K * matExp K s)) i j := by
        symm
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
        rfl
      rw [hcalc, star_mul, hK]
      simp [neg_mul, mul_assoc]
    have hsum_fun : (fun r : ℝ => ∑ p : Fin n, Complex.conjCLE (matExp K r p i) * matExp K r p j) =
        ∑ p : Fin n, fun r : ℝ => Complex.conjCLE (matExp K r p i) * matExp K r p j := by
      ext r
      simp
    rw [hfun, hsum_fun]
    rwa [hzero] at hdsum
  have heq := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [matExp_zero] using heq

private lemma matExp_star {n : ℕ} (K : Mat n) (hK : star K = -K) (t : ℝ) :
    star (matExp K t) = matExp K (-t) := by
  have hmul : matExp K (-t) * matExp K t = 1 := by
    rw [← matExp_add, neg_add_cancel, matExp_zero]
  have hright : matExp K t * star (matExp K t) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (matExp_unitary K hK t)
  calc
    star (matExp K t) = 1 * star (matExp K t) := (one_mul _).symm
    _ = (matExp K (-t) * matExp K t) * star (matExp K t) := by rw [hmul]
    _ = matExp K (-t) * (matExp K t * star (matExp K t)) := mul_assoc _ _ _
    _ = matExp K (-t) := by rw [hright, mul_one]

private lemma solve_succ (m : ℕ)
    (α : Circle →* (Mat (m + 1) ≃⋆ₐ[ℂ] Mat (m + 1)))
    (hα : ∀ A : Mat (m + 1), Continuous fun ζ : Circle => α ζ A) :
    ∃ u : Circle →* Matrix.unitaryGroup (Fin (m + 1)) ℂ,
      Continuous u ∧
      ∀ (ζ : Circle) (A : Mat (m + 1)),
        α ζ A = (u ζ : Mat (m + 1)) * A * star (u ζ : Mat (m + 1)) := by
  let Φ := phiFun α
  have hΦ_apply : ∀ t A, Φ t (toVec (m + 1) A) = toVec (m + 1) (α (Circle.exp t) A) :=
    fun _ _ => rfl
  have hΦ_zero : Φ 0 = 1 := phiFun_zero α
  have hΦ_add : ∀ s t, Φ (s + t) = Φ s * Φ t := phiFun_add α
  have hΦ_cont : Continuous Φ := phiFun_continuous α hα
  obtain ⟨L, hΦ_deriv⟩ := one_param_deriv Φ hΦ_zero hΦ_add hΦ_cont
  let D : Mat (m + 1) →ₗ[ℂ] Mat (m + 1) :=
    (toVec (m + 1)).symm.toLinearMap.comp (L.toLinearMap.comp (toVec (m + 1)).toLinearMap)
  have hD_apply : ∀ A : Mat (m + 1), toVec (m + 1) (D A) = L (toVec (m + 1) A) := fun _ => rfl
  have hα_deriv0 : ∀ (A : Mat (m + 1)) (i j : Fin (m + 1)),
      HasDerivAt (fun t : ℝ => α (Circle.exp t) A i j) (D A i j) 0 := by
    intro A i j
    let evalij : EndV (m + 1) →ₗ[ℂ] ℂ :=
      { toFun := fun T => ((toVec (m + 1)).symm (T (toVec (m + 1) A))) i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let evalCLM : EndV (m + 1) →L[ℝ] ℂ := evalij.toContinuousLinearMap.restrictScalars ℝ
    have hd0 : HasDerivAt Φ L 0 := by simpa [hΦ_zero] using hΦ_deriv 0
    convert evalCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0
    all_goals rfl
  have hD_mul : ∀ A B : Mat (m + 1), D (A * B) = D A * B + A * D B := by
    intro A B
    ext i j
    have hdL := hα_deriv0 (A * B) i j
    have hfun : (fun t : ℝ => α (Circle.exp t) (A * B) i j) =
        fun t : ℝ => ∑ r : Fin (m + 1), α (Circle.exp t) A i r * α (Circle.exp t) B r j := by
      funext t
      rw [map_mul, Matrix.mul_apply]
    have hterm : ∀ r : Fin (m + 1),
        HasDerivAt (fun t : ℝ => α (Circle.exp t) A i r * α (Circle.exp t) B r j)
          (D A i r * B r j + A i r * D B r j) 0 := by
      intro r
      convert (hα_deriv0 A i r).mul (hα_deriv0 B r j) using 1
      all_goals first | rfl | (rw [circle_exp_zero, map_one]; rfl)
    have hdR : HasDerivAt
        (fun t : ℝ => ∑ r : Fin (m + 1), α (Circle.exp t) A i r * α (Circle.exp t) B r j)
        (∑ r : Fin (m + 1), (D A i r * B r j + A i r * D B r j)) 0 := by
      have hsum_fun :
          (fun t : ℝ => ∑ r : Fin (m + 1), α (Circle.exp t) A i r * α (Circle.exp t) B r j) =
          ∑ r : Fin (m + 1), fun t : ℝ => α (Circle.exp t) A i r * α (Circle.exp t) B r j := by
        ext t
        simp
      rw [hsum_fun]
      exact HasDerivAt.sum (u := Finset.univ) fun r _ => hterm r
    rw [hfun] at hdL
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hdL.unique hdR
  have hD_star : ∀ A : Mat (m + 1), D (star A) = star (D A) := by
    intro A
    ext i j
    have hdL := hα_deriv0 (star A) i j
    have hfun : (fun t : ℝ => α (Circle.exp t) (star A) i j) =
        fun t : ℝ => Complex.conjCLE (α (Circle.exp t) A j i) := by
      funext t
      rw [map_star]
      rfl
    have hdR : HasDerivAt (fun t : ℝ => Complex.conjCLE (α (Circle.exp t) A j i))
        ((star (D A)) i j) 0 := by
      convert (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hα_deriv0 A j i)
      all_goals rfl
    rw [hfun] at hdL
    exact hdL.unique hdR
  obtain ⟨K, hK_skew, hD_K⟩ := skew_gen_of_derivation m D hD_mul hD_star
  let U := matExp K
  have hα_U : ∀ (s : ℝ) (A : Mat (m + 1)), α (Circle.exp s) A = U s * A * star (U s) := by
    intro s A
    let Ψ : ℝ → Mat (m + 1) := fun t => U t * A * star (U t)
    have hΨ_deriv : ∀ (t : ℝ) (i j : Fin (m + 1)),
        HasDerivAt (fun r : ℝ => Ψ r i j) ((D (Ψ t)) i j) t := by
      intro t i j
      have hfun : (fun r : ℝ => Ψ r i j) =
          fun r : ℝ => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j) := by
        funext r
        have hst : star (U r) = U (-r) := matExp_star K hK_skew r
        simp only [Ψ, hst, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      have hU_neg_deriv : ∀ a b : Fin (m + 1),
          HasDerivAt (fun r : ℝ => U (-r) a b) (-(U (-t) * K) a b) t := by
        intro a b
        have hd := (matExp_deriv_entry K a b (-t)).scomp t (hasDerivAt_neg t)
        rw [matExp_comm K (-t)] at hd
        simpa [Function.comp_def, neg_one_smul] using hd
      have hterm : ∀ p q : Fin (m + 1),
          HasDerivAt (fun r : ℝ => U r i p * (A p q * U (-r) q j))
            (((K * U t) i p * (A p q * U (-t) q j)) +
              (U t i p * (-(A p q * (U (-t) * K) q j)))) t := by
        intro p q
        have hd2 := (hU_neg_deriv q j).const_mul (A p q)
        convert (matExp_deriv_entry K i p t).mul hd2 using 1
        all_goals first | rfl | (dsimp [U]; rw [mul_neg (A p q)])
      have hdsum : HasDerivAt
          (fun r : ℝ => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j))
          (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            (((K * U t) i p * (A p q * U (-t) q j)) +
              (U t i p * (-(A p q * (U (-t) * K) q j))))) t := by
        have hinner : ∀ p : Fin (m + 1), HasDerivAt
            (fun r : ℝ => ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j))
            (∑ q : Fin (m + 1),
              (((K * U t) i p * (A p q * U (-t) q j)) +
                (U t i p * (-(A p q * (U (-t) * K) q j))))) t := by
          intro p
          have hsum_q :
              (fun r : ℝ => ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j)) =
              ∑ q : Fin (m + 1), fun r : ℝ => U r i p * (A p q * U (-r) q j) := by
            ext r; simp
          rw [hsum_q]
          exact HasDerivAt.sum (u := Finset.univ) fun q _ => hterm p q
        have hsum_p :
            (fun r : ℝ => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j)) =
            ∑ p : Fin (m + 1), fun r : ℝ => ∑ q : Fin (m + 1), U r i p * (A p q * U (-r) q j) := by
          ext r; simp
        rw [hsum_p]
        exact HasDerivAt.sum (u := Finset.univ) fun p _ => hinner p
      have hrhs : (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            (((K * U t) i p * (A p q * U (-t) q j)) +
              (U t i p * (-(A p q * (U (-t) * K) q j))))) = (D (Ψ t)) i j := by
        rw [hD_K (Ψ t)]
        have hst : star (U t) = U (-t) := matExp_star K hK_skew t
        simp only [Ψ, hst, Matrix.sub_apply, Matrix.mul_apply,
          Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_neg,
          sub_eq_add_neg, mul_assoc]
        congr 1
        · conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
      rw [hfun]
      rwa [hrhs] at hdsum
    have hV_deriv : ∀ t : ℝ, HasDerivAt (fun r : ℝ => toVec (m + 1) (Ψ r))
        (L (toVec (m + 1) (Ψ t))) t := by
      intro t
      rw [← hD_apply (Ψ t)]
      exact hasDerivAt_pi.mpr fun p => hΨ_deriv t p.1 p.2
    let res : EndV (m + 1) →L[ℝ] (Vec (m + 1) →L[ℝ] Vec (m + 1)) :=
      LinearMap.mkContinuous
        { toFun := fun T => T.restrictScalars ℝ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        fun T => by
          rw [one_mul]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v
    let g : ℝ → Vec (m + 1) := fun r => Φ (-r) (toVec (m + 1) (Ψ r))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hΦ_neg : HasDerivAt (fun r : ℝ => Φ (-r)) (-(Φ (-t) * L)) t := by
        have hd := (hΦ_deriv (-t)).scomp t (hasDerivAt_neg t)
        simpa [Function.comp_def, neg_one_smul] using hd
      have hΦ_negR : HasDerivAt (fun r : ℝ => res (Φ (-r))) (res (-(Φ (-t) * L))) t :=
        res.hasFDerivAt.comp_hasDerivAt t hΦ_neg
      have hclm := hΦ_negR.clm_apply (hV_deriv t)
      have hz : (res (-(Φ (-t) * L))) (toVec (m + 1) (Ψ t)) +
          (res (Φ (-t))) (L (toVec (m + 1) (Ψ t))) = 0 := by
        change -(Φ (-t) (L (toVec (m + 1) (Ψ t)))) + Φ (-t) (L (toVec (m + 1) (Ψ t))) = 0
        exact neg_add_cancel _
      rwa [hz] at hclm
    have hg_const : g s = g 0 :=
      is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
        (fun t => (hg_deriv t).deriv) s 0
    have hleft : Φ s (g s) = toVec (m + 1) (Ψ s) := by
      change (Φ s * Φ (-s)) (toVec (m + 1) (Ψ s)) = toVec (m + 1) (Ψ s)
      rw [← hΦ_add, add_neg_cancel, hΦ_zero]
      rfl
    have hright : Φ s (g 0) = toVec (m + 1) (α (Circle.exp s) A) := by
      have hg0 : g 0 = toVec (m + 1) A := by
        simp [g, hΦ_zero, Ψ, U, matExp_zero]
      rw [hg0, hΦ_apply]
    have hVeq : toVec (m + 1) (Ψ s) = toVec (m + 1) (α (Circle.exp s) A) := by
      rw [← hleft, hg_const, hright]
    exact ((toVec (m + 1)).injective hVeq).symm
  have hper_exp : Circle.exp (2 * Real.pi) = 1 := by
    have hp := Circle.periodic_exp 0
    simp only [zero_add, circle_exp_zero] at hp
    exact hp
  have hZ_comm : ∀ A : Mat (m + 1), U (2 * Real.pi) * A = A * U (2 * Real.pi) := by
    intro A
    have h1 := hα_U (2 * Real.pi) A
    rw [hper_exp, map_one] at h1
    change A = U (2 * Real.pi) * A * star (U (2 * Real.pi)) at h1
    calc
      U (2 * Real.pi) * A = U (2 * Real.pi) * A * 1 := (mul_one _).symm
      _ = U (2 * Real.pi) * A * (star (U (2 * Real.pi)) * U (2 * Real.pi)) := by
        rw [Matrix.mem_unitaryGroup_iff'.mp (matExp_unitary K hK_skew (2 * Real.pi))]
      _ = (U (2 * Real.pi) * A * star (U (2 * Real.pi))) * U (2 * Real.pi) := by
        simp [mul_assoc]
      _ = A * U (2 * Real.pi) := by rw [← h1]
  let Z := U (2 * Real.pi)
  let lam : ℂ := Z 0 0
  have hZ_scalar : Z = lam • (1 : Mat (m + 1)) := by
    ext i j
    have hE := hZ_comm (stdE (m + 1) j 0)
    have hEij := congrFun (congrFun hE i) 0
    simp only [stdE, Matrix.mul_apply, Matrix.of_apply] at hEij
    have hL : (∑ x : Fin (m + 1), U (2 * Real.pi) i x * (if x = j ∧ True then (1 : ℂ) else 0)) =
        U (2 * Real.pi) i j := by
      simp
    have hR : (∑ x : Fin (m + 1), (if i = j ∧ x = 0 then (1 : ℂ) else 0) * U (2 * Real.pi) x 0) =
        if i = j then U (2 * Real.pi) 0 0 else 0 := by
      by_cases hij : i = j <;> simp [hij]
    rw [hL, hR] at hEij
    simpa [Z, lam, Matrix.smul_apply, Matrix.one_apply] using hEij
  have hlam_norm : ‖lam‖ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (matExp_unitary K hK_skew (2 * Real.pi))
    have hu00 := congrFun (congrFun hu 0) 0
    change (star Z * Z) 0 0 = 1 at hu00
    rw [hZ_scalar] at hu00
    simp only [star_smul, star_one, smul_mul_smul_comm, mul_one, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul] at hu00
    have hc : star lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hc] at hu00
    have hsq : ‖lam‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hu00)
    nlinarith [norm_nonneg lam]
  let θ : ℝ := Complex.arg lam
  have hlam_exp : Complex.exp ((θ : ℂ) * Complex.I) = lam := by
    have h := Complex.norm_mul_exp_arg_mul_I lam
    rw [hlam_norm, Complex.ofReal_one, one_mul] at h
    exact h
  let r : ℝ := θ / (2 * Real.pi)
  let U₀ : ℝ → Mat (m + 1) := fun t => Complex.exp (-((t * r : ℝ) : ℂ) * Complex.I) • U t
  have hU₀_unitary : ∀ t : ℝ, U₀ t ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
    intro t
    rw [Matrix.mem_unitaryGroup_iff']
    let c : ℂ := Complex.exp (-((t * r : ℝ) : ℂ) * Complex.I)
    have hc : star c * c = 1 := by
      have hn : ‖c‖ = 1 := by
        simpa [c, neg_mul] using Complex.norm_exp_ofReal_mul_I (-(t * r))
      rw [Complex.star_def, Complex.conj_mul', hn]
      norm_num
    change star (c • U t) * (c • U t) = 1
    rw [star_smul, smul_mul_smul_comm, hc, Matrix.mem_unitaryGroup_iff'.mp (matExp_unitary K hK_skew t),
      one_smul]
  let u₀ : ℝ → Matrix.unitaryGroup (Fin (m + 1)) ℂ := fun t => ⟨U₀ t, hU₀_unitary t⟩
  have hu₀_zero : u₀ 0 = 1 := by
    apply Subtype.ext
    simp [u₀, U₀, U, matExp_zero]
  have hu₀_add : ∀ s t : ℝ, u₀ (s + t) = u₀ s * u₀ t := by
    intro s t
    apply Subtype.ext
    change U₀ (s + t) = U₀ s * U₀ t
    dsimp [U₀, U]
    rw [matExp_add, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hu₀_per : u₀ (2 * Real.pi) = 1 := by
    apply Subtype.ext
    simp only [u₀, U₀, OneMemClass.coe_one]
    have htr : (2 * Real.pi) * r = θ := by
      dsimp [r]
      field_simp [Real.pi_ne_zero]
    rw [htr]
    change Complex.exp (-(θ : ℂ) * Complex.I) • Z = 1
    rw [hZ_scalar, smul_smul, ← hlam_exp, ← Complex.exp_add]
    have h0 : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hu₀_cont : Continuous u₀ := by
    refine continuous_induced_rng.mpr ?_
    have hsc : Continuous fun t : ℝ => Complex.exp (-((t * r : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul_const r)).neg).mul_const Complex.I)
    exact hsc.smul (matExp_cont K)
  let uFun : Circle → Matrix.unitaryGroup (Fin (m + 1)) ℂ := fun ζ => u₀ (Complex.arg (ζ : ℂ))
  have huFun_exp : ∀ t : ℝ, uFun (Circle.exp t) = u₀ t := fun t =>
    unit_circle_exp_add_int u₀ hu₀_add hu₀_zero hu₀_per _ t (circle_exp_arg_eq _)
  let u : Circle →* Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
    { toFun := uFun
      map_one' := by
        rw [← circle_exp_zero, huFun_exp, hu₀_zero]
      map_mul' := fun ζ₁ ζ₂ => by
        rw [← circle_exp_arg_eq ζ₁, ← circle_exp_arg_eq ζ₂, ← Circle.exp_add]
        simp only [huFun_exp, circle_exp_arg_eq]
        exact hu₀_add _ _ }
  have hu_cont_one : ContinuousAt u (1 : Circle) := by
    have harg : ContinuousAt Complex.arg ((1 : Circle) : ℂ) :=
      Complex.continuousAt_arg (Or.inl zero_lt_one)
    exact (hu₀_cont.continuousAt).comp (harg.comp continuous_subtype_val.continuousAt)
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro ζ₀
    have heq : (u : Circle → Matrix.unitaryGroup (Fin (m + 1)) ℂ) =
        fun ζ => u ζ₀ * u (ζ₀⁻¹ * ζ) := by
      funext ζ
      rw [← map_mul, mul_inv_cancel_left]
    rw [heq]
    have hmul : ContinuousAt (fun x : Matrix.unitaryGroup (Fin (m + 1)) ℂ => u ζ₀ * x) (u 1) :=
      (continuous_const_mul _).continuousAt
    have hshift : ContinuousAt (fun ζ : Circle => ζ₀⁻¹ * ζ) ζ₀ :=
      (continuous_const_mul _).continuousAt
    have hcomp : ContinuousAt (fun ζ : Circle => u (ζ₀⁻¹ * ζ)) ζ₀ :=
      hu_cont_one.comp_of_eq hshift (inv_mul_cancel ζ₀)
    exact hmul.comp_of_eq hcomp (by simp)
  refine ⟨u, hu_cont, fun ζ A => ?_⟩
  rw [← circle_exp_arg_eq ζ, hα_U]
  change (U (Complex.arg (ζ : ℂ)) * A * star (U (Complex.arg (ζ : ℂ)))) =
    (u (Circle.exp (Complex.arg (ζ : ℂ))) : Mat (m + 1)) * A *
      star (u (Circle.exp (Complex.arg (ζ : ℂ))) : Mat (m + 1))
  have heq_u : (u (Circle.exp (Complex.arg (ζ : ℂ))) : Mat (m + 1)) =
      U₀ (Complex.arg (ζ : ℂ)) := by
    change (uFun (Circle.exp (Complex.arg (ζ : ℂ))) : Mat (m + 1)) = _
    rw [huFun_exp]
  rw [heq_u]
  let c : ℂ := Complex.exp (-((Complex.arg (ζ : ℂ) * r : ℝ) : ℂ) * Complex.I)
  have hc : c * star c = 1 := by
    have hn : ‖c‖ = 1 := by
      simpa [c, neg_mul] using Complex.norm_exp_ofReal_mul_I (-(Complex.arg (ζ : ℂ) * r))
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hn]
    norm_num
  change U (Complex.arg (ζ : ℂ)) * A * star (U (Complex.arg (ζ : ℂ))) =
    (c • U (Complex.arg (ζ : ℂ))) * A * star (c • U (Complex.arg (ζ : ℂ)))
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (star c) c, hc, one_smul]

end

end OMA.P_mo_136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  intro n α hα
  cases n with
  | zero =>
    refine ⟨1, continuous_const, fun ζ A => ?_⟩
    exact Subsingleton.elim _ _
  | succ m =>
    exact OMA.P_mo_136770.solve_succ m α hα
