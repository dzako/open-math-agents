import OMAStatements.S_mo_307820

/-!
# Minimum of the weighted trigonometric sum on the unit circle

We identify `objective P z` with `(Q.eval z).re` for `Q = weightedPolynomial P`.
Because the unit circle `{w : ℂ | ‖w‖ = 1}` is compact and nonempty, `objective P`
attains its minimum at some `z0` on the unit circle. If `criticalPolynomial Q = 0`,
then `X * Q.derivative = 0`, so `Q` is constant and `1 ∈ candidates Q` achieves the
minimum. Otherwise, differentiating `t ↦ (Q.eval (z0 * Complex.exp (Complex.I * t))).re`
at `t = 0` yields `((X * Q.derivative).eval z0).im = 0`, whence `z0` is a root of
`criticalPolynomial Q` on the unit circle and lies in `candidates Q`.
-/

namespace OMA.P_mo_307820

open scoped BigOperators
open Polynomial OMA.S_mo_307820

private lemma eval_multiset_sum (m : Multiset ℂ[X]) (z : ℂ) :
    m.sum.eval z = (m.map fun r => r.eval z).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Polynomial.eval_add, ih]

private lemma objective_eq_eval (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  rw [eval_multiset_sum, Multiset.map_map]
  congr 1
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  dsimp [Function.comp_def]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, mul_comm z w]
  ring

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma const_of_critical_zero (Q : ℂ[X]) (hcrit : criticalPolynomial Q = 0) :
    Q = C (Q.coeff 0) := by
  let p := X * Q.derivative
  let d := p.natDegree
  have hp0 : p = 0 := by
    by_contra hne
    have hp_coeff0 : p.coeff 0 = 0 := Polynomial.coeff_X_mul_zero Q.derivative
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · exfalso
        have hpc := Polynomial.eq_C_of_natDegree_eq_zero hd0
        rw [hp_coeff0, map_zero] at hpc
        exact hne hpc
      · exact hpos
    have hmul : (X ^ d * p).coeff (2 * d) = p.coeff d := by
      rw [show 2 * d = d + d by ring, Polynomial.coeff_X_pow_mul]
    have hrev : (p.sum fun k c => monomial (d - k) (star c)).coeff (2 * d) = 0 := by
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
      rw [Polynomial.coeff_monomial, if_neg (by omega)]
    have hc : (criticalPolynomial Q).coeff (2 * d) = p.coeff d := by
      change (X ^ d * p - p.sum fun k c => monomial (d - k) (star c)).coeff (2 * d) = p.coeff d
      rw [Polynomial.coeff_sub, hmul, hrev, sub_zero]
    rw [hcrit, Polynomial.coeff_zero] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hc.symm
  have hderiv0 : Q.derivative = 0 := (mul_eq_zero.mp hp0).resolve_left Polynomial.X_ne_zero
  exact Polynomial.eq_C_of_derivative_eq_zero hderiv0

private lemma eval_critical_of_im_zero (Q : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1)
    (him : ((X * Q.derivative).eval z).im = 0) :
    (criticalPolynomial Q).eval z = 0 := by
  let p := X * Q.derivative
  let d := p.natDegree
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hzz : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hstar_z : star z = z⁻¹ := eq_inv_of_mul_eq_one_right hzz
  have him' : (p.eval z).im = 0 := him
  have hp_real : star (p.eval z) = p.eval z := by
    apply Complex.ext
    · simp
    · simp [him']
  have hrev_eval : (p.sum fun k c => monomial (d - k) (star c)).eval z =
      z ^ d * star (p.eval z) := by
    rw [Polynomial.sum_def, eval_finset_sum_poly]
    have hp_eval : p.eval z = ∑ k ∈ p.support, p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum]
      rfl
    rw [hp_eval, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
    rw [Polynomial.eval_monomial, star_mul, star_pow, hstar_z]
    have hpow : z ^ d * (z⁻¹) ^ k = z ^ (d - k) := by
      have hd_eq : z ^ d = z ^ (d - k) * z ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hd_eq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
    calc
      star (p.coeff k) * z ^ (d - k) = star (p.coeff k) * (z ^ d * (z⁻¹) ^ k) := by rw [hpow]
      _ = z ^ d * ((z⁻¹) ^ k * star (p.coeff k)) := by ring
  change (X ^ d * p - p.sum fun k c => monomial (d - k) (star c)).eval z = 0
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    hrev_eval, hp_real, sub_self]

end OMA.P_mo_307820

open scoped BigOperators
open Polynomial OMA.S_mo_307820 OMA.P_mo_307820

/-- For every nonzero `P : ℂ[X]` (in particular when all roots lie in the closed unit disk),
`objective P` attains its minimum over the unit circle at a point in `candidates (weightedPolynomial P)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  intro P _ _
  let Q := weightedPolynomial P
  let S : Set ℂ := {w : ℂ | ‖w‖ = 1}
  have hS_eq : S = Metric.sphere (0 : ℂ) 1 := by
    ext w
    simp [S]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨1, by simp [S]⟩
  have hcont : Continuous (fun z : ℂ => objective P z) := by
    rw [continuous_iff_continuousAt]
    intro z
    have heq : (fun w => objective P w) = (fun w => (Q.eval w).re) := by
      funext w
      exact objective_eq_eval P w
    rw [heq]
    exact Complex.continuous_re.continuousAt.comp (Q.hasDerivAt z).continuousAt
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  by_cases hcrit : criticalPolynomial Q = 0
  · let c0 : ℂ := Q.coeff 0
    have hQconst : Q = C c0 := const_of_critical_zero Q hcrit
    have hconst : ∀ w : ℂ, objective P w = c0.re := by
      intro w
      rw [objective_eq_eval P w]
      change (Q.eval w).re = c0.re
      rw [hQconst, Polynomial.eval_C]
    refine ⟨1, ?_, ⟨⟨1, by simp, rfl⟩, ?_⟩, ?_⟩
    · change (1 : ℂ) ∈ candidates Q
      simp [candidates, hcrit]
    · rintro _ ⟨w, _, rfl⟩
      rw [hconst 1, hconst w]
    · intro w _
      rw [hconst 1, hconst w]
  · have hS_deriv : ∀ t : ℝ, z0 * Complex.exp (Complex.I * (t : ℂ)) ∈ S := by
      intro t
      change ‖z0 * Complex.exp (Complex.I * (t : ℂ))‖ = 1
      rw [norm_mul, hz0_mem, one_mul, Complex.norm_exp]
      simp
    let g : ℝ → ℝ := fun t => (Q.eval (z0 * Complex.exp (Complex.I * (t : ℂ)))).re
    have hg_min : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      change (Q.eval (z0 * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))).re ≤
        (Q.eval (z0 * Complex.exp (Complex.I * (t : ℂ)))).re
      rw [← objective_eq_eval P _, ← objective_eq_eval P _]
      simpa using hz0_min (hS_deriv t)
    have harg : HasDerivAt (fun t : ℝ => z0 * Complex.exp (Complex.I * (t : ℂ)))
        (z0 * Complex.I) 0 := by
      have ht : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
      have hexp0 := (Complex.hasDerivAt_exp (Complex.I * ((0 : ℝ) : ℂ))).scomp (0 : ℝ) ht
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) Complex.I 0 := by
        rw [smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hexp0
        exact hexp0
      simpa using hexp.const_mul z0
    have hQg : HasDerivAt (fun t : ℝ => Q.eval (z0 * Complex.exp (Complex.I * (t : ℂ))))
        ((z0 * Complex.I) * Q.derivative.eval z0) 0 := by
      have h0 : z0 * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = z0 := by simp
      have hQd := Q.hasDerivAt z0
      rw [← h0] at hQd
      have hQg0 := hQd.scomp (0 : ℝ) harg
      rw [smul_eq_mul, h0] at hQg0
      exact hQg0
    have hg_deriv : HasDerivAt g (Complex.reCLM ((z0 * Complex.I) * Q.derivative.eval z0)) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hQg
    have hderiv0 : Complex.reCLM ((z0 * Complex.I) * Q.derivative.eval z0) = 0 := by
      rw [← hg_deriv.deriv]
      exact hg_min.deriv_eq_zero
    have him : ((X * Q.derivative).eval z0).im = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      have hre : (Complex.I * (z0 * Q.derivative.eval z0)).re = 0 := by
        simpa [mul_assoc, mul_left_comm] using hderiv0
      have hneg : -(z0 * Q.derivative.eval z0).im = 0 := by
        simpa [Complex.mul_re] using hre
      linarith
    have heval_crit := eval_critical_of_im_zero Q z0 hz0_mem him
    have hz0_cand : z0 ∈ candidates Q := by
      simp only [candidates, if_neg hcrit, Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨(Polynomial.mem_roots hcrit).mpr heval_crit, hz0_mem⟩
    refine ⟨z0, hz0_cand, ⟨⟨z0, hz0_mem, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hz0_min hw
    · intro w hw
      change w ∈ candidates Q at hw
      simp only [candidates, if_neg hcrit, Finset.mem_filter] at hw
      exact hz0_min hw.2
