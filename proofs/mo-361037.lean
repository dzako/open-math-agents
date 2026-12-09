import OMAStatements.S_mo_361037

/-!
# Proof for `mo-361037`

On `(0, 1)`, `s ≠ 0` and `1 - s ≠ 0`. For both the Poisson and binomial likelihoods,
multiplying the `k = 1` normalized posterior by the likelihood ratio `w k s / w 1 s`
recovers `(∫ f · w 1)⁻¹ * (f s * w k s)` pointwise on `(0, 1)` (hence `μ`-a.e. for
`μ = volume.restrict (Ioo 0 1)`). Factoring out `(∫ f · w 1)⁻¹ ≠ 0` from both
numerator and denominator yields `post (w k) s`.
-/

namespace OMA.P_mo_361037

open MeasureTheory Set

private lemma ratio_normalize_eq
    (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1)
    (u v : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (r : ℝ → ℝ)
    (hpt : ∀ x ∈ Ioo (0 : ℝ) 1, (u x / c) * r x = c⁻¹ * v x)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    v s / ∫ x, v x ∂μ = ((u s / c) * r s) / ∫ x, (u x / c) * r x ∂μ := by
  have hae : (fun x => (u x / c) * r x) =ᵐ[μ] fun x => c⁻¹ * v x :=
    hμ.mono fun x hx => hpt x hx
  rw [hpt s hs, integral_congr_ae hae, integral_const_mul,
    mul_div_mul_left _ _ (inv_ne_zero hc)]

theorem solution_proof : type_of% @OMA.S_mo_361037.main := by
  intro f
  dsimp only
  have hμ : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · intro lam k _hlam hc s hs
    refine ratio_normalize_eq _ hμ
      (fun x => f x * (Real.exp (-lam * x) * x ^ 1))
      (fun x => f x * (Real.exp (-lam * x) * x ^ k))
      _ hc (fun x => x ^ k / x) ?_ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    rw [pow_one]
    field_simp [hx0]
  · intro n k _hn _hkn hc s hs
    refine ratio_normalize_eq _ hμ
      (fun x => f x * (x ^ 1 * (1 - x) ^ (n - 1)))
      (fun x => f x * (x ^ k * (1 - x) ^ (n - k)))
      _ hc (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) ?_ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : (1 - x) ^ (n - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx.2.ne')
    rw [pow_one]
    field_simp [hx0, hx1]

end OMA.P_mo_361037

theorem OMA.solution : type_of% @OMA.S_mo_361037.main :=
  OMA.P_mo_361037.solution_proof
