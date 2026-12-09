import OMAStatements.S_mo_235107
import Mathlib

/-!
Nilpotent Higgs fields on a line bundle over a reduced space vanish. At each stalk the bundle is
free of rank one (`line p : M p ≃ R p`), so an endomorphism `f` acts as multiplication by the
scalar `r = e (f (e⁻¹ 1))`, and `fᵏ` acts as `rᵏ`. If `fⁿ = 0` then `rⁿ = 0`, so `r = 0`
because `R p` is reduced, and hence `f = 0`. Thus `germ u = 0 = germ 0`, and injectivity gives
`u = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n hn hnil
  have key : ∀ p (f : Module.End (R p) (M p)), f ^ n = 0 → f = 0 := by
    intro p f hf
    set e := line p
    set r : R p := e (f (e.symm 1)) with hr
    have hfx : ∀ x, e (f x) = r * e x := by
      intro x
      have hx : x = e x • e.symm 1 := by
        rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
      conv_lhs => rw [hx]
      rw [LinearMap.map_smul, LinearEquiv.map_smul, smul_eq_mul, mul_comm]
    have hpow : ∀ k x, e ((f ^ k) x) = r ^ k * e x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ, Module.End.mul_apply, ih, hfx, pow_succ]
        ring
    have hrn : r ^ n = 0 := by
      have := hpow n (e.symm 1)
      rw [hf, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply, mul_one] at this
      exact this.symm
    have hr0 : r = 0 := IsReduced.eq_zero r ⟨n, hrn⟩
    ext x
    apply e.injective
    rw [hfx, hr0, zero_mul, LinearMap.zero_apply, map_zero]
  apply hinj
  rw [h0]
  funext p
  exact key p _ (hnil p)
