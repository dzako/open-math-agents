import OMAStatements.S_mo_427457
import Mathlib

/-! Disproof: on `M = ℝ²` with the standard Poisson bracket `{f,g} = ∂₀f ∂₁g - ∂₁f ∂₀g`, take
`H(x,t) = (1-t) x₀ + t x₁`. Antisymmetry gives `{H_t, H₀}₀ = {H₀, H₀}_t = 0` for `t = 0, 1`,
so `∂₁H₀ = ∂₀H₀ = 0` and `H₀` is constant. Then `{H₀, ·}_0 = 0`, while `{x₀, x₁}₀ = 1`. -/

open scoped ContDiff Manifold

namespace MO427457

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev SF := OMA.S_mo_427457.SmoothFun 2 E

noncomputable def pd (i : Fin 2) (g : E → ℝ) : E → ℝ :=
  fun x => fderiv ℝ g x (EuclideanSpace.single i 1)

lemma sf_contDiff (f : SF) : ContDiff ℝ ∞ (f : E → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

lemma diff_of {g : E → ℝ} (hg : ContDiff ℝ ∞ g) : Differentiable ℝ g :=
  hg.differentiable (by simp)

lemma pd_contDiff {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 2) : ContDiff ℝ ∞ (pd i g) := by
  unfold pd
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pd_add {g h : E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin 2) (x : E) :
    pd i (fun y => g y + h y) x = pd i g x + pd i h x := by
  unfold pd
  rw [show (fun y => g y + h y) = g + h from rfl,
    fderiv_add ((diff_of hg) x) ((diff_of hh) x)]
  rfl

lemma pd_sub {g h : E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin 2) (x : E) :
    pd i (fun y => g y - h y) x = pd i g x - pd i h x := by
  unfold pd
  rw [show (fun y => g y - h y) = g - h from rfl,
    fderiv_sub ((diff_of hg) x) ((diff_of hh) x)]
  rfl

lemma pd_mul {g h : E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin 2) (x : E) :
    pd i (fun y => g y * h y) x = pd i g x * h x + g x * pd i h x := by
  unfold pd
  rw [show (fun y => g y * h y) = g * h from rfl,
    fderiv_mul ((diff_of hg) x) ((diff_of hh) x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pd_const_mul {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : Fin 2) (x : E) :
    pd i (fun y => c * g y) x = c * pd i g x := by
  unfold pd
  rw [fderiv_const_mul ((diff_of hg) x)]
  rfl

lemma pd_pd {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 2) (x : E) :
    pd j (pd i g) x = fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  unfold pd
  rw [fderiv_clm_apply ((h1.differentiable (by simp)) x) (differentiableAt_const _)]
  simp

lemma pd_comm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 2) (x : E) :
    pd j (pd i g) x = pd i (pd j g) x := by
  rw [pd_pd hg, pd_pd hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)) _ _

noncomputable def br (g h : E → ℝ) : E → ℝ :=
  fun x => pd 0 g x * pd 1 h x - pd 1 g x * pd 0 h x

lemma br_contDiff {g h : E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (br g h) := by
  unfold br
  exact ((pd_contDiff hg 0).mul (pd_contDiff hh 1)).sub
    ((pd_contDiff hg 1).mul (pd_contDiff hh 0))

lemma pd_br {g h : E → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (k : Fin 2) (x : E) :
    pd k (br g h) x = (pd k (pd 0 g) x * pd 1 h x + pd 0 g x * pd k (pd 1 h) x) -
      (pd k (pd 1 g) x * pd 0 h x + pd 1 g x * pd k (pd 0 h) x) := by
  unfold br
  rw [pd_sub ((pd_contDiff hg 0).mul (pd_contDiff hh 1))
      ((pd_contDiff hg 1).mul (pd_contDiff hh 0)),
    pd_mul (pd_contDiff hg 0) (pd_contDiff hh 1), pd_mul (pd_contDiff hg 1) (pd_contDiff hh 0)]

noncomputable def brS (f g : SF) : SF :=
  ⟨br f g, contMDiff_iff_contDiff.mpr (br_contDiff (sf_contDiff f) (sf_contDiff g))⟩

lemma brS_apply (f g : SF) (x : E) : brS f g x = br f g x := rfl

noncomputable def B0 : SF →ₗ[ℝ] SF →ₗ[ℝ] SF :=
  LinearMap.mk₂ ℝ brS
    (fun f₁ f₂ g => by
      ext x
      simp only [brS_apply, br, ContMDiffMap.coe_add, Pi.add_apply]
      rw [show ((f₁ : E → ℝ) + f₂) = fun y => f₁ y + f₂ y from rfl,
        pd_add (sf_contDiff f₁) (sf_contDiff f₂), pd_add (sf_contDiff f₁) (sf_contDiff f₂)]
      ring)
    (fun c f g => by
      ext x
      simp only [brS_apply, br, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (c • (f : E → ℝ)) = fun y => c * f y from rfl,
        pd_const_mul (sf_contDiff f), pd_const_mul (sf_contDiff f)]
      ring)
    (fun f g₁ g₂ => by
      ext x
      simp only [brS_apply, br, ContMDiffMap.coe_add, Pi.add_apply]
      rw [show ((g₁ : E → ℝ) + g₂) = fun y => g₁ y + g₂ y from rfl,
        pd_add (sf_contDiff g₁) (sf_contDiff g₂), pd_add (sf_contDiff g₁) (sf_contDiff g₂)]
      ring)
    (fun c f g => by
      ext x
      simp only [brS_apply, br, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (c • (g : E → ℝ)) = fun y => c * g y from rfl,
        pd_const_mul (sf_contDiff g), pd_const_mul (sf_contDiff g)]
      ring)

lemma B0_apply (f g : SF) (x : E) : B0 f g x = br f g x := rfl

lemma B0_poisson : OMA.S_mo_427457.IsPoissonBracket 2 E B0 where
  antisymm f g := by
    ext x
    simp only [B0_apply, br, ContMDiffMap.coe_neg, Pi.neg_apply]
    ring
  leibniz f g h := by
    ext x
    simp only [B0_apply, br, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply]
    rw [show ((g : E → ℝ) * h) = fun y => g y * h y from rfl,
      pd_mul (sf_contDiff g) (sf_contDiff h), pd_mul (sf_contDiff g) (sf_contDiff h)]
    ring
  jacobi f g h := by
    ext x
    have hf := sf_contDiff f
    have hg := sf_contDiff g
    have hh := sf_contDiff h
    simp only [B0_apply, ContMDiffMap.coe_add, Pi.add_apply]
    show br f (br g h) x = br (br f g) h x + br g (br f h) x
    simp only [br]
    rw [pd_br hg hh, pd_br hg hh, pd_br hf hg, pd_br hf hg, pd_br hf hh, pd_br hf hh]
    rw [pd_comm hf 0 1, pd_comm hg 0 1, pd_comm hh 0 1]
    ring


noncomputable def X (j : Fin 2) : SF :=
  ⟨fun x => x j, contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff⟩

lemma pd_XS (i j : Fin 2) (x : E) : pd i (X j) x = if j = i then 1 else 0 := by
  have : ((X j : SF) : E → ℝ) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) := rfl
  rw [pd, this, ContinuousLinearMap.fderiv]
  simp

noncomputable def Hfun : E × ℝ → ℝ := fun p => (1 - p.2) * p.1 0 + p.2 * p.1 1

lemma Hfun_smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ Hfun := by
  have h0 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 0) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : E => x 0) from
      contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).comp
        contMDiff_fst
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 1) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : E => x 1) from
      contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).comp
        contMDiff_fst
  have ht : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.2) := contMDiff_snd
  exact ((contMDiff_const.sub ht).mul h0).add (ht.mul h1)

end MO427457

open MO427457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro hmain
  obtain ⟨H₀, B, hB, -, hH⟩ := hmain 2 E B0 B0_poisson Hfun Hfun_smooth
  have h0 : ∀ f, B0 (X 0) f = B 0 H₀ f := hH 0 (X 0) (fun x => by simp [Hfun, X])
  have h1 : ∀ f, B0 (X 1) f = B 1 H₀ f := hH 1 (X 1) (fun x => by simp [Hfun, X])
  have self0 : ∀ t x, B t H₀ H₀ x = 0 := fun t x => by
    have := congrArg (fun F : SF => F x) ((hB t).antisymm H₀ H₀)
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at this
    linarith
  have d1 : ∀ x, pd 1 H₀ x = 0 := fun x => by
    have := self0 0 x
    rw [← h0, B0_apply] at this
    simpa [br, pd_XS] using this
  have d0 : ∀ x, pd 0 H₀ x = 0 := fun x => by
    have := self0 1 x
    rw [← h1, B0_apply] at this
    simpa [br, pd_XS] using this
  have hfd : ∀ x, fderiv ℝ H₀ x = 0 := fun x => by
    ext v
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul]
    have a0 := d0 x
    have a1 := d1 x
    simp only [pd] at a0 a1
    simp [a0, a1]
  have hconst : ∀ x, H₀ x = H₀ 0 := fun x =>
    is_const_of_fderiv_eq_zero (diff_of (sf_contDiff H₀)) hfd x 0
  have hc : H₀ = (H₀ 0) • (1 : SF) := by
    ext x
    simp [hconst x]
  have hlz : ∀ x, B 0 (X 1) 1 x = 0 := fun x => by
    have := congrArg (fun F : SF => F x) ((hB 0).leibniz (X 1) 1 1)
    simp only [mul_one, one_mul, ContMDiffMap.coe_add, Pi.add_apply] at this
    linarith
  have key := congrArg (fun F : SF => F 0) (h0 (X 1))
  rw [hc, map_smul, LinearMap.smul_apply, (hB 0).antisymm 1 (X 1), B0_apply] at key
  have e : (H₀ 0 • -((B 0) (X 1)) 1 : SF) 0 = H₀ 0 * -(B 0 (X 1) 1 0) := rfl
  rw [e, hlz] at key
  simp [br, pd_XS] at key
