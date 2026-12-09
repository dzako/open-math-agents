import OMAStatements.S_mo_462677
import Mathlib

namespace OMA.P_mo_462677

open OMA.S_mo_462677
open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

variable {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def B (φ : G → H →L[ℂ] H) (f g : G →₀ H) : ℂ :=
  f.sum fun s u => g.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

theorem B_add_left (φ : G → H →L[ℂ] H) (f₁ f₂ g : G →₀ H) :
    B φ (f₁ + f₂) g = B φ f₁ g + B φ f₂ g := by
  unfold B
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s u₁ u₂; simp [inner_add_right, Finsupp.sum_add]

theorem B_add_right (φ : G → H →L[ℂ] H) (f g₁ g₂ : G →₀ H) :
    B φ f (g₁ + g₂) = B φ f g₁ + B φ f g₂ := by
  unfold B
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro s _
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t v₁ v₂; simp [inner_add_left]

theorem B_single (φ : G → H →L[ℂ] H) (s t : G) (u v : H) :
    B φ (Finsupp.single s u) (Finsupp.single t v) = ⟪φ (star s * t) v, u⟫_ℂ := by
  simp [B, Finsupp.sum_single_index]

theorem im_zero (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ) (f : G →₀ H) :
    (B φ f f).im = 0 :=
  ((Complex.nonneg_iff.mp (hφ f)).2).symm

theorem herm (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ) (s t : G) (u v : H) :
    ⟪φ (star t * s) u, v⟫_ℂ = (starRingEnd ℂ) ⟪φ (star s * t) v, u⟫_ℂ := by
  have h1 := im_zero φ hφ (Finsupp.single s u + Finsupp.single t v)
  have h2 := im_zero φ hφ (Finsupp.single s u + Finsupp.single t (Complex.I • v))
  have hs := im_zero φ hφ (Finsupp.single s u)
  have ht := im_zero φ hφ (Finsupp.single t v)
  have ht' := im_zero φ hφ (Finsupp.single t (Complex.I • v))
  simp only [B_add_left, B_add_right, Complex.add_im, hs, ht, ht', zero_add, add_zero] at h1 h2
  rw [B_single, B_single] at h1 h2
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_I, Complex.add_im,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_mul, zero_mul, one_mul, zero_add, add_zero] at h2
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

theorem adj (φ : G → H →L[ℂ] H) [CompleteSpace H] (hφ : PositiveDefinite φ) (s t : G) :
    φ (star t * s) = (φ (star s * t)).adjoint := by
  ext u
  refine ext_inner_right ℂ fun v => ?_
  rw [adjoint_inner_left, herm φ hφ s t u v, inner_conj_symm]

theorem hermK (φ : G → H →L[ℂ] H) [CompleteSpace H] (hφ : PositiveDefinite φ) :
    (Matrix.of fun s t : G => φ (star s * t)).IsHermitian := by
  ext i j : 1
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_eq_adjoint,
    ← adj φ hφ j i]

theorem psdK (φ : G → H →L[ℂ] H) [CompleteSpace H] (hφ : PositiveDefinite φ) :
    (Matrix.of fun s t : G => φ (star s * t)).PosSemidef := by
  have tf := RKHS.posSemidef_tfae (𝕜 := ℂ) (K := Matrix.of fun s t : G => φ (star s * t))
  have key := tf.out 2 0
  refine key.mp (And.intro (hermK φ hφ) (fun vv => ?_))
  have h := (Complex.nonneg_iff.mp (hφ vv)).1
  rw [Finsupp.sum_comm] at h
  simpa [Matrix.of_apply] using h

theorem back (φ : G → H →L[ℂ] H) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CompleteSpace H] (V : G → H →L[ℂ] K)
    (hV : ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t) : PositiveDefinite φ := by
  intro f
  simp only [hV, comp_apply, adjoint_inner_left]
  have : (f.sum fun s u => f.sum fun t v => ⟪(V t) v, (V s) u⟫_ℂ) =
      ⟪f.sum fun t v => V t v, f.sum fun s u => V s u⟫_ℂ := by
    rw [Finsupp.inner_sum]
    apply Finsupp.sum_congr
    intro s _
    rw [Finsupp.sum_inner]
  rw [this, Complex.nonneg_iff]
  set W := f.sum fun t v => V t v
  refine ⟨?_, ?_⟩
  · have h0 := inner_self_nonneg (𝕜 := ℂ) (x := W)
    simpa using h0
  · have h0 := inner_self_im (𝕜 := ℂ) W
    simpa using h0.symm

end OMA.P_mo_462677

open OMA.P_mo_462677 in
theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hφ
    have : Fact (Matrix.of fun s t : G => φ (star s * t)).PosSemidef := ⟨psdK φ hφ⟩
    refine ⟨RKHS.OfKernel (Matrix.of fun s t : G => φ (star s * t)), inferInstance,
      inferInstance, inferInstance,
      fun s => RKHS.kerFun (RKHS.OfKernel (Matrix.of fun s t : G => φ (star s * t))) s,
      fun s t => ?_⟩
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel, Matrix.of_apply]
  · rintro ⟨K, _, _, _, V, hV⟩
    exact back φ K V hV
