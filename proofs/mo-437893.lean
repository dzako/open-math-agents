import OMAStatements.S_mo_437893
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Proof of `OMA.S_mo_437893.main` (MathOverflow 437893 — Strongly constant divergence vector fields).

On the compact 2-torus `T² = ℝ² / (2πℤ)²`, take the standard volume form `Ω₀ = dx ∧ dy` (`ρ₀ ≡ 1`)
and the constant vector field `X = ∂_x = (1, 0)`.
1. `Div_{Ω₀}(X) = 0` everywhere (constant divergence).
2. Both `Y₁ = ∂_y = (0, 1)` and `Y₂ = sin(y) ∂_y = (0, sin y)` are smooth vector fields on `T²`
   commuting with `X` (`[X, Y₁] = [X, Y₂] = 0`).
3. Given ANY smooth volume form `Ω = ρ dx ∧ dy` on `T²`:
   - If `∂_y ρ(p) ≠ 0` at some `p`, then `Div_Ω(Y₁)(p) = ∂_y ρ(p) / ρ(p) ≠ 0`.
   - If `∂_y ρ ≡ 0`, then at `(0, 0)` we have
     `Div_Ω(Y₂)(0, 0) = (∂_y ρ(0, 0) * sin 0 + ρ(0, 0) * cos 0) / ρ(0, 0) = 1 ≠ 0`.
Hence `X` is strongly constant divergence with respect to NO volume form on `T²`.
-/

namespace OMA.P_mo_437893

open OMA.S_mo_437893
open scoped ContDiff

private def ρ₀ : ℝ × ℝ → ℝ := fun _ => 1

private def X₀ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := (fun _ => 1, fun _ => 0)

private def Y₁ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := (fun _ => 0, fun _ => 1)

private noncomputable def Y₂ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := (fun _ => 0, fun p => Real.sin p.2)

private lemma isTorusFun_const (c : ℝ) : IsTorusFun (fun _ : ℝ × ℝ => c) :=
  ⟨contDiff_const, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma isTorusFun_sin_snd : IsTorusFun (fun p : ℝ × ℝ => Real.sin p.2) := by
  refine ⟨Real.contDiff_sin.comp contDiff_snd, fun x y => ⟨rfl, ?_⟩⟩
  exact Real.sin_add_two_pi y

private lemma dx_const (c : ℝ) (p : ℝ × ℝ) : dx (fun _ => c) p = 0 := by
  simp [dx]

private lemma dy_const (c : ℝ) (p : ℝ × ℝ) : dy (fun _ => c) p = 0 := by
  simp [dy]

private lemma dx_snd (g : ℝ → ℝ) (p : ℝ × ℝ) : dx (fun q => g q.2) p = 0 := by
  simp [dx]

private lemma hasDerivAt_snd_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => f (p.1, t)) p.2 := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ => f (p.1, t)) :=
    (hf.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  exact (h1.differentiable (by norm_num)).differentiableAt

end OMA.P_mo_437893

theorem OMA.solution : type_of% @OMA.S_mo_437893.main := by
  open OMA.S_mo_437893 OMA.P_mo_437893 in
  refine ⟨ρ₀, X₀, ⟨isTorusFun_const 1, fun _ => one_ne_zero⟩,
    ⟨isTorusFun_const 1, isTorusFun_const 0⟩, ⟨0, fun p => ?_⟩, ?_⟩
  · simp [divWrt, ρ₀, X₀, dx, dy]
  · intro ρ ⟨hρ_fun, hρ_ne⟩
    by_cases hdy : ∃ p : ℝ × ℝ, dy ρ p ≠ 0
    · rcases hdy with ⟨p, hp⟩
      refine ⟨Y₁, ⟨isTorusFun_const 0, isTorusFun_const 1⟩, ?_, ?_⟩
      · intro q
        simp [X₀, Y₁, dx, dy]
      · intro hall
        have h := hall p
        have hdiv : divWrt ρ Y₁ p = dy ρ p / ρ p := by
          simp [divWrt, Y₁, dx, dy]
        rw [hdiv, div_eq_zero_iff] at h
        rcases h with h1 | h2
        · exact hp h1
        · exact hρ_ne p h2
    · push Not at hdy
      refine ⟨Y₂, ⟨isTorusFun_const 0, isTorusFun_sin_snd⟩, ?_, ?_⟩
      · intro q
        simp [X₀, Y₂, dx, dy]
      · intro hall
        have h := hall (0, 0)
        have hρ_diff : DifferentiableAt ℝ (fun t : ℝ => ρ (0, t)) 0 :=
          hasDerivAt_snd_of_contDiff hρ_fun.1 (0, 0)
        have hmul_d : HasDerivAt (fun t : ℝ => ρ (0, t) * Real.sin t)
            (dy ρ (0, 0) * Real.sin 0 + ρ (0, 0) * Real.cos 0) 0 :=
          hρ_diff.hasDerivAt.mul (Real.hasDerivAt_sin 0)
        have hdy_mul : dy (fun q => ρ q * Y₂.2 q) (0, 0) = ρ (0, 0) := by
          change deriv (fun t : ℝ => ρ (0, t) * Real.sin t) 0 = ρ (0, 0)
          rw [hmul_d.deriv, hdy (0, 0)]
          simp
        have hdx_zero : dx (fun q => ρ q * Y₂.1 q) (0, 0) = 0 := by
          simp [dx, Y₂]
        have hdiv : divWrt ρ Y₂ (0, 0) = 1 := by
          unfold divWrt
          rw [hdx_zero, hdy_mul, zero_add, div_self (hρ_ne (0, 0))]
        rw [hdiv] at h
        norm_num at h
