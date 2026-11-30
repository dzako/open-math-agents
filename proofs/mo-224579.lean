import OMAStatements.S_mo_224579
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Disproof of `OMA.S_mo_224579.main` (MathOverflow 224579 — Shape-related vector fields).

Counterexample on `S² ⊂ ℝ³`:
* `X(x, y, z) = (-x z, -y z, 1 - z²)` (the height gradient `∇_{S²} z`, with nondegenerate
  hyperbolic zeros at the north and south poles `(0, 0, ±1)`).
* `Y(x, y, z) = (-y, x, 0)` (infinitesimal rotation around the `z`-axis, with the exact same
  singular set `{(0, 0, 1), (0, 0, -1)}`).

Suppose `(U, ψ, N)` parametrizes a smooth embedded surface `M ⊂ ℝ³` diffeomorphic to `S²` with
smooth Gauss unit normal `N` such that `dN_x(X(x)) = dψ_x(Y(x))` for all `x ∈ S²`.
Pulling back via the northern hemisphere chart `σ(u, v) = (u, v, √(1 - u² - v²))` on the open unit
disk `D = {u² + v² < 1}`, set `g = ψ ∘ σ` and `n = N ∘ σ`. On `D`,
  `(-u √(1 - u² - v²)) • ∂₁ n(u, v) + (-v √(1 - u² - v²)) • ∂₂ n(u, v) = (-v) • ∂₁ g(u, v) + u • ∂₂ g(u, v)`.
Setting `v = 0` (resp. `u = 0`), dividing by `u ≠ 0` (resp. `v ≠ 0`), and letting `u, v → 0` yields
  `∂₁ n(0, 0) = -∂₂ g(0, 0)` and `∂₂ n(0, 0) = ∂₁ g(0, 0)`.
Differentiating the orthogonality relations `n · ∂₁ g = 0` along `(0, t)` and `n · ∂₂ g = 0` along
`(t, 0)` at `t = 0` and applying symmetry of mixed second derivatives (`ContDiffAt.isSymmSndFDerivAt`)
gives the Weingarten symmetry `∂₂ n(0, 0) · ∂₁ g(0, 0) = ∂₁ n(0, 0) · ∂₂ g(0, 0)`, whence
  `‖∂₁ g(0, 0)‖² + ‖∂₂ g(0, 0)‖² = 0`,
so `dψ_{(0,0,1)}(1, 0, 0) = ∂₁ g(0, 0) = 0`, contradicting that `ψ` is an immersion on `T_{(0,0,1)} S²`.
-/

namespace OMA.P_mo_224579

open OMA.S_mo_224579 Filter
open scoped ContDiff Topology

private def Xvf (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => match i with
  | 0 => -(x 0 * x 2)
  | 1 => -(x 1 * x 2)
  | 2 => 1 - x 2 ^ 2

private def Yvf (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => match i with
  | 0 => -x 1
  | 1 => x 0
  | 2 => 0

private lemma contDiff_Xvf : ContDiff ℝ ∞ Xvf := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ (0 : Fin 3)).mul (contDiff_apply ℝ ℝ (2 : Fin 3))).neg
  · exact ((contDiff_apply ℝ ℝ (1 : Fin 3)).mul (contDiff_apply ℝ ℝ (2 : Fin 3))).neg
  · exact contDiff_const.sub ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)

private lemma contDiff_Yvf : ContDiff ℝ ∞ Yvf := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).neg
  · exact contDiff_apply ℝ ℝ (0 : Fin 3)
  · exact contDiff_const

private lemma tangent_Xvf : IsTangentToSphere Xvf := by
  intro x hx
  have h1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := hx
  calc
    dot3 x (Xvf x) = x 2 * (1 - (x 0 * x 0 + x 1 * x 1 + x 2 * x 2)) := by
      unfold dot3 Xvf; dsimp only; ring
    _ = 0 := by rw [h1]; ring

private lemma tangent_Yvf : IsTangentToSphere Yvf := by
  intro x _
  unfold dot3 Yvf
  dsimp only
  ring

private lemma zeros_iff : ∀ x ∈ sphere2, Xvf x = 0 ↔ Yvf x = 0 := by
  intro x hx
  have h1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := hx
  constructor
  · intro hX
    have h2 : 1 - x 2 ^ 2 = 0 := by
      simpa [Xvf] using congr_fun hX 2
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [Yvf, hx0, hx1]
  · intro hY
    have hx0 : x 0 = 0 := by
      simpa [Yvf] using congr_fun hY 1
    have hx1 : x 1 = 0 := by
      have h := congr_fun hY 0
      simp only [Yvf, Pi.zero_apply, neg_eq_zero] at h
      exact h
    have hx2 : 1 - x 2 ^ 2 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [Xvf, hx0, hx1, hx2]

-- Northern hemisphere chart `σ(u, v) = (u, v, √(1 - u² - v²))`.
private noncomputable def sigma (p : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => match i with
  | 0 => p.1
  | 1 => p.2
  | 2 => Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)

private def unitDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

private lemma isOpen_unitDisk : IsOpen unitDisk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma zero_mem_unitDisk : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk := by
  simp [unitDisk]

private lemma sigma_mem_sphere2 {p : ℝ × ℝ} (hp : p ∈ unitDisk) : sigma p ∈ sphere2 := by
  have hpos : 0 ≤ 1 - p.1 ^ 2 - p.2 ^ 2 := by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    linarith
  show dot3 (sigma p) (sigma p) = 1
  unfold dot3 sigma
  dsimp only
  rw [Real.mul_self_sqrt hpos]
  ring

private lemma contDiffOn_sigma : ContDiffOn ℝ ∞ sigma unitDisk := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn
  · have hrad : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2) unitDisk :=
      ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)).contDiffOn
    exact hrad.sqrt (fun p hp => by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith)

private lemma fderiv_sigma_apply {p : ℝ × ℝ} (hp : p ∈ unitDisk) (a b : ℝ) :
    fderiv ℝ sigma p (a, b) = fun i => match i with
      | 0 => a
      | 1 => b
      | 2 => (-p.1 * a - p.2 * b) / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := by
  have hdiff : DifferentiableAt ℝ sigma p :=
    (contDiffOn_sigma.differentiableOn (by simp)).differentiableAt (isOpen_unitDisk.mem_nhds hp)
  let c : ℝ → ℝ × ℝ := fun t => (p.1 + t * a, p.2 + t * b)
  have hc0 : c 0 = p := by simp [c]
  have hc_d : HasDerivAt c (a, b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p.1 + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1
    have h2 : HasDerivAt (fun t : ℝ => p.2 + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2
    exact h1.prodMk h2
  have hLHS : HasDerivAt (fun t => sigma (c t)) (fderiv ℝ sigma p (a, b)) 0 := by
    have hdiff' : HasFDerivAt sigma (fderiv ℝ sigma p) (c 0) := by
      rw [hc0]; exact hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hc_d
  have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    linarith
  have hRHS : HasDerivAt (fun t => sigma (c t)) (fun i => match i with
      | 0 => a
      | 1 => b
      | 2 => (-p.1 * a - p.2 * b) / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [sigma, c] using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1
    · simpa [sigma, c] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2
    · have h1 : HasDerivAt (fun t : ℝ => (p.1 + t * a) ^ 2) (2 * p.1 * a) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => p.1 + t * a) a 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1
        have hsq := (hasDerivAt_pow 2 (p.1 + 0 * a)).comp 0 hlin
        have hv : ((2 : ℕ) * (p.1 + 0 * a) ^ (2 - 1)) * a = 2 * p.1 * a := by ring
        rwa [hv] at hsq
      have h2 : HasDerivAt (fun t : ℝ => (p.2 + t * b) ^ 2) (2 * p.2 * b) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => p.2 + t * b) b 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2
        have hsq := (hasDerivAt_pow 2 (p.2 + 0 * b)).comp 0 hlin
        have hv : ((2 : ℕ) * (p.2 + 0 * b) ^ (2 - 1)) * b = 2 * p.2 * b := by ring
        rwa [hv] at hsq
      have hsub : HasDerivAt (fun t : ℝ => 1 - (p.1 + t * a) ^ 2 - (p.2 + t * b) ^ 2)
          (-(2 * p.1 * a) - 2 * p.2 * b) 0 :=
        (h1.const_sub 1).sub h2
      have h0val : (1 - (p.1 + 0 * a) ^ 2 - (p.2 + 0 * b) ^ 2) = 1 - p.1 ^ 2 - p.2 ^ 2 := by ring
      have hsqrt := (Real.hasDerivAt_sqrt (by rw [h0val]; exact hpos.ne')).comp 0 hsub
      have hne : Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hv : 1 / (2 * Real.sqrt (1 - (p.1 + 0 * a) ^ 2 - (p.2 + 0 * b) ^ 2)) *
          (-(2 * p.1 * a) - 2 * p.2 * b) =
          (-p.1 * a - p.2 * b) / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := by
        rw [h0val]
        field_simp [hne]
      change HasDerivAt (fun t : ℝ => Real.sqrt (1 - (p.1 + t * a) ^ 2 - (p.2 + t * b) ^ 2))
        ((-p.1 * a - p.2 * b) / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) 0
      rwa [hv] at hsqrt
  exact hLHS.unique hRHS

private lemma hasDerivAt_dot3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t => dot3 (u t) (v t)) (dot3 u' (v t₀) + dot3 (u t₀) v') t₀ := by
  have hu' : ∀ i : Fin 3, HasDerivAt (fun t => u t i) (u' i) t₀ := hasDerivAt_pi.mp hu
  have hv' : ∀ i : Fin 3, HasDerivAt (fun t => v t i) (v' i) t₀ := hasDerivAt_pi.mp hv
  have hfull := (((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add ((hu' 2).mul (hv' 2))
  have hval : (u' 0 * v t₀ 0 + u t₀ 0 * v' 0) + (u' 1 * v t₀ 1 + u t₀ 1 * v' 1) +
      (u' 2 * v t₀ 2 + u t₀ 2 * v' 2) = dot3 u' (v t₀) + dot3 (u t₀) v' := by
    unfold dot3; ring
  rwa [hval] at hfull

private lemma disproof_main :
    ¬ (∀ (X Y : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
        ContDiff ℝ ∞ X →
        ContDiff ℝ ∞ Y →
        IsTangentToSphere X →
        IsTangentToSphere Y →
        (∀ x ∈ sphere2, X x = 0 ↔ Y x = 0) →
        ∃ (U : Set (Fin 3 → ℝ)) (ψ N : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
          IsEmbeddedSphereWithNormal U ψ N ∧
          ∀ x ∈ sphere2, fderiv ℝ N x (X x) = fderiv ℝ ψ x (Y x)) := by
  intro hmain
  rcases hmain Xvf Yvf contDiff_Xvf contDiff_Yvf tangent_Xvf tangent_Yvf zeros_iff with
    ⟨U, ψ, N, ⟨hU_open, hS_sub, hψ_sm, hN_sm, _, hψ_imm, _, hN_orth⟩, hshape⟩
  let g : ℝ × ℝ → Fin 3 → ℝ := fun p => ψ (sigma p)
  let n : ℝ × ℝ → Fin 3 → ℝ := fun p => N (sigma p)
  have hmaps : Set.MapsTo sigma unitDisk U := fun p hp => hS_sub (sigma_mem_sphere2 hp)
  have hg_sm : ContDiffOn ℝ ∞ g unitDisk := hψ_sm.comp contDiffOn_sigma hmaps
  have hn_sm : ContDiffOn ℝ ∞ n unitDisk := hN_sm.comp contDiffOn_sigma hmaps
  have hg_at : ContDiffAt ℝ ∞ g (0, 0) := hg_sm.contDiffAt (isOpen_unitDisk.mem_nhds zero_mem_unitDisk)
  have hn_at : ContDiffAt ℝ ∞ n (0, 0) := hn_sm.contDiffAt (isOpen_unitDisk.mem_nhds zero_mem_unitDisk)
  have hfderiv_g_eq : ∀ {p : ℝ × ℝ}, p ∈ unitDisk → ∀ v : ℝ × ℝ,
      fderiv ℝ g p v = fderiv ℝ ψ (sigma p) (fderiv ℝ sigma p v) := by
    intro p hp v
    have h1 : DifferentiableAt ℝ ψ (sigma p) :=
      (hψ_sm.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (hmaps hp))
    have h2 : DifferentiableAt ℝ sigma p :=
      (contDiffOn_sigma.differentiableOn (by simp)).differentiableAt (isOpen_unitDisk.mem_nhds hp)
    have hcomp := (h1.hasFDerivAt.comp p h2.hasFDerivAt).fderiv
    exact congr_arg (fun L => L v) hcomp
  have hfderiv_n_eq : ∀ {p : ℝ × ℝ}, p ∈ unitDisk → ∀ v : ℝ × ℝ,
      fderiv ℝ n p v = fderiv ℝ N (sigma p) (fderiv ℝ sigma p v) := by
    intro p hp v
    have h1 : DifferentiableAt ℝ N (sigma p) :=
      (hN_sm.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (hmaps hp))
    have h2 : DifferentiableAt ℝ sigma p :=
      (contDiffOn_sigma.differentiableOn (by simp)).differentiableAt (isOpen_unitDisk.mem_nhds hp)
    have hcomp := (h1.hasFDerivAt.comp p h2.hasFDerivAt).fderiv
    exact congr_arg (fun L => L v) hcomp
  -- Pull back the shape relation `dN(X) = dψ(Y)` onto the unit disk `D`.
  have hpull : ∀ p ∈ unitDisk,
      (-p.1 * Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) • fderiv ℝ n p (1, 0) +
      (-p.2 * Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) • fderiv ℝ n p (0, 1) =
      (-p.2) • fderiv ℝ g p (1, 0) + p.1 • fderiv ℝ g p (0, 1) := by
    intro p hp
    set z : ℝ := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
    have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith
    have hz_ne : z ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hX_eq : Xvf (sigma p) = fderiv ℝ sigma p (-p.1 * z, -p.2 * z) := by
      rw [fderiv_sigma_apply hp]
      ext i
      fin_cases i
      · simp [Xvf, sigma, z]
      · simp [Xvf, sigma, z]
      · simp only [Xvf, sigma]
        have hsq : z ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := Real.sq_sqrt hpos.le
        change 1 - z ^ 2 = (-p.1 * (-p.1 * z) - p.2 * (-p.2 * z)) / z
        field_simp [hz_ne]
        nlinarith
    have hY_eq : Yvf (sigma p) = fderiv ℝ sigma p (-p.2, p.1) := by
      rw [fderiv_sigma_apply hp]
      ext i
      fin_cases i
      · simp [Yvf, sigma]
      · simp [Yvf, sigma]
      · simp only [Yvf]
        have hnum : -p.1 * -p.2 - p.2 * p.1 = 0 := by ring
        rw [hnum, zero_div]
    have hsh := hshape (sigma p) (sigma_mem_sphere2 hp)
    rw [hX_eq, hY_eq, ← hfderiv_n_eq hp, ← hfderiv_g_eq hp] at hsh
    have hv1 : (-p.1 * z, -p.2 * z) = (-p.1 * z) • ((1 : ℝ), (0 : ℝ)) + (-p.2 * z) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hv2 : (-p.2, p.1) = (-p.2) • ((1 : ℝ), (0 : ℝ)) + p.1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv1, hv2, map_add, map_smul, map_smul, map_add, map_smul, map_smul] at hsh
    exact hsh
  -- Continuous derivatives of `n` and `g` at `(0, 0)` to pass to the limit along the axes.
  have h11_le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by decide
  have hfn_cont : ContinuousAt (fderiv ℝ n) (0, 0) :=
    (hn_at.fderiv_right (m := 1) h11_le).continuousAt
  have hfg_cont : ContinuousAt (fderiv ℝ g) (0, 0) :=
    (hg_at.fderiv_right (m := 1) h11_le).continuousAt
  have hdn1_eq : fderiv ℝ n (0, 0) (1, 0) = -fderiv ℝ g (0, 0) (0, 1) := by
    have hev : (fun t : ℝ => (-Real.sqrt (1 - t ^ 2)) • fderiv ℝ n (t, 0) (1, 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (t, 0) (0, 1)) := by
      have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (continuous_id.pow 2) continuous_const
      have hmem : {t : ℝ | t ^ 2 < 1} ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
      have hmemD : (t, (0 : ℝ)) ∈ unitDisk := by simpa [unitDisk] using ht
      have h := hpull (t, 0) hmemD
      simp only [neg_zero, zero_mul, zero_smul, add_zero, zero_add, sq, mul_zero, sub_zero] at h
      have h2 : t • ((-Real.sqrt (1 - t * t)) • fderiv ℝ n (t, 0) (1, 0)) =
          t • fderiv ℝ g (t, 0) (0, 1) := by
        rw [smul_smul]
        have hmul : t * -Real.sqrt (1 - t * t) = -t * Real.sqrt (1 - t * t) := by ring
        rw [hmul]
        exact h
      have h3 := congr_arg (fun w => t⁻¹ • w) h2
      rw [inv_smul_smul₀ hne, inv_smul_smul₀ hne] at h3
      simpa [sq] using h3
    have hL : Tendsto (fun t : ℝ => (-Real.sqrt (1 - t ^ 2)) • fderiv ℝ n (t, 0) (1, 0))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-fderiv ℝ n (0, 0) (1, 0))) := by
      have hc1 : ContinuousAt (fun t : ℝ => -Real.sqrt (1 - t ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).neg.continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => fderiv ℝ n (t, 0) (1, 0)) 0 := by
        have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ n (t, 0)) 0 :=
          ContinuousAt.comp (g := fderiv ℝ n) (f := fun t : ℝ => (t, (0 : ℝ))) hfn_cont
            (continuous_id.prodMk continuous_const).continuousAt
        exact ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((1 : ℝ), (0 : ℝ))).continuous.continuousAt).comp hcomp
      have hprod := (hc1.tendsto.smul hc2.tendsto).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      have h0 : (-Real.sqrt (1 - (0 : ℝ) ^ 2)) • fderiv ℝ n (0, 0) (1, 0) =
          -fderiv ℝ n (0, 0) (1, 0) := by simp
      rwa [h0] at hprod
    have hR : Tendsto (fun t : ℝ => fderiv ℝ g (t, 0) (0, 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ g (0, 0) (0, 1))) := by
      have hc : ContinuousAt (fun t : ℝ => fderiv ℝ g (t, 0) (0, 1)) 0 := by
        have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ g (t, 0)) 0 :=
          ContinuousAt.comp (g := fderiv ℝ g) (f := fun t : ℝ => (t, (0 : ℝ))) hfg_cont
            (continuous_id.prodMk continuous_const).continuousAt
        exact ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp hcomp
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have huniq := tendsto_nhds_unique (hL.congr' hev) hR
    have := congr_arg Neg.neg huniq
    simpa using this
  have hdn2_eq : fderiv ℝ n (0, 0) (0, 1) = fderiv ℝ g (0, 0) (1, 0) := by
    have hev : (fun t : ℝ => (Real.sqrt (1 - t ^ 2)) • fderiv ℝ n (0, t) (0, 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (0, t) (1, 0)) := by
      have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (continuous_id.pow 2) continuous_const
      have hmem : {t : ℝ | t ^ 2 < 1} ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
      have hmemD : ((0 : ℝ), t) ∈ unitDisk := by simpa [unitDisk] using ht
      have h := hpull (0, t) hmemD
      simp only [neg_zero, zero_mul, zero_smul, zero_add, add_zero, sq, mul_zero, sub_zero] at h
      have h2 : (-t) • (Real.sqrt (1 - t * t) • fderiv ℝ n (0, t) (0, 1)) =
          (-t) • fderiv ℝ g (0, t) (1, 0) := by
        rw [smul_smul]
        exact h
      have h3 := congr_arg (fun w => (-t)⁻¹ • w) h2
      rw [inv_smul_smul₀ (neg_ne_zero.mpr hne), inv_smul_smul₀ (neg_ne_zero.mpr hne)] at h3
      simpa [sq] using h3
    have hL : Tendsto (fun t : ℝ => (Real.sqrt (1 - t ^ 2)) • fderiv ℝ n (0, t) (0, 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ n (0, 0) (0, 1))) := by
      have hc1 : ContinuousAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => fderiv ℝ n (0, t) (0, 1)) 0 := by
        have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ n (0, t)) 0 :=
          hfn_cont.comp (continuous_const.prodMk continuous_id).continuousAt
        exact ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp hcomp
      have hprod := (hc1.tendsto.smul hc2.tendsto).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      have h0 : (Real.sqrt (1 - (0 : ℝ) ^ 2)) • fderiv ℝ n (0, 0) (0, 1) =
          fderiv ℝ n (0, 0) (0, 1) := by simp
      rwa [h0] at hprod
    have hR : Tendsto (fun t : ℝ => fderiv ℝ g (0, t) (1, 0))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ g (0, 0) (1, 0))) := by
      have hc : ContinuousAt (fun t : ℝ => fderiv ℝ g (0, t) (1, 0)) 0 := by
        have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ g (0, t)) 0 :=
          hfg_cont.comp (continuous_const.prodMk continuous_id).continuousAt
        exact ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((1 : ℝ), (0 : ℝ))).continuous.continuousAt).comp hcomp
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hL.congr' hev) hR
  -- Orthogonality `dot3 (n p) (fderiv ℝ g p v) = 0` on `D`.
  have horth_D : ∀ p ∈ unitDisk, ∀ v : ℝ × ℝ, dot3 (n p) (fderiv ℝ g p v) = 0 := by
    intro p hp v
    rw [hfderiv_g_eq hp]
    refine hN_orth (sigma p) (sigma_mem_sphere2 hp) (fderiv ℝ sigma p v) ?_
    rw [fderiv_sigma_apply hp v.1 v.2]
    have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith
    have hz_ne : Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold dot3 sigma
    dsimp only
    field_simp [hz_ne]
    ring
  -- Differentiate `dot3 (n (0, t)) (fderiv g (0, t) (1, 0)) = 0` and
  -- `dot3 (n (t, 0)) (fderiv g (t, 0) (0, 1)) = 0` at `t = 0`.
  have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) (0, 0) :=
    (hg_at.fderiv_right (m := 1) h11_le).differentiableAt (by simp)
  have hn_diff : DifferentiableAt ℝ n (0, 0) := hn_at.differentiableAt (by simp)
  have hderiv_axis : ∀ (w v : ℝ × ℝ),
      dot3 (fderiv ℝ n (0, 0) w) (fderiv ℝ g (0, 0) v) +
      dot3 (n (0, 0)) (fderiv ℝ (fderiv ℝ g) (0, 0) w v) = 0 := by
    intro w v
    let c : ℝ → ℝ × ℝ := fun t => t • w
    have hc0 : c 0 = (0, 0) := by ext <;> simp [c]
    have hc_d : HasDerivAt c w 0 := by
      simpa [c] using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hn_d0 : HasFDerivAt n (fderiv ℝ n (0, 0)) (c 0) := by
      rw [hc0]; exact hn_diff.hasFDerivAt
    have hu : HasDerivAt (fun t => n (c t)) (fderiv ℝ n (0, 0) w) 0 :=
      hn_d0.comp_hasDerivAt 0 hc_d
    have hv_fderiv : HasFDerivAt (fun q => fderiv ℝ g q v)
        ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).comp (fderiv ℝ (fderiv ℝ g) (0, 0))) (c 0) := by
      rw [hc0]
      exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).hasFDerivAt.comp (0, 0) hfg_diff.hasFDerivAt
    have hv : HasDerivAt (fun t => fderiv ℝ g (c t) v) (fderiv ℝ (fderiv ℝ g) (0, 0) w v) 0 :=
      hv_fderiv.comp_hasDerivAt 0 hc_d
    have hdot := hasDerivAt_dot3 hu hv
    have hev0 : (fun t => dot3 (n (c t)) (fderiv ℝ g (c t) v)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hmem : c ⁻¹' unitDisk ∈ 𝓝 (0 : ℝ) :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by show unitDisk ∈ 𝓝 (c 0); rw [hc0]; exact isOpen_unitDisk.mem_nhds zero_mem_unitDisk)
      filter_upwards [hmem] with t ht
      exact horth_D (c t) ht v
    have hzero : HasDerivAt (fun t => dot3 (n (c t)) (fderiv ℝ g (c t) v)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0
    simpa [hc0] using hdot.unique hzero
  have heq1 := hderiv_axis (0, 1) (1, 0)
  have heq2 := hderiv_axis (1, 0) (0, 1)
  -- Schwarz symmetry of second derivative of `g` at `(0, 0)`.
  have hsymm : fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) :=
    hg_at.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide) (0, 1) (1, 0)
  rw [hsymm] at heq1
  have hwein : dot3 (fderiv ℝ n (0, 0) (0, 1)) (fderiv ℝ g (0, 0) (1, 0)) =
      dot3 (fderiv ℝ n (0, 0) (1, 0)) (fderiv ℝ g (0, 0) (0, 1)) := by linarith
  rw [hdn2_eq, hdn1_eq] at hwein
  have hneg_dot : ∀ u : Fin 3 → ℝ, dot3 (-u) u = -dot3 u u := fun u => by
    unfold dot3; simp; ring
  rw [hneg_dot] at hwein
  have hsum0 : dot3 (fderiv ℝ g (0, 0) (1, 0)) (fderiv ℝ g (0, 0) (1, 0)) +
      dot3 (fderiv ℝ g (0, 0) (0, 1)) (fderiv ℝ g (0, 0) (0, 1)) = 0 := by linarith
  have hg1_zero : fderiv ℝ g (0, 0) (1, 0) = 0 := by
    unfold dot3 at hsum0
    have hc0 : fderiv ℝ g (0, 0) (1, 0) 0 = 0 := by nlinarith
    have hc1 : fderiv ℝ g (0, 0) (1, 0) 1 = 0 := by nlinarith
    have hc2 : fderiv ℝ g (0, 0) (1, 0) 2 = 0 := by nlinarith
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  -- Contradiction with immersion property at the north pole `(0, 0, 1)`.
  rw [hfderiv_g_eq zero_mem_unitDisk] at hg1_zero
  have hsig_d : fderiv ℝ sigma (0, 0) (1, 0) = fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0 := by
    rw [fderiv_sigma_apply zero_mem_unitDisk]
    ext i
    fin_cases i <;> simp
  rw [hsig_d] at hg1_zero
  have htan : dot3 (sigma (0, 0)) (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0) = 0 := by
    unfold dot3 sigma; simp
  have hv0 := hψ_imm (sigma (0, 0)) (sigma_mem_sphere2 zero_mem_unitDisk) _ htan hg1_zero
  have h10 : (1 : ℝ) = 0 := congr_fun hv0 0
  norm_num at h10

end OMA.P_mo_224579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224579.main) :=
  OMA.P_mo_224579.disproof_main
