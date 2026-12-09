import OMAStatements.S_mo_215026
import Mathlib

open MeasureTheory Set
open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215026.main) := by
  intro h
  let D : ℝ → Submodule ℝ ℝ := fun _ => ⊥
  let F : ℝ × ℝ → ℝ := fun x => x.1 * x.1 + x.2
  have hp : ∀ y : ℝ, ∃ (U : Set ℝ) (p : ℝ → ℝ), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ p U ∧
      ∀ z ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z) ∧
        LinearMap.ker (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z).toLinearMap = D z := by
    intro y
    refine ⟨univ, id, isOpen_univ, mem_univ _, contMDiff_id.contMDiffOn, ?_⟩
    intro z _
    rw [mfderiv_id]
    constructor
    · intro v
      exact ⟨v, rfl⟩
    · show LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (⊥ : Submodule ℝ ℝ)
      exact LinearMap.ker_id
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_fst.mul contMDiff_fst).add contMDiff_snd
  have htr : ∀ x : ℝ × ℝ, LinearMap.range
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x).toLinearMap ⊔ D (F x) = ⊤ := by
    intro x
    have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x :=
      (hF x).mdifferentiableAt (by simp)
    have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun t : ℝ => (x.1, t)) x.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hc := mfderiv_comp x.2 (g := F) (f := fun t : ℝ => (x.1, t)) hFd hi
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F ∘ fun t : ℝ => (x.1, t)) x.2
        (ContinuousLinearMap.id ℝ ℝ) := by
      apply HasFDerivAt.hasMFDerivAt
      exact (hasFDerivAt_id x.2).const_add (x.1 * x.1)
    have h2 := h1.mfderiv.symm.trans hc
    show LinearMap.range
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x).toLinearMap ⊔ ⊥ = ⊤
    rw [sup_bot_eq, LinearMap.range_eq_top]
    intro v
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (x.1, t)) x.2 v, ?_⟩
    exact (DFunLike.congr_fun h2 v).symm
  have key := h ℝ ℝ ℝ ℝ ℝ ℝ ℝ D F hp hF htr (0 : ℝ)
  have hbad : ∀ s : ℝ, ¬ ∀ m : ℝ, LinearMap.range
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) m).toLinearMap ⊔
        D (F (m, s)) = ⊤ := by
    intro s hs
    have hd1 : HasDerivAt (fun x : ℝ => x * x + s) (0 : ℝ) (0 : ℝ) := by
      have h3 : HasDerivAt (fun x : ℝ => x * x) (1 * (0 : ℝ) + (0 : ℝ) * 1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
      have h4 : (1 * (0 : ℝ) + (0 : ℝ) * 1) = 0 := by ring
      rw [h4] at h3
      exact h3.add_const s
    have hd : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (fun x : ℝ => x * x + s) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
      have h5 := hd1.hasFDerivAt
      refine h5.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) (0 : ℝ)
        = (0 : ℝ →L[ℝ] ℝ) :=
      hd.hasMFDerivAt.mfderiv
    have h0 : LinearMap.range
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) (0 : ℝ)).toLinearMap ⊔
          ⊥ = ⊤ := hs 0
    rw [sup_bot_eq, LinearMap.range_eq_top] at h0
    obtain ⟨v, hv⟩ := h0 (1 : ℝ)
    rw [hm] at hv
    exact zero_ne_one (α := ℝ) hv
  have hset : (chartAt ℝ (0 : ℝ)) '' ((chartAt ℝ (0 : ℝ)).source ∩
      {s | ¬ ∀ m : ℝ, LinearMap.range
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) m).toLinearMap ⊔
          D (F (m, s)) = ⊤}) = univ := by
    rw [eq_univ_iff_forall]
    intro s
    refine ⟨s, ⟨?_, hbad s⟩, ?_⟩
    · simp [chartAt_self_eq]
    · simp [chartAt_self_eq]
  rw [hset] at key
  simp at key
