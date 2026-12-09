import OMAStatements.S_mo_329934
import Mathlib

theorem OMA.vt_sInf_329934 {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : Set (TopologicalSpace U)) (hS : ∀ τ ∈ S, OMA.S_mo_329934.VectorTopology τ) :
    OMA.S_mo_329934.VectorTopology (sInf S) :=
  ⟨topologicalAddGroup_sInf fun τ hτ => (hS τ hτ).1,
    continuousSMul_sInf fun τ hτ => (hS τ hτ).2.1,
    LocallyConvexSpace.sInf fun τ hτ => (hS τ hτ).2.2⟩

theorem OMA.vt_induced_329934 {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (τ : TopologicalSpace X)
    (hτ : OMA.S_mo_329934.VectorTopology τ) (g : U →ₗ[ℝ] X) :
    OMA.S_mo_329934.VectorTopology (τ.induced g) := by
  obtain ⟨h1, h2, h3⟩ := hτ
  exact ⟨topologicalAddGroup_induced g.toAddMonoidHom, continuousSMul_induced g,
    LocallyConvexSpace.induced g⟩

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  have hj := OMA.vt_sInf_329934 _ (fun τ hτ => hτ.1 : ∀ τ ∈ {τ : TopologicalSpace V |
    OMA.S_mo_329934.VectorTopology τ ∧ ∀ i, @Continuous (E i) V _ τ (j i)},
    OMA.S_mo_329934.VectorTopology τ)
  have hk := OMA.vt_sInf_329934 _ (fun τ hτ => hτ.1 : ∀ τ ∈ {τ : TopologicalSpace W |
    OMA.S_mo_329934.VectorTopology τ ∧ ∀ i, @Continuous (F i) W _ τ (k i)},
    OMA.S_mo_329934.VectorTopology τ)
  refine ⟨hj, hk, ?_⟩
  rw [continuous_iff_le_induced]
  apply sInf_le
  refine ⟨OMA.vt_induced_329934 _ hk g, fun i => ?_⟩
  rw [continuous_induced_rng]
  have he : (g : V → W) ∘ (j i) = (k i) ∘ (f i) := by
    funext x
    exact congrArg (fun φ : E i →ₗ[ℝ] W => φ x) (hcomm i)
  rw [he]
  have hki : @Continuous (F i) W _ (OMA.S_mo_329934.limitTopology k) (k i) := by
    unfold OMA.S_mo_329934.limitTopology
    rw [continuous_sInf_rng]
    intro τ hτ
    exact hτ.2 i
  letI : TopologicalSpace W := OMA.S_mo_329934.limitTopology k
  exact hki.comp (f i).continuous
