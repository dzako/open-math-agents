import OMAStatements.S_mo_289913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K hI hJ hK hIJ T ⟨_, hJT, hKT⟩ ⟨hIT', _, hKT'⟩
  have memo : ∀ (A : E ≃ₗᵢ[ℝ] E), OMA.S_mo_289913.IsotropicOn A T → ∀ x ∈ T, A x ∈ Tᗮ := by
    intro A hA x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm]
    exact hA x hx u hu
  have hT : ∀ x ∈ T, x = 0 := by
    intro x hx
    have h1 : inner ℝ (K x) (K x) = 0 := by
      have := hIT' (J x) (memo J hJT x hx) (K x) (memo K hKT x hx)
      rwa [hIJ x] at this
    have h2 : K x = 0 := inner_self_eq_zero.mp h1
    have := hK x
    rw [h2, map_zero] at this
    exact (neg_eq_zero.mp this.symm)
  have hall : ∀ x : E, x ∈ Tᗮ := by
    intro x
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [hT u hu, inner_zero_left]
  have h0 : ∀ x : E, x = 0 := by
    intro x
    have h1 : inner ℝ (K x) (K x) = 0 := hKT' x (hall x) (K x) (hall _)
    have h2 : K x = 0 := inner_self_eq_zero.mp h1
    have := hK x
    rw [h2, map_zero] at this
    exact (neg_eq_zero.mp this.symm)
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩
