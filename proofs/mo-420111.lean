import OMAStatements.S_mo_420111
import Mathlib

/-!
Write `Δ = d δ + δ d`. Since `d² = 0` and `δ² = 0`, `Δ` commutes with `d` and `δ`, so both preserve
the eigenspace `E`. On `E`, `x = μ⁻¹ • Δ x = d (μ⁻¹ • δ x) + μ⁻¹ • δ (d x)`, which gives (c), and
when `d x = 0` it shows `x = d (μ⁻¹ • δ x)` with `μ⁻¹ • δ x ∈ E`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420111.main := by
  intro 𝕜 V _ _ _ d δ hd hδ μ hμ E
  have hE : ∀ x, x ∈ E ↔ d (δ x) + δ (d x) = μ • x := fun x => by
    show x ∈ Module.End.eigenspace (d * δ + δ * d) μ ↔ _
    rw [Module.End.mem_eigenspace_iff]
    exact Iff.rfl
  have ha : ∀ x ∈ E, d x ∈ E := by
    intro x hx
    rw [hE] at hx ⊢
    rw [hd, map_zero, add_zero]
    have h2 := congrArg d hx
    rw [map_add, hd, zero_add, map_smul] at h2
    exact h2
  have hb : ∀ x ∈ E, μ⁻¹ • δ x ∈ E := by
    intro x hx
    rw [hE] at hx ⊢
    have h2 := congrArg δ hx
    rw [map_add, hδ, add_zero, map_smul] at h2
    simp only [map_smul, hδ, smul_zero, map_zero, zero_add]
    rw [h2, smul_comm]
  have hc : ∀ x ∈ E, d (μ⁻¹ • δ x) + μ⁻¹ • δ (d x) = x := by
    intro x hx
    rw [hE] at hx
    rw [map_smul, ← smul_add, hx, inv_smul_smul₀ hμ]
  have hd' : ∀ x ∈ E, d x = 0 ↔ ∃ y ∈ E, d y = x := by
    intro x hx
    constructor
    · intro h0
      refine ⟨μ⁻¹ • δ x, hb x hx, ?_⟩
      rw [hE, h0, map_zero, add_zero] at hx
      rw [map_smul, hx, inv_smul_smul₀ hμ]
    · rintro ⟨y, -, rfl⟩
      exact hd y
  exact ⟨ha, hb, hc, hd'⟩
