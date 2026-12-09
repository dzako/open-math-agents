import OMAStatements.S_mo_292386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hρ hadd
  have hinv : ∀ g : G, g ≠ 1 → g * g = 1 → (↑(ρ g) : Module.End K V) = -(1 : Module.End K V) := by
    intro g hg1 hg2
    obtain ⟨c, k, hck⟩ := hadd g 1
    have hmul : ((↑(ρ g) : Module.End K V) - 1) * ((↑(ρ g) : Module.End K V) + 1) = 0 := by
      have hsq : (↑(ρ g) : Module.End K V) * (↑(ρ g) : Module.End K V) = 1 := by
        rw [← Units.val_mul, ← map_mul, hg2, map_one, Units.val_one]
      calc ((↑(ρ g) : Module.End K V) - 1) * ((↑(ρ g) : Module.End K V) + 1)
          = (↑(ρ g) : Module.End K V) * (↑(ρ g) : Module.End K V) - 1 := by
            noncomm_ring
        _ = 0 := by rw [hsq, sub_self]
    have h1 : (↑(ρ 1) : Module.End K V) = 1 := by simp
    rw [h1] at hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      rw [hck] at hmul
      have hzero : ((↑(ρ g) : Module.End K V) - 1) * (↑(ρ k) : Module.End K V) = 0 := by
        have hsmul : c • (((↑(ρ g) : Module.End K V) - 1) * (↑(ρ k) : Module.End K V)) = 0 := by
          simpa [mul_smul_comm] using hmul
        exact (smul_eq_zero.mp hsmul).resolve_left hc
      have hsub : (↑(ρ g) : Module.End K V) - 1 = 0 := by
        have hright := congrArg (· * (↑((ρ k)⁻¹) : Module.End K V)) hzero
        simpa [mul_assoc, ← Units.val_mul] using hright
      have hreq : ρ g = ρ 1 := by
        apply Units.ext
        rw [h1]
        exact sub_eq_zero.mp hsub
      exact hg1 (hρ hreq)
  intro g h hg1 hh1 hg2 hh2
  have heq : (↑(ρ g) : Module.End K V) = (↑(ρ h) : Module.End K V) := by
    rw [hinv g hg1 hg2, hinv h hh1 hh2]
  exact hρ (Units.ext heq)
