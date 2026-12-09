import OMAStatements.S_mo_180789
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  constructor
  · intro hci
    have hpm : IsProper f ∧ Mono f := by
      first
        | exact (IsClosedImmersion.iff_isProper_and_mono f).mp hci
        | exact IsClosedImmersion.iff_isProper_and_mono.mp hci
    have hmono : Mono f := hpm.2
    have huc : UniversallyClosed f := inferInstance
    refine ⟨fun T g₁ g₂ h => (cancel_mono f).mp h, ?_⟩
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact huc.1
  · rintro ⟨hinj, hex⟩
    have hmono : Mono f := ⟨fun g h e => hinj _ e⟩
    have huc : UniversallyClosed f := UniversallyClosed.of_valuativeCriterion f hex
    have hsep : IsSeparated f := inferInstance
    have hproper : IsProper f := {}
    first
      | exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hproper, hmono⟩
      | exact IsClosedImmersion.iff_isProper_and_mono.mpr ⟨hproper, hmono⟩
