import OMAStatements.S_mo_407935

section
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_407935
theorem oma_empty_closed (Y : Scheme) : IsClosedImmersion Y.emptyTo := by
  infer_instance
end

section
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_407935
theorem oma_empty_projective (k : Type) [Field k] : IsProjectiveVarietyOver k Scheme.empty := by
  exact ⟨1, (projectiveSpace k 1).emptyTo, oma_empty_closed _⟩
end

section
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_407935
theorem oma_empty_smooth (Y : Scheme) : Smooth Y.emptyTo := by infer_instance
end

section
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_407935
theorem oma_empty_proper (Y : Scheme) : IsProper Y.emptyTo := by infer_instance
end

open AlgebraicGeometry CategoryTheory MvPolynomial

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry MvPolynomial
lemma mo_X_irrel (k : Type) [Field k] :
    X (R := k) (0 : Fin 2) ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 2) k) := by
  change (GradedRing.projZeroRingHom (homogeneousSubmodule (Fin 2) k)) (X 0) = 0
  simp
  have hx : (X (R := k) (0 : Fin 2)) ∈ homogeneousSubmodule (Fin 2) k 1 := isHomogeneous_X k 0
  let x : homogeneousSubmodule (Fin 2) k 1 := ⟨X 0, hx⟩
  change (DirectSum.decompose _ (x : MvPolynomial (Fin 2) k)) 0 = 0
  rw [DirectSum.decompose_coe]
  simp
  rfl
end

section
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_407935
theorem oma_empty_point_absurd (y : Scheme.empty) : False := by
  let U : Scheme.empty.Opens := ⊥
  let z := (Scheme.emptyTo (U : Scheme)) y
  have hz := U.ι.appLE
  exact z.2
end

open AlgebraicGeometry MvPolynomial OMA.S_mo_407935

theorem core_bridge (k : Type) [Field k] : Nonempty (projectiveSpace k 1) := by
  change Nonempty (ProjectiveSpectrum (homogeneousSubmodule (Fin 2) k))
  refine ⟨⟨⊥, ?_, ?_⟩⟩
  · change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime
    infer_instance
  · intro h
    have hx := h (mo_X_irrel k)
    change X (R := k) (0 : Fin 2) = 0 at hx
    exact X_ne_zero _ hx

open AlgebraicGeometry CategoryTheory OMA.S_mo_407935

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407935.main) := by
  intro h
  let k := AlgebraicClosure (ZMod 2)
  have hc : ringChar k = 2 := ringChar.eq k 2
  let Y := projectiveSpace k 1
  obtain ⟨s, _⟩ := h k Scheme.empty (Scheme.emptyTo Y) (by omega) (oma_empty_projective k) (oma_empty_smooth Y) (oma_empty_proper Y)
  exact oma_empty_point_absurd (s (core_bridge k).some)
