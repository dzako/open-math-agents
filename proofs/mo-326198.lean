import OMAStatements.S_mo_326198
import Mathlib

open MulOpposite in
theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  have hT : ∀ x : L, OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R x := fun x => rfl
  have hB : ∀ x y : L, OMA.S_mo_326198.envelopingBracket R L x y =
      UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
        UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
    intro x y
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    show OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) = _
    rw [hT, LieHom.map_lie, Ring.lie_def]
  refine ⟨fun x => ?_, fun x y u v t => ?_, fun x y z => ?_⟩
  · rw [hB, sub_self]
  · show OMA.S_mo_326198.envelopingBracket R L x y *
        OMA.S_mo_326198.toEnveloping R L
          (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v - TensorAlgebra.ι R v * TensorAlgebra.ι R u)) =
      OMA.S_mo_326198.toEnveloping R L
          ((TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) *
        OMA.S_mo_326198.envelopingBracket R L u v
    rw [hB, hB]
    simp only [map_mul, map_sub, hT]
    noncomm_ring
  · show (OMA.S_mo_326198.envelopingBracket R L x y * OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R z) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R z) * OMA.S_mo_326198.envelopingBracket R L x y) +
      (OMA.S_mo_326198.envelopingBracket R L y z * OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) * OMA.S_mo_326198.envelopingBracket R L y z) +
      (OMA.S_mo_326198.envelopingBracket R L z x * OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) * OMA.S_mo_326198.envelopingBracket R L z x) = 0
    rw [hB, hB, hB, hT, hT, hT]
    noncomm_ring
