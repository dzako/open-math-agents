import OMAStatements.S_mo_441060
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have key : ∀ U : Set X,
      OMA.S_mo_441060.hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
    intro U; ext x
    simp only [OMA.S_mo_441060.hit, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨u, hu, hxu⟩; exact ⟨u, hu, (Quotient.sound hxu).symm⟩
    · rintro ⟨u, hu, hux⟩; exact ⟨u, hu, Quotient.exact hux.symm⟩
  have hq := isQuotientMap_quotient_mk' (X := X) (s := R)
  refine ⟨⟨fun h U hU => ?_, fun h U hU => ?_⟩, ⟨fun h C hC => ?_, fun h C hC => ?_⟩,
    fun h => ?_⟩
  · apply hq.isOpen_preimage.mp
    show IsOpen (Quotient.mk R ⁻¹' (Quotient.mk R '' U))
    rw [← key]; exact h U hU
  · rw [key]; exact hq.isOpen_preimage.mpr (h U hU)
  · apply hq.isClosed_preimage.mp
    show IsClosed (Quotient.mk R ⁻¹' (Quotient.mk R '' C))
    rw [← key]; exact h C hC
  · rw [key]; exact hq.isClosed_preimage.mpr (h C hC)
  · refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h x =>
      have e : ({Quotient.mk R x} : Set (Quotient R)) = Quotient.mk R '' {x} := by
        rw [Set.image_singleton]
      rw [e]
      apply hq.isClosed_preimage.mp
      show IsClosed (Quotient.mk R ⁻¹' (Quotient.mk R '' {x}))
      rw [← key]; exact h {x} isClosed_singleton
