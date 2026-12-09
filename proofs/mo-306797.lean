import OMAStatements.S_mo_306797
import Mathlib

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6

/-!
The registered question allows weight zero. The proof below uses that case.
There is also a positive-weight example for the displayed prime-index question
in MathOverflow 306797: the oldform Δ(2z) on Γ₁(2) has integral Fourier series
q² ∏_{m≥1}(1−q^{2m})²⁴. All coefficients at odd prime indices vanish.
The Lean proof uses only the constant form.
-/

open CongruenceSubgroup UpperHalfPlane OMA.S_mo_306797

/-- The constant modular form has coefficient one at zero and vanishing
coefficients at every positive index. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro claimed
  apply claimed 1 0 (by decide)
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro zero
    have h := congrArg (fun f : ModularForm (Gamma1 1) 0 => f UpperHalfPlane.I) zero
    simp [ModularForm.one_coe_eq_one] at h
  · intro n
    rw [ModularForm.qExpansion_one]
    cases n <;> simp
  · refine ⟨1, ?_⟩
    intro p _ prime
    simp [prime.ne_zero]
