import OMAStatements.S_mo_162901

/-!
# Proof of MathOverflow 162901 (Related metrics are bi-Lipschitz with the same geodesics)

If `d` and `d₀` are metrics on `X` satisfying `α * defect d₀ x y z ≤ defect d x y z ≤ β * defect d₀ x y z`
for `0 < α ≤ β`, then:
1. Setting `z = x` gives `defect d x y x = 2 * d x y` and `defect d₀ x y x = 2 * d₀ x y`,
   yielding `α * d₀ x y ≤ d x y ≤ β * d₀ x y` upon cancelling `2 > 0`.
2. Nonnegativity of `defect` from the triangle inequality together with `0 < α` gives
   `defect d x y z = 0 ↔ defect d₀ x y z = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ hrel
  rcases hd with ⟨hd_eq, hd_symm, hd_tri⟩
  rcases hd₀ with ⟨hd₀_eq, hd₀_symm, hd₀_tri⟩
  rcases hrel with ⟨hα, _, hbound⟩
  have hdef_d : ∀ x y, OMA.S_mo_162901.defect d x y x = 2 * d x y := by
    intro x y
    dsimp [OMA.S_mo_162901.defect]
    rw [hd_symm y x, (hd_eq x x).mpr rfl, sub_zero, two_mul]
  have hdef_d₀ : ∀ x y, OMA.S_mo_162901.defect d₀ x y x = 2 * d₀ x y := by
    intro x y
    dsimp [OMA.S_mo_162901.defect]
    rw [hd₀_symm y x, (hd₀_eq x x).mpr rfl, sub_zero, two_mul]
  refine ⟨?_, ?_⟩
  · intro x y
    have hxy := hbound x y x
    rw [hdef_d x y, hdef_d₀ x y] at hxy
    constructor
    · have h1 : 2 * (α * d₀ x y) ≤ 2 * d x y := by
        simpa [mul_left_comm] using hxy.1
      exact le_of_mul_le_mul_left h1 (two_pos)
    · have h2 : 2 * d x y ≤ 2 * (β * d₀ x y) := by
        simpa [mul_left_comm] using hxy.2
      exact le_of_mul_le_mul_left h2 (two_pos)
  · intro x y z
    have hnn_d : 0 ≤ OMA.S_mo_162901.defect d x y z := sub_nonneg.mpr (hd_tri x y z)
    have hnn_d₀ : 0 ≤ OMA.S_mo_162901.defect d₀ x y z := sub_nonneg.mpr (hd₀_tri x y z)
    have hxyz := hbound x y z
    constructor
    · intro hz
      have hle : α * OMA.S_mo_162901.defect d₀ x y z ≤ α * 0 := by
        simpa [hz, mul_zero] using hxyz.1
      exact le_antisymm (le_of_mul_le_mul_left hle hα) hnn_d₀
    · intro hz
      have hle : OMA.S_mo_162901.defect d x y z ≤ 0 := by
        simpa [hz, mul_zero] using hxyz.2
      exact le_antisymm hle hnn_d
