import OMAStatements.S_mo_177630
import Mathlib

/-! All four facts are statements about `insert` on sets: idempotence, commutation, the fact that
`z ∈ insert y x` means `z = y` or `z ∈ x`, and `{x} ≠ x` because no set is a member of itself. -/

theorem OMA.solution : type_of% @OMA.S_mo_177630.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    show insert y.val (insert y.val x.val) = insert y.val x.val
    ext w
    simp only [ZFSet.mem_insert_iff]
    tauto
  · intro x y z
    apply Subtype.ext
    show insert z.val (insert y.val x.val) = insert y.val (insert z.val x.val)
    ext w
    simp only [ZFSet.mem_insert_iff]
    tauto
  · intro x y z h
    have h' : insert z.val (insert y.val x.val) = insert y.val x.val := congrArg Subtype.val h
    have hz : z.val ∈ insert z.val (insert y.val x.val) := ZFSet.mem_insert _ _
    rw [h'] at hz
    rcases ZFSet.mem_insert_iff.mp hz with hzy | hzx
    · right
      exact Subtype.ext hzy
    · left
      apply Subtype.ext
      show insert z.val x.val = x.val
      ext w
      simp only [ZFSet.mem_insert_iff]
      constructor
      · rintro (rfl | hw)
        · exact hzx
        · exact hw
      · exact Or.inr
  · intro x h
    have hx : x.val ∈ (OMA.S_mo_177630.adj OMA.S_mo_177630.zero x).val := ZFSet.mem_insert _ _
    rw [h] at hx
    exact ZFSet.mem_irrefl _ hx
