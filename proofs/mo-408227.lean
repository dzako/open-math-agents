import OMAStatements.S_mo_408227
import Mathlib

open OMA.S_mo_408227

namespace OMA.P_mo_408227

lemma closure_absorbing {R : Type} [Ring R] {B : Set R}
    (hB : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) (r x : R)
    (hx : x ∈ AddSubgroup.closure B) :
    r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    exact ⟨AddSubgroup.subset_closure (hB r y hy).1, AddSubgroup.subset_closure (hB r y hy).2⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [mul_add, add_mul]; exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
  | neg y _ hy =>
    rw [mul_neg, neg_mul]; exact ⟨neg_mem hy.1, neg_mem hy.2⟩

end OMA.P_mo_408227

open OMA.P_mo_408227 in
theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨fun R _ B => ⟨⟨fun hB => ⟨B, ?_⟩, ?_⟩, closure_absorbing⟩, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, multiples, Set.mem_setOf_eq]
    constructor
    · intro hx; exact ⟨x, hx, 1, 1, by simp⟩
    · rintro ⟨b, hb, r, s, rfl⟩
      exact (hB _ _ (hB r b hb).1).2
  · rintro ⟨C, rfl⟩ r b hb
    simp only [Set.mem_iUnion, multiples, Set.mem_setOf_eq] at hb ⊢
    obtain ⟨c, hc, u, v, rfl⟩ := hb
    exact ⟨⟨c, hc, r * u, v, by noncomm_ring⟩, ⟨c, hc, u, v * r, by noncomm_ring⟩⟩
  · intro K R _ _ _ B hB
    apply le_antisymm
    · let M : Submodule K R :=
        { carrier := AddSubgroup.closure B
          add_mem' := fun ha hb => add_mem ha hb
          zero_mem' := zero_mem _
          smul_mem' := fun c x hx => by
            rw [Algebra.smul_def]
            exact (closure_absorbing hB _ x hx).1 }
      have : Submodule.span K B ≤ M := Submodule.span_le.mpr AddSubgroup.subset_closure
      exact this
    · intro x hx
      exact (AddSubgroup.closure_le (Submodule.span K B).toAddSubgroup).mpr
        Submodule.subset_span hx
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · rintro r b (hb | hb) <;> simp [hb]
    · rw [eq_top_iff]
      intro p _
      have h1 : ((p.1, 0) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inr rfl)
      have h2 : ((0, p.2) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inl rfl)
      have := add_mem h1 h2
      simpa using this
    · intro h
      have : ((1, 1) : ℚ × ℚ) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := h ▸ Set.mem_univ _
      simp at this
