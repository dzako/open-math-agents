import OMAStatements.S_mo_359364

open OMA.S_mo_359364
open CategoryTheory Abelian

theorem OMA.solution : type_of% @OMA.S_mo_359364.main := by
  intro R _ M
  constructor
  · intro S hS h₁ h₃
    constructor
    · refine subsingleton_of_forall_eq 0 ?_
      intro x
      letI := h₃.1
      obtain ⟨y, hy⟩ :=
        Ext.covariant_sequence_exact₂ M hS x (Subsingleton.elim _ _)
      letI := h₁.1
      rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]
    · refine subsingleton_of_forall_eq 0 ?_
      intro x
      letI := h₁.2
      obtain ⟨y, hy⟩ :=
        Ext.contravariant_sequence_exact₂ hS M x (Subsingleton.elim _ _)
      letI := h₃.2
      rw [← hy, Subsingleton.elim y 0, Ext.comp_zero]
  · intro X Y r h
    constructor
    · refine subsingleton_of_forall_eq 0 ?_
      intro x
      letI := h.1
      have hx : x.comp (Ext.mk₀ r.i) (add_zero 1) = 0 := Subsingleton.elim _ _
      calc
        x = x.comp (Ext.mk₀ (𝟙 X)) (add_zero 1) := (Ext.comp_mk₀_id x).symm
        _ = x.comp (Ext.mk₀ (r.i ≫ r.r)) (add_zero 1) := by rw [r.retract]
        _ = x.comp ((Ext.mk₀ r.i).comp (Ext.mk₀ r.r) (add_zero 0))
            (add_zero 1) := by rw [Ext.mk₀_comp_mk₀]
        _ = (x.comp (Ext.mk₀ r.i) (add_zero 1)).comp (Ext.mk₀ r.r)
            (add_zero 1) :=
          (Ext.comp_assoc x (Ext.mk₀ r.i) (Ext.mk₀ r.r) rfl rfl rfl).symm
        _ = 0 := by rw [hx, Ext.zero_comp]
    · refine subsingleton_of_forall_eq 0 ?_
      intro x
      letI := h.2
      have hx : (Ext.mk₀ r.r).comp x (zero_add 1) = 0 := Subsingleton.elim _ _
      calc
        x = (Ext.mk₀ (𝟙 X)).comp x (zero_add 1) := (Ext.mk₀_id_comp x).symm
        _ = (Ext.mk₀ (r.i ≫ r.r)).comp x (zero_add 1) := by rw [r.retract]
        _ = ((Ext.mk₀ r.i).comp (Ext.mk₀ r.r) (add_zero 0)).comp x
            (zero_add 1) := by rw [Ext.mk₀_comp_mk₀]
        _ = (Ext.mk₀ r.i).comp ((Ext.mk₀ r.r).comp x (zero_add 1))
            (zero_add 1) :=
          Ext.comp_assoc (Ext.mk₀ r.i) (Ext.mk₀ r.r) x rfl rfl rfl
        _ = 0 := by rw [hx, Ext.comp_zero]
