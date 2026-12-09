import OMAStatements.S_mo_366376
import Mathlib

namespace OMA.Aux366376

theorem xmem_row {I : LowerSet (Fin 2)} {x : Fin 2} :
    x ∈ OMA.S_mo_366376.row I ↔ ∃ m, Minimal (fun y => y ∉ I) m ∧ x ≤ m := by
  simp only [OMA.S_mo_366376.row, mem_lowerClosure, Set.mem_setOf_eq]

theorem xmem_star {a b : LowerSet (Fin 2)} {x : Fin 2} :
    x ∈ OMA.S_mo_366376.star a b ↔ (x ∈ a ∨ x ∈ b) ∧ x ∈ OMA.S_mo_366376.row (a ⊓ b) := by
  simp only [OMA.S_mo_366376.star, LowerSet.mem_inf_iff, LowerSet.mem_sup_iff]

theorem xzero_row_a {I : LowerSet (Fin 2)} (h : (0 : Fin 2) ∉ I) :
    (0 : Fin 2) ∈ OMA.S_mo_366376.row I :=
  xmem_row.mpr ⟨0, ⟨h, fun y _ _ => Fin.zero_le y⟩, le_rfl⟩

theorem xzero_row_b {I : LowerSet (Fin 2)} (h0 : (0 : Fin 2) ∈ I) (h1 : (1 : Fin 2) ∉ I) :
    (0 : Fin 2) ∈ OMA.S_mo_366376.row I := by
  refine xmem_row.mpr ⟨1, ⟨h1, ?_⟩, Fin.zero_le 1⟩
  intro y hy _
  revert hy
  fin_cases y
  · intro hy
    exact absurd h0 hy
  · intro _
    first
      | exact le_rfl
      | decide

theorem xone_row {I : LowerSet (Fin 2)} (h : (1 : Fin 2) ∈ OMA.S_mo_366376.row I) :
    (0 : Fin 2) ∈ I ∧ (1 : Fin 2) ∉ I := by
  obtain ⟨m, hm, h1m⟩ := xmem_row.mp h
  have hm1 : m = 1 := by
    revert h1m
    fin_cases m
    · intro h1m
      exact absurd h1m (by decide)
    · intro _
      rfl
  subst hm1
  refine ⟨?_, hm.1⟩
  by_contra h0
  exact absurd (hm.2 h0 (Fin.zero_le 1)) (by decide)

end OMA.Aux366376

open OMA.Aux366376

theorem OMA.solution : type_of% @OMA.S_mo_366376.main := by
  constructor
  · intro h
    have key := h ⊥ ⊤ ⊤
    have hT0 : (0 : Fin 2) ∈ OMA.S_mo_366376.star (⊥ : LowerSet (Fin 2)) ⊤ := by
      rw [xmem_star]
      exact ⟨Or.inr (by simp), xzero_row_a (by simp)⟩
    have hT1 : (1 : Fin 2) ∉ OMA.S_mo_366376.star (⊥ : LowerSet (Fin 2)) ⊤ := by
      rw [xmem_star]
      rintro ⟨-, h1⟩
      have h2 := (xone_row h1).1
      simp at h2
    have hL : (0 : Fin 2) ∈ OMA.S_mo_366376.star (OMA.S_mo_366376.star (⊥ : LowerSet (Fin 2)) ⊤) ⊤ := by
      rw [xmem_star]
      refine ⟨Or.inr (by simp), xzero_row_b ?_ ?_⟩
      · simp [hT0]
      · simp [hT1]
    rw [key] at hL
    rw [xmem_star] at hL
    rcases hL.1 with h0 | h0
    · simp at h0
    · rw [xmem_star] at h0
      obtain ⟨m, hm, -⟩ := xmem_row.mp h0.2
      exact hm.1 (by simp)
  · rintro ⟨e, he⟩
    have h1 : (1 : Fin 2) ∈ OMA.S_mo_366376.star e ⊤ := by
      rw [he]
      simp
    rw [xmem_star] at h1
    have h0e : (0 : Fin 2) ∈ e := by
      have h2 := (xone_row h1.2).1
      simpa using h2
    have h0 : (0 : Fin 2) ∈ OMA.S_mo_366376.star e ⊥ := by
      rw [xmem_star]
      exact ⟨Or.inl h0e, xzero_row_a (by simp)⟩
    rw [he] at h0
    simp at h0
