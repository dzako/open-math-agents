import OMAStatements.S_oeis_a243826
import Mathlib

open OMA.S_oeis_a243826 in
theorem OMA.max1 : maximum 1 = 0 := by
  classical
  unfold maximum
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro g hg
  have hl := (Finset.mem_filter.1 hg).2
  have h2 := hl.2.1
  have hd := hl.2.2.1
  have ha : ∀ p, across g p = false := by
    intro p
    by_contra hc
    have := (h2 p (by simpa using hc)).2
    simp [white] at this
  have hb : ∀ p, down g p = false := by
    intro p
    by_contra hc
    have := (hd p (by simpa using hc)).2
    simp [white] at this
  simp [clues, ha, hb]

open OMA.S_oeis_a243826 in
theorem OMA.g0legal : legal (n := 5) (fun _ => true) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have row : ∀ (r : Fin 5) (c : ℕ) (hc : c < 5),
      Relation.ReflTransGen (adjacent (n := 5) (fun _ => true)) (r, 0) (r, ⟨c, hc⟩) := by
    intro r c
    induction c with
    | zero => intro hc; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hc
      exact Relation.ReflTransGen.tail (ih (by omega)) ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have col : ∀ (r : ℕ) (hr : r < 5),
      Relation.ReflTransGen (adjacent (n := 5) (fun _ => true)) (0, 0) (⟨r, hr⟩, 0) := by
    intro r
    induction r with
    | zero => intro hr; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hr
      exact Relation.ReflTransGen.tail (ih (by omega)) ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have reach : ∀ p : Fin 5 × Fin 5,
      Relation.ReflTransGen (adjacent (n := 5) (fun _ => true)) (0, 0) p := by
    rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    exact (col r hr).trans (row _ c hc)
  have symm : ∀ p q, adjacent (n := 5) (fun _ => true) p q →
      adjacent (n := 5) (fun _ => true) q p := by
    rintro p q ⟨h1, h2, h3⟩
    refine ⟨h2, h1, ?_⟩
    rcases h3 with ⟨e, h | h⟩ | ⟨e, h | h⟩
    · exact Or.inl ⟨e.symm, Or.inr h⟩
    · exact Or.inl ⟨e.symm, Or.inl h⟩
    · exact Or.inr ⟨e.symm, Or.inr h⟩
    · exact Or.inr ⟨e.symm, Or.inl h⟩
  have rev : ∀ a b, Relation.ReflTransGen (adjacent (n := 5) (fun _ => true)) a b →
      Relation.ReflTransGen (adjacent (n := 5) (fun _ => true)) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (symm _ _ hbc) ih
  intro p q _ _
  exact (rev _ _ (reach p)).trans (reach q)

open OMA.S_oeis_a243826 in
theorem OMA.max5 : 10 ≤ maximum 5 := by
  classical
  have hc : clues (n := 5) (fun _ => true) = 10 := by decide
  unfold maximum
  rw [← hc]
  exact Finset.le_sup (f := clues) (Finset.mem_filter.2 ⟨Finset.mem_univ _, OMA.g0legal⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243826.main) := by
  rintro ⟨h1, -⟩
  have h := h1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 := OMA.max1
  have e2 := OMA.max5
  norm_num [e1] at h
  omega
