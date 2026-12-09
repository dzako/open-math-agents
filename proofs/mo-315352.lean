import OMAStatements.S_mo_315352
import Mathlib

open OMA.S_mo_315352 in
lemma bs_cons (a : ℤ) (xs : List ℤ) : bySum (a :: xs) =
    (bySum xs).merge ((bySum xs).map fun p => (a + p.1, a :: p.2)) (fun u v => decide (u.1 ≤ v.1)) := by
  rfl

open OMA.S_mo_315352 in
lemma bs_sum : ∀ (xs : List ℤ), ∀ e ∈ bySum xs, e.1 = e.2.sum := by
  intro xs
  induction xs with
  | nil => intro e he; simp [bySum] at he; subst he; rfl
  | cons a xs ih =>
    intro e he
    rw [bs_cons, List.mem_merge] at he
    rcases he with he | he
    · exact ih e he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      simp [ih p hp]

open OMA.S_mo_315352 in
lemma bs_sorted : ∀ (xs : List ℤ), (bySum xs).Pairwise (fun u v => decide (u.1 ≤ v.1)) := by
  intro xs
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    rw [bs_cons]
    apply List.pairwise_merge
    · intro x y z hxy hyz
      simp only [decide_eq_true_eq] at *
      exact le_trans hxy hyz
    · intro x y
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    · exact ih
    · rw [List.pairwise_map]
      refine ih.imp ?_
      intro x y h
      simpa using h

open OMA.S_mo_315352 in
lemma bs_perm : ∀ (xs : List ℤ), ((bySum xs).map Prod.snd).Perm xs.sublists' := by
  intro xs
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    rw [bs_cons, List.sublists'_cons]
    refine ((List.merge_perm_append _).map Prod.snd).trans ?_
    rw [List.map_append, List.map_map]
    have : (Prod.snd ∘ fun p : ℤ × List ℤ => (a + p.1, a :: p.2)) = (List.cons a) ∘ Prod.snd := rfl
    rw [this, ← List.map_map]
    exact ih.append (ih.map _)

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  constructor
  · exact ((bs_perm xs).trans (List.sublists_perm_sublists' xs).symm).filter _
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    refine (bs_sorted xs).imp_of_mem ?_
    intro u v hu hv h
    rw [← bs_sum xs u hu, ← bs_sum xs v hv]
    simpa using h
