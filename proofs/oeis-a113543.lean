import OMAStatements.S_oeis_a113543
import Mathlib

open OMA.S_oeis_a113543 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  have h1 := h 1
  have tf1 : TriangleFree 1 := fun d hd hd1 => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have a0 : ¬ IsA113543 0 := fun hh => not_squarefree_zero hh.1
  have a1 : IsA113543 1 := ⟨squarefree_one, tf1⟩
  have t0 : ¬ TriangleFree 0 := fun hh => hh 3 (dvd_zero 3) (by norm_num) ⟨2, by norm_num⟩
  have s0 : SquareTriangular 0 := ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  have s1 : SquareTriangular 1 := ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  have e1 : Finset.range (1 + 1) = ({0, 1} : Finset ℕ) := by decide
  have e2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  simp only [countUpTo, e1, e2] at h1
  simp [Finset.filter_insert, Finset.filter_singleton, a0, a1, t0, tf1, s0, s1,
    not_squarefree_zero] at h1
