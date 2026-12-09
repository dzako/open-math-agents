import OMAStatements.S_mo_309702
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro h
  obtain ⟨p, hp, b, hz⟩ := h (fun _ a c => if a = false ∧ c = false then 1 else 0) (by
    intro s
    simp only [OMA.S_mo_309702.d2, Fin.sum_univ_three]
    have h1 : (0 : Fin 3) + 1 = 1 := rfl
    have h2 : (0 : Fin 3) + 2 = 2 := rfl
    have h3 : (1 : Fin 3) + 1 = 2 := rfl
    have h4 : (1 : Fin 3) + 2 = 0 := rfl
    have h5 : (2 : Fin 3) + 1 = 0 := rfl
    have h6 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h1, h2, h3, h4, h5, h6]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> decide)
  have hs := hp (fun _ => false)
  simp only [OMA.S_mo_309702.d2, OMA.S_mo_309702.split, Fin.sum_univ_three] at hs
  rw [← mul_add, ← mul_add, mul_eq_zero] at hs
  rcases hs with hs | hs
  · exact Polynomial.X_ne_zero hs
  · have e : ∀ i : Fin 3, (p i false false).eval 0 = 1 := by
      intro i
      have := hz i false false
      simp [OMA.S_mo_309702.d1, OMA.S_mo_309702.split] at this
      exact this.symm
    have := congrArg (Polynomial.eval 0) hs
    simp only [Polynomial.eval_add, Polynomial.eval_zero, e] at this
    exact absurd this (by decide)
