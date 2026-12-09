import OMAStatements.S_mo_168669
import Mathlib

/-!
The positive branch is the image of t ↦ (cosh t, sinh t) and the negative branch the image
of t ↦ (-cosh t, sinh t) (use t = arsinh y), so both are connected. They are disjoint by the
sign of x, and their union is the whole hyperbola since x = 0 is impossible on it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos : OMA.S_mo_168669.pos = Set.range (fun t : ℝ => (Real.cosh t, Real.sinh t)) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.pos, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
      rw [Real.cosh_arsinh, show 1 + y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq h2.le]
    · rintro ⟨t, rfl, rfl⟩
      exact ⟨Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t⟩
  have hneg : OMA.S_mo_168669.neg = Set.range (fun t : ℝ => (-Real.cosh t, Real.sinh t)) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.neg, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
      rw [Real.cosh_arsinh, show 1 + y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs,
        abs_of_neg h2, neg_neg]
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [neg_sq]
        exact Real.cosh_sq_sub_sinh_sq t
      · linarith [Real.cosh_pos t]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact isConnected_range (by fun_prop)
  · rw [hneg]
    exact isConnected_range (by fun_prop)
  · refine Set.disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    linarith
  · ext p
    simp only [Set.mem_union, OMA.S_mo_168669.pos, OMA.S_mo_168669.neg, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · exact Or.inr ⟨h, h1⟩
      · rw [h1] at h
        nlinarith [sq_nonneg p.2]
      · exact Or.inl ⟨h, h1⟩
