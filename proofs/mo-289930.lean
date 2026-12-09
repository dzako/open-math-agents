import OMAStatements.S_mo_289930
import Mathlib

/-! Counterexample: `Ω = Bool` with masses `1/3` (at `true`) and `2/3` (at `false`),
`X = (3, 1)`, `Y = (2, 4)`. Then `X ≤ Y` stochastically, but on this probability space any
`X'` with the law of `X` equals `3` at `true` and any `Y'` with the law of `Y` equals `2` there,
so `Y' ≥ X'` fails on the atom `true`. -/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  classical
  let P : Measure Bool := (1 / 3 : ENNReal) • Measure.dirac true + (2 / 3 : ENNReal) • Measure.dirac false
  have h13 : (1 / 3 : ENNReal) ≠ 0 := by simp
  have h23 : (2 / 3 : ENNReal) ≠ 0 := by simp
  have hne : (1 / 3 : ENNReal) ≠ 2 / 3 := by
    intro hh
    have := congrArg ENNReal.toReal hh
    rw [ENNReal.toReal_div, ENNReal.toReal_div] at this
    norm_num at this
  have hle : (1 / 3 : ENNReal) ≤ 2 / 3 := ENNReal.div_le_div_right (by norm_num) 3
  have h1ne : (1 : ENNReal) ≠ 1 / 3 := by
    intro hh
    have := congrArg ENNReal.toReal hh
    rw [ENNReal.toReal_div] at this
    norm_num at this
  have hsum : (1 / 3 : ENNReal) + 2 / 3 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hP : ∀ S : Set Bool, P S = (if true ∈ S then 1 / 3 else 0) + (if false ∈ S then 2 / 3 else 0) := by
    intro S
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;>
      simp [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, ht, hf]
  have hforce : ∀ S : Set Bool, P S = 1 / 3 → true ∈ S := by
    intro S hS
    rw [hP] at hS
    by_contra ht
    by_cases hf : false ∈ S
    · rw [if_neg ht, if_pos hf, zero_add] at hS
      exact hne hS.symm
    · rw [if_neg ht, if_neg hf, add_zero] at hS
      exact h13 hS.symm
  haveI : IsProbabilityMeasure P := ⟨by
    rw [hP, if_pos (Set.mem_univ _), if_pos (Set.mem_univ _)]
    exact hsum⟩
  let X : Bool → ℝ := fun ω => if ω then 3 else 1
  let Y : Bool → ℝ := fun ω => if ω then 2 else 4
  have hdom : ∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    intro x
    rw [hP, hP]
    simp only [Set.mem_setOf_eq, X, Y, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> first
      | exact le_rfl
      | (exfalso; linarith)
      | (simp only [zero_add, add_zero]; exact hle)
      | (simp only [zero_add, add_zero]; exact le_add_right le_rfl)
      | (simp only [zero_add, add_zero]; exact le_add_left le_rfl)
      | (simp only [zero_add, add_zero]; exact zero_le _)
      | simp
  obtain ⟨N, hN, X', Y', Z, hX', hY', hZ, hmX, hmY, hcpl⟩ :=
    h Bool P X Y (measurable_of_countable _) (measurable_of_countable _)
      (fun ω => by cases ω <;> simp [X]) (fun ω => by cases ω <;> simp [Y]) hdom
  -- the atom `true` is not null
  have htN : true ∉ N := by
    intro ht
    have := hP N
    rw [if_pos ht, hN] at this
    exact h13 (add_eq_zero.mp this.symm).1
  have hX3 : X' true = 3 := by
    have h1 : P.map X' {3} = P.map X {3} := by rw [hmX]
    rw [Measure.map_apply hX' (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable X) (measurableSet_singleton _)] at h1
    have h2 : P (X ⁻¹' {3}) = 1 / 3 := by
      rw [hP]
      have : true ∈ X ⁻¹' {3} := by simp [X]
      have h' : false ∉ X ⁻¹' {3} := by simp [X]
      rw [if_pos this, if_neg h', add_zero]
    exact hforce _ (h1.trans h2)
  have hY2 : Y' true = 2 := by
    have h1 : P.map Y' {2} = P.map Y {2} := by rw [hmY]
    rw [Measure.map_apply hY' (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable Y) (measurableSet_singleton _)] at h1
    have h2 : P (Y ⁻¹' {2}) = 1 / 3 := by
      rw [hP]
      have : true ∈ Y ⁻¹' {2} := by simp [Y]
      have h' : false ∉ Y ⁻¹' {2} := by norm_num [Y]
      rw [if_pos this, if_neg h', add_zero]
    exact hforce _ (h1.trans h2)
  obtain ⟨hZ0, hYX⟩ := hcpl true htN
  rw [hX3, hY2] at hYX
  linarith
