import OMAStatements.S_mo_509018
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_509018.main := by
  intro g u n
  let X := {p : ℝ × ℝ × ℝ // p.1 * p.2.1 = g p.2.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1}
  let D : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + 4 * g q.2
  let r : ℝ × ℝ → ℝ := fun q => sqrt (D q)
  have h : Continuous D := by
    dsimp [D]
    fun_prop
  have c : Continuous r := by
    dsimp [r]
    fun_prop
  have h (q : ℝ × ℝ) : |q.1| ≤ r q := by
    dsimp [r, D]
    rw [← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    nlinarith [n q.2]
  let fi : ℝ × ℝ → X := fun q =>
    ⟨((r q + q.1) / 2, ((r q - q.1) / 2, q.2)), by
      have s : (r q) ^ 2 = q.1 ^ 2 + 4 * g q.2 := by
        dsimp [r, D]
        rw [sq_sqrt]
        nlinarith [sq_nonneg q.1, n q.2]
      change (r q + q.1) / 2 * ((r q - q.1) / 2) = g q.2 ∧
        0 ≤ (r q + q.1) / 2 ∧ 0 ≤ (r q - q.1) / 2
      exact ⟨by nlinarith, by linarith [h q, neg_le_abs q.1],
        by linarith [h q, le_abs_self q.1]⟩⟩
  have i : Continuous fi := by
    dsimp only [fi]
    fun_prop
  let ff : X → ℝ × ℝ := fun p => (p.1.1 - p.1.2.1, p.1.2.2)
  have j : Continuous ff := by
    dsimp [ff]
    fun_prop
  let e : X ≃ ℝ × ℝ :=
    { toFun := ff
      invFun := fi
      left_inv := by
        intro p
        have t := p.property
        have k : r (ff p) = p.1.1 + p.1.2.1 := by
          dsimp [r, D, ff]
          rw [show (p.1.1 - p.1.2.1) ^ 2 + 4 * g p.1.2.2 =
              (p.1.1 + p.1.2.1) ^ 2 by nlinarith [t.1]]
          exact sqrt_sq (by linarith [t.2.1, t.2.2])
        apply Subtype.ext
        dsimp only [fi, ff]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> try rw [k] <;> ring
      right_inv := by
        intro q
        apply Prod.ext
        · change (r q + q.1) / 2 - (r q - q.1) / 2 = q.1
          ring
        · rfl }
  let H : X ≃ₜ ℝ × ℝ :=
    { toEquiv := e
      continuous_toFun := j
      continuous_invFun := i }
  refine ⟨H, ?_⟩
  intro p
  rfl

