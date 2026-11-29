import OMAStatements.S_mo_191704

/-!
# MathOverflow 191704: disproof

For solutions of `-y'' + q y = λ₁ y` and `-y'' + q y = λ₂ y` the Wronskian `W = y₁ y₂' - y₁' y₂`
satisfies `W' = (λ₁ - λ₂) y₁ y₂`, which need not vanish where `W` does: the claim holds at `x₀`
exactly when `y₁(x₀) y₂(x₀) = 0` (as for solutions vanishing at a boundary point).

Counterexample: on `(-1, 1)` take `q = 0`, `λ₁ = 0`, `λ₂ = -1`, `y₁ = 1`, `y₂ = cosh` and `x₀ = 0`.
Then `y₁'' = 0 = (q - λ₁) y₁`, `y₂'' = cosh = (q - λ₂) y₂`, `W = sinh`, so `W(0) = 0` while
`W'(0) = cosh 0 = 1`.
-/

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191704.main) := by
  intro h
  have hW : OMA.S_mo_191704.wronskian (fun _ => (1 : ℝ)) Real.cosh = Real.sinh := by
    funext x
    simp [OMA.S_mo_191704.wronskian, Real.deriv_cosh]
  have key := h (-1) 1 (fun _ => 0) 0 (-1) (fun _ => 1) Real.cosh 0 continuousOn_const
    (by norm_num)
    (fun x _ => by
      refine ⟨by simpa using hasDerivAt_const x (1 : ℝ), ?_⟩
      simpa using hasDerivAt_const x (0 : ℝ))
    (fun x _ => by
      refine ⟨by simpa [Real.deriv_cosh] using Real.hasDerivAt_cosh x, ?_⟩
      simpa [Real.deriv_cosh] using Real.hasDerivAt_sinh x)
    (by norm_num)
    (by rw [hW, Real.sinh_zero])
  rw [hW, Real.deriv_sinh, Real.cosh_zero] at key
  exact one_ne_zero key
