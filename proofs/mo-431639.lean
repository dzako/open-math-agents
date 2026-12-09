import OMAStatements.S_mo_431639
import Mathlib

/-!
The derivative of t ↦ exp (c t) is c exp (c t). Hence the first derivative of
a exp (λt) + b exp (-λt) is aλ exp (λt) - bλ exp (-λt), its second derivative is
aλ² exp (λt) + bλ² exp (-λt), and the expression vanishes by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have hd : ∀ c t : ℝ, HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
    intro c t
    convert ((hasDerivAt_id' t).const_mul c).exp using 1
    ring
  have h1 : deriv (fun t : ℝ => a * Real.exp (lam * t) + b * Real.exp (-lam * t)) =
      fun t => a * lam * Real.exp (lam * t) + b * (-lam) * Real.exp (-lam * t) := by
    funext t
    exact (((hd lam t).const_mul a).add ((hd (-lam) t).const_mul b)).deriv.trans (by ring)
  have h2 : deriv (fun t => a * lam * Real.exp (lam * t) + b * (-lam) * Real.exp (-lam * t)) x =
      a * lam * (lam * Real.exp (lam * x)) + b * (-lam) * (-lam * Real.exp (-lam * x)) :=
    (((hd lam x).const_mul (a * lam)).add ((hd (-lam) x).const_mul (b * (-lam)))).deriv
  rw [h1, h2]
  ring
