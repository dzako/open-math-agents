import Mathlib

/-!
# Finding the equations of the remaining coordinates

Source: https://mathoverflow.net/questions/356284
D. Dona, MathOverflow, CC BY-SA 4.0. See also the comments there by Ennio Mori cone
and the author for the approach via elimination orders.

We give an alternative using only linear systems over the ground
field, increasing a finite degree cutoff until they have solutions.
No ideal membership or independence oracle is needed.

E evaluates polynomial expressions at the generic point in K = k(V).
G lists generators of the defining ideal. To include rational functions
in the input one may adjoin the inverse of the product of their
denominators with its one defining equation. The y are then polynomial
expressions for all the pulled back w and the chosen free v. The
remaining coordinate under study is x.

The two dimension hypotheses have their usual generic point meaning.
Every n+1 elements of K are dependent. Some n of the y are independent:
take m independent w and the n-m free v from the question. B enumerates
candidate n-tuples of indices, for instance all of them. We only need
one independent tuple on this list, without being told which one it is.

At stage D, solve a separate homogeneous linear system for every i,
by equating coefficients in the last identity of System. The unknowns
are the scalar coefficients of P and H inside the displayed bounds.
A projected kernel is nonzero exactly when some basis vector has
nonzero P component. Any such vector works. Return the single
polynomial assemble, with coefficients in the original y variables.

The theorem proves that the search terminates and certifies every
possible output, including degree bounds at the stopping stage. The
specialized polynomial has positive degree even after all relations
among the w have been imposed. This addresses the algorithm question
without asserting an a priori complexity bound.
-/

namespace OMA.S_mo_356284

noncomputable section

abbrev R (k : Type) [Field k] (N : ℕ) := MvPolynomial (Fin N) k

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {N M n s h : ℕ}

def System (G : Fin h → R k N) (y : Fin M → R k N) (x : R k N)
    (B : Fin s → Fin n → Fin M) (D : ℕ)
    (P : Fin s → Polynomial (R k n)) (H : Fin s → Fin h → R k N) : Prop :=
  ∀ i, P i ≠ 0 ∧ (P i).natDegree ≤ D ∧
    (∀ j, ((P i).coeff j).totalDegree ≤ D) ∧
    (∀ a, (H i a).totalDegree ≤ D) ∧
    (P i).eval₂ (MvPolynomial.aeval (y ∘ B i)).toRingHom x = ∑ a, H i a * G a

def assemble (B : Fin s → Fin n → Fin M) (D : ℕ)
    (P : Fin s → Polynomial (R k n)) : Polynomial (R k M) :=
  ∑ i, (P i).map (MvPolynomial.rename (B i)).toRingHom *
    Polynomial.X ^ (i.val * (D+1))

theorem main :
    ∀ {k K : Type} [Field k] [Field K] [Algebra k K]
      {N M n s h : ℕ} (E : R k N →ₐ[k] K)
      (G : Fin h → R k N) (y : Fin M → R k N) (x : R k N)
      (B : Fin s → Fin n → Fin M),
      Ideal.span (Set.range G) = RingHom.ker E →
      (∀ z : Option (Fin n) → K, ¬ AlgebraicIndependent k z) →
      (∃ i, AlgebraicIndependent k ((E ∘ y) ∘ B i)) →
      (∃ D P H, System G y x B D P H) ∧
      ∀ D P H, System G y x B D P H →
        let F := assemble B D P
        let F₀ := F.map (MvPolynomial.aeval (E ∘ y)).toRingHom
        F.natDegree < s * (D+1) ∧ (∀ j, (F.coeff j).totalDegree ≤ D) ∧
        F₀ ≠ 0 ∧ 0 < F₀.natDegree ∧ F₀.eval (E x) = 0 := by
  sorry

end

end OMA.S_mo_356284
