import Mathlib

/-!
# Predicative comprehension, conservativity and proof conversion

Source: https://mathoverflow.net/questions/334690

Use the NBG-like version chosen by the author in the comments on the
question following the clarification by Emil Jeřábek. Allow second-order
parameters in comprehension but quantify only over individuals in its
matrix. Functions can be represented by graphs. The result uses Henkin
semantics, with neither unrestricted comprehension nor global choice.

We treat arbitrary schemata by arity. Law assigns the condition on each
instance. For ZFC use the separation condition for unary predicates and
replacement for binary graphs. For PA use induction for unary predicates.
Set other arities to True. T contains the fixed first-order axioms.
The first-order schema requires Law on each relation defined by a
formula with parameters. The second-order version quantifies over
the relation sorts in an expansion. Predicative comprehension closes
these sorts under first-order definitions with relation parameters.
We give its operations directly, using Boolean operations, substitution
of tuples of definable functions, and projection. These include all
first-order formulas with relation parameters by formation of formulas.

For the proof conversion clause let claim e be the first-order sentence
coded as the conclusion of proof candidate e, with an arbitrary default
for malformed inputs. The checker high recognizes second-order proofs
with a first-order conclusion. The checker low e d checks whether d is
a first-order proof of claim e. The hypotheses on these checks are
computability, soundness of the second-order system and completeness
of the first-order system. The conclusion provides a total computable
translator, without asserting an elementary time bound.
-/

namespace OMA.S_mo_334690

open FirstOrder FirstOrder.Language

abbrev Relations (M : Type) := ∀ n : ℕ, Set (Set (Fin n → M))

abbrev Law (L : FirstOrder.Language.{0, 0}) :=
  ∀ (M : Type) [L.Structure M] (n : ℕ), Set (Fin n → M) → Prop

variable {L : FirstOrder.Language.{0, 0}}

def Predicative (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (C : Relations M) : Prop :=
  (∀ n s, (Set.univ : Set M).Definable L s → s ∈ C n) ∧
  (∀ n s, s ∈ C n → sᶜ ∈ C n) ∧
  (∀ n s t, s ∈ C n → t ∈ C n → s ∩ t ∈ C n) ∧
  (∀ n m (s : Set (Fin m → M)) (f : (Fin n → M) → Fin m → M),
    s ∈ C m → (Set.univ : Set M).DefinableMap L f → f ⁻¹' s ∈ C n) ∧
  (∀ n m s (i : Fin n → Fin m), s ∈ C m →
    (fun a : Fin m → M => a ∘ i) '' s ∈ C n)

def Base (T : L.Theory) (law : Law L) (φ : L.Sentence) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T →
    (∀ n s, (Set.univ : Set M).Definable L s → law M n s) → M ⊨ φ

def Extension (T : L.Theory) (law : Law L) (φ : L.Sentence) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T →
    ∀ C : Relations M, Predicative L M C → (∀ n s, s ∈ C n → law M n s) → M ⊨ φ

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (law : Law L),
    (∀ φ : L.Sentence, Extension T law φ ↔ Base T law φ) ∧
    ∀ (claim : ℕ → L.Sentence) (high : ℕ → Bool) (low : ℕ → ℕ → Bool),
      Computable high → Computable₂ low →
      (∀ e, high e = true → Extension T law (claim e)) →
      (∀ e, Base T law (claim e) → ∃ d, low e d = true) →
      ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, high e = true → low e (f e) = true := by
  sorry

end OMA.S_mo_334690
