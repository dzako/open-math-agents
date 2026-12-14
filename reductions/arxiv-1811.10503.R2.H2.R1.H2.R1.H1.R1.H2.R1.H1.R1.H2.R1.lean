import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Eight distinct products via a group algebra matrix

H1 is the Vandermonde obstruction. If no permutation works, expanding the
eight by eight determinant for each permutation puts a nonzero vector
in the kernel. H2 asks only about the digits, independently of the eight
input units. One can change the characteristic or raise each digit to a
common power before doing the rank test. A collision survives every
multiplicative map, even if the map is not injective.

The matrix in H2 is left convolution on the symmetric group. Its rank
can be tested using the 22 irreducible blocks instead of a single
40320 by 40320 matrix.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Equiv

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → ∀ a b : Fin 8 → ZMod q, (∀ i, IsUnit (a i)) →
    (∀ π : Perm (Fin 8), ¬Function.Injective (fun i => a i * b (π i))) →
    ∃ x : Perm (Fin 8) → ZMod q, x 1 ≠ 0 ∧
      ∀ π : Perm (Fin 8), ∑ σ : Perm (Fin 8),
        (∏ i : Fin 8, b (π i) ^ (σ i).val) * x σ = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → p < 10 ^ 8 →
    (∃ l : ℕ, 2 ≤ l ∧ l ≤ 8 ∧ ∃ k : Fin l → Fin 10, (∀ i, 1 ≤ (k i).val) ∧
      p ∣ 10 ^ l - ∏ i, (k i).val) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = 8 → 1 ∈ E →
      ∃ (q : ℕ) (_ : q.Prime) (f : ZMod p →* ZMod q) (e : Fin 8 ≃ E),
        ∀ x : Perm (Fin 8) → ZMod q,
          (∀ π : Perm (Fin 8), ∑ σ : Perm (Fin 8),
            (∏ i : Fin 8, f ((e (π i)).val : ZMod p) ^ (σ i).val) * x σ = 0) →
          x 1 = 0

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hv hr p hp hl hu hd A ha E he hc ho
  obtain ⟨q,hq,f,e,hreg⟩ := hr p hp hl hu hd E he hc ho
  by_contra fail
  have bad : ∀ π : Perm (Fin 8),
      ¬Function.Injective (fun i => f (A i) * f ((e (π i)).val : ZMod p)) := by
    intro π hinj
    apply fail
    refine ⟨fun i => e (π i), e.injective.comp π.injective, ?_⟩
    intro i j h
    apply hinj
    change f (A i) * f ((e (π i)).val : ZMod p) = f (A j) * f ((e (π j)).val : ZMod p)
    rw [← map_mul, ← map_mul]
    exact congrArg f h
  obtain ⟨x,hx,hker⟩ := hv q hq (fun i => f (A i))
    (fun j => f ((e j).val : ZMod p)) (fun i => (ha i).map f) bad
  exact hx (hreg x hker)

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
