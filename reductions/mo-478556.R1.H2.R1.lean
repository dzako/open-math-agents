import OMAReductions.R_mo_478556_R1
import Mathlib

/-!
A size criterion for the exceptional residues in MathOverflow 478556.
This uses the Mordell construction formalized in the R1 reduction,
following the question of uvdose. Congruences make the nonsquare
condition automatic. Apart from a pair repeated twice, failure of
the sign test bounds the extreme cubes by the target itself.

Thus one representation beyond the square bound is enough.
It remains to pass from the bounded region to a single such witness.
-/

namespace OMA.R_mo_478556_R1_H2_R1

private lemma ordered (k : ℤ)
    (h : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Nonempty) :
    ∃ a b c d : ℤ, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a^3+b^3+c^3+d^3=k := by
  obtain ⟨x,hx⟩ := h
  let f := x ∘ Tuple.sort x
  have hm : Monotone f := Tuple.monotone_sort x
  refine ⟨f 3,f 2,f 1,f 0,hm (by decide : (0 : Fin 4) ≤ 1),
    hm (by decide : (1 : Fin 4) ≤ 2),hm (by decide : (2 : Fin 4) ≤ 3),?_⟩
  have hs : ∑ i, (f i)^3 = k := (Equiv.sum_comp (Tuple.sort x) (fun j => (x j)^3)).trans hx
  rw [Fin.sum_univ_four] at hs
  linarith

def H1 : Prop := ∀ a b c d : ℤ,
  ((a^3+b^3+c^3+d^3)%9 = 4 ∨ (a^3+b^3+c^3+d^3)%9 = 5) →
  ¬ IsSquare (-(a+b)*(c+d))

def H2 : Prop := ∀ a b c d k : ℤ, 0 < k → d ≤ c → c ≤ b → b ≤ a →
  a^3+b^3+c^3+d^3=k →
  (0 < a+b ∧ c+d < 0 ∧ 0 < a-b+(c-d)) ∨
    (a^2+d^2 ≤ k ∧ ((|d| ≤ c ∧ a^3+|d|^3 ≤ k) ∨ (a=b ∧ c=d)))

def H3 : Prop := ∀ a b c d k : ℤ, 0 < k → (k%9=4 ∨ k%9=5) →
  d ≤ c → c ≤ b → b ≤ a → a^3+b^3+c^3+d^3=k → a^2+d^2 ≤ k →
  ((|d| ≤ c ∧ a^3+|d|^3 ≤ k) ∨ (a=b ∧ c=d)) →
  ∃ u v w z : ℤ, z ≤ w ∧ w ≤ v ∧ v ≤ u ∧ u^3+v^3+w^3+z^3=k ∧ k < u^2+z^2

theorem main : H1 → H2 → H3 → OMA.R_mo_478556_R1.H2 := by
  intro nonsq bound escape k hk hr hrep _
  have hpos : 0 < k := by omega
  have finish (a b c d : ℤ) (hd : d ≤ c) (hb : b ≤ a) (he : a^3+b^3+c^3+d^3=k)
      (hm : 0 < a+b ∧ c+d < 0 ∧ 0 < a-b+(c-d)) :
      ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
    exact OMA.R_mo_478556_R1.pell_seed a b c d k he hm.1 hm.2.1 hb hd hm.2.2
      (nonsq a b c d (by rw [he]; exact hr))
  obtain ⟨a,b,c,d,hd,hc,hb,he⟩ := ordered k hrep
  rcases bound a b c d k hpos hd hc hb he with h|⟨hs,ht⟩
  · exact finish a b c d hd hb he h
  obtain ⟨u,v,w,z,hz,hw,hv,he',hlarge⟩ := escape a b c d k hpos hr hd hc hb he hs ht
  exact finish u v w z hz hv he'
    ((bound u v w z k hpos hz hw hv he').resolve_right (fun h => hlarge.not_ge h.1))

end OMA.R_mo_478556_R1_H2_R1
