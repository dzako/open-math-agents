import OMAReductions.R_oeis_a402096_R3

/-!
The only extra moves at squared distance 18 are diagonals (±3,±3).
One end of such an edge has even first coordinate and therefore has
absolute norm two, unless it is the origin. Local detours near the
Pell solutions let us transfer a finite box bound from 17 to 18.
-/

namespace OMA.R_oeis_a402096_R3_H2_R1

open OMA.S_oeis_a402096

def H1 : Prop :=
  ∀ a b : ℤ × ℤ, a.1.natAbs ≤ 99999997 → Adj 18 a b →
    Relation.ReflTransGen (Adj 17) a b

def H2 : Prop :=
  ∀ z : ℤ × ℤ, Relation.ReflTransGen (Adj 17) (0,0) z →
    z.1.natAbs ≤ 99999997 ∧ z.2.natAbs ≤ 99999997

def H3 : Prop :=
  ∀ k : ℕ, 8 ≤ k → k ≠ 17 → k ≠ 18 →
    Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402096_R3.H2 := by
  intro bypass box rest k hk
  have finite : Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj 17) (0,0) z} := by
    apply ((Set.finite_Icc (-99999997 : ℤ) 99999997).prod
      (Set.finite_Icc (-99999997 : ℤ) 99999997)).subset
    intro z h
    have := box z h
    change (-99999997 ≤ z.1 ∧ z.1 ≤ 99999997) ∧ -99999997 ≤ z.2 ∧ z.2 ≤ 99999997
    omega
  by_cases a : k = 17
  · subst k
    exact finite
  by_cases b : k = 18
  · subst k
    apply finite.subset
    intro z h
    change Relation.ReflTransGen (Adj 18) (0,0) z at h
    change Relation.ReflTransGen (Adj 17) (0,0) z
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (bypass _ _ (box _ ih).1 step)
  exact rest k hk a b

end OMA.R_oeis_a402096_R3_H2_R1
