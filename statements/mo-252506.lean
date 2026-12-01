import Mathlib

/-!
Problem: mo-252506 — Codistal subgroups of locally compact groups
Source: https://mathoverflow.net/questions/252506
LeftToSolve: https://lefttosolve.com/p/mo-252506

Let `G` be a topological group and let `H` be a closed subgroup of `G`. Following Colin Reid
(after H. B. Keynes, Trans. Amer. Math. Soc. 128 (1967), 389–402), `H` is called *codistal* in `G`
if the left translation action of `G` on the left coset space `G / H` is distal, meaning that no
non-diagonal `G`-orbit on `(G / H) × (G / H)` has an accumulation point on the diagonal.
(Note that for `x ≠ y` in `G / H`, `g • x ≠ g • y` for all `g ∈ G`, so the `G`-orbit of `(x, y)` is
disjoint from the diagonal; hence having an accumulation point `(z, z)` on the diagonal is
equivalent to `(z, z)` lying in the closure of the orbit.)

The action of `H` on `G / H` is said to have *small invariant neighbourhoods* if
`{ H U H / H | U ∈ B }` is a neighbourhood basis of the trivial coset in `G / H` for a
neighbourhood basis `B` of the identity `1` in `G` (since any two identity neighbourhood bases of
`G` refine each other, existence of one such basis `B` is equivalent to the property holding for
every identity neighbourhood basis `B` of `G`).

The post asks when a closed codistal subgroup `H` of a locally compact group `G` has small
invariant neighbourhoods on `G / H`, noting that all examples known to the author (at least in
totally disconnected locally compact groups) satisfy this stronger condition, while suspecting that
it does not hold in general. We state the universal implication for Hausdorff locally compact
topological groups `G` and closed codistal subgroups `H ≤ G`.
-/

namespace OMA.S_mo_252506

open Filter Topology Set
open scoped Pointwise

/-- A subgroup `H` of a topological group `G` is *codistal* if no non-diagonal `G`-orbit on
`(G ⧸ H) × (G ⧸ H)` has an accumulation point on the diagonal. -/
def IsCodistal (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ x y : G ⧸ H, x ≠ y →
    ∀ z : G ⧸ H, ¬ AccPt (z, z) (𝓟 (Set.range fun g : G => (g • x, g • y)))

/-- `H` has *small invariant neighbourhoods* on `G ⧸ H` if `{ H U H / H | U ∈ B }` forms a
neighbourhood basis of the trivial coset in `G ⧸ H` for an identity neighbourhood basis `B` of
`G`. -/
def HasSmallInvariantNhds (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∃ B : Set (Set G), (𝓝 (1 : G)).HasBasis (· ∈ B) id ∧
    (𝓝 (QuotientGroup.mk 1 : G ⧸ H)).HasBasis (· ∈ B)
      (fun U => (QuotientGroup.mk : G → G ⧸ H) '' ((H : Set G) * U * (H : Set G)))

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
      IsClosed (H : Set G) → IsCodistal G H → HasSmallInvariantNhds G H := by
  sorry

end OMA.S_mo_252506
