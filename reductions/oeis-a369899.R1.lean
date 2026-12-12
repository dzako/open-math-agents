import OMAStatements.S_oeis_a369899

/-!
For B a power of ten, split the increments at B^t. Large
increments force distinct earlier prefixes of the running sums.
A missing word deletes a choice from every aligned digit block,
both for small increments and for the prefixes of large ones.
-/

namespace OMA.R_oeis_a369899_R1

open OMA.S_oeis_a369899

/-- Construction and identification of the sequence. -/
def H1 : Prop :=
  Set.MapsTo a {i | 1 ≤ i} {x | 1 ≤ x} ∧ Set.InjOn a {i | 1 ≤ i} ∧
  ∀ x : ℕ, (∃ i : ℕ, 1 ≤ i ∧ a i = x) ↔ ∃ k : ℕ, x ∈ terms k

/-- A forbidden decimal word forces superquadratic growth.
This is the finite counting bound, with no asymptotic constants. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, m ∉ terms k) →
    let B : ℕ := 10 ^ (Nat.digits 10 m).length
    ∀ t n : ℕ, (terms n).sum < B^(2*t) → n ≤ 2*(B-1)^t

/-- Growth condition implied, for instance, by a quadratic bound on
an unbounded subsequence of the partial sums. -/
def H3 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ t n : ℕ,
    (terms n).sum < (10^d)^(2*t) ∧ 2*(10^d-1)^t < n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a369899.main := by
  rintro ⟨maps,inj,hit⟩ count growth
  refine ⟨maps,inj,?_⟩
  intro m hm
  change 1 ≤ m at hm
  apply (hit m).mpr
  by_contra! h
  have pos : 0 < (Nat.digits 10 m).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hm))
  obtain ⟨t,n,hs,hn⟩ := growth _ pos
  exact hn.not_ge (count m hm h t n hs)

end OMA.R_oeis_a369899_R1
