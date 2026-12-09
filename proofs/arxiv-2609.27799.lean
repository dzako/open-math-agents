import OMAStatements.S_arxiv_2609_27799
import Mathlib

open OMA.S_arxiv_2609_27799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  have hc : ∀ a b c d e : ℤ, combination a b c d e =
      (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
    intro a b c d e
    simp only [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    rw [hc]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · decide
  · decide
  · intro a b c d e
    rw [hc]
    simp only [Prod.mk_eq_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, c + d), ?_, ?_⟩
      · simp only
        refine ⟨by omega, by omega, trivial, by ring, by omega⟩
      · rintro ⟨s, t⟩ ⟨_, _, h6, h7, _⟩
        simp only at h6 h7
        simp only [Prod.mk.injEq]
        omega
    · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3, h4, h5⟩, _⟩
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      refine ⟨by ring, by ring, by ring⟩
