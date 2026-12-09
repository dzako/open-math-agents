import OMAStatements.S_arxiv_2007_08869
import Mathlib

open MvPolynomial

namespace OMA.P_arxiv_2007_08869

open MvPolynomial
open OMA.S_arxiv_2007_08869

/-- Exponent vectors of the edge monomials of the induced subgraph on U. -/
def edgeExps {V : Type*} (G : SimpleGraph V) (U : Set V) : Set (V →₀ ℕ) :=
  {a | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ a = Finsupp.single i 1 + Finsupp.single j 1}

lemma edgeIdeal_eq {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) :
    edgeIdeal K G U = Ideal.span ((fun s => monomial s (1 : K)) '' edgeExps G U) := by
  unfold edgeIdeal edgeExps
  congr 1
  ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [X, monomial_mul]⟩
  · rintro ⟨a, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by simp [X, monomial_mul]⟩

lemma nbr_eq {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (x : V) :
    Ideal.span (X '' G.neighborSet x : Set (MvPolynomial V K)) =
      Ideal.span ((fun s => monomial s (1 : K)) ''
        ((fun i => Finsupp.single i 1) '' G.neighborSet x)) := by
  rw [Set.image_image]
  rfl

lemma comb {V : Type*} (G : SimpleGraph V) (x : V) (m : V →₀ ℕ) :
    (∃ a ∈ edgeExps G Set.univ, a ≤ m + Finsupp.single x 1) ↔
      ∃ a ∈ edgeExps G (insert x (G.neighborSet x))ᶜ ∪
        (fun i => Finsupp.single i 1) '' G.neighborSet x, a ≤ m := by
  classical
  constructor
  · rintro ⟨a, ⟨i, j, ⟨hij, -, -⟩, rfl⟩, hle⟩
    rw [Finsupp.le_def] at hle
    have hne : i ≠ j := hij.ne
    by_cases hix : i = x
    · subst hix
      refine ⟨Finsupp.single j 1, Or.inr ⟨j, hij, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle j
      simp [Finsupp.single_apply, hne, Ne.symm hne] at this
      omega
    by_cases hjx : j = x
    · subst hjx
      refine ⟨Finsupp.single i 1, Or.inr ⟨i, hij.symm, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle i
      simp [Finsupp.single_apply, hne, Ne.symm hne] at this
      omega
    by_cases hin : G.Adj x i
    · refine ⟨Finsupp.single i 1, Or.inr ⟨i, hin, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle i
      simp [Finsupp.single_apply, hne, Ne.symm hne, Ne.symm hix] at this
      omega
    by_cases hjn : G.Adj x j
    · refine ⟨Finsupp.single j 1, Or.inr ⟨j, hjn, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle j
      simp [Finsupp.single_apply, hne, Ne.symm hne, Ne.symm hjx] at this
      omega
    refine ⟨Finsupp.single i 1 + Finsupp.single j 1,
      Or.inl ⟨i, j, ⟨hij, ?_, ?_⟩, rfl⟩, ?_⟩
    · simp [hix, hin]
    · simp [hjx, hjn]
    · rw [Finsupp.le_def]
      intro k
      have := hle k
      by_cases hkx : k = x
      · subst hkx
        simp [Finsupp.single_apply, Ne.symm hix, Ne.symm hjx]
      · simp [Finsupp.single_apply, Ne.symm hkx] at this ⊢
        omega
  · rintro ⟨a, ha | ⟨y, hy, rfl⟩, hle⟩
    · obtain ⟨i, j, ⟨hij, -, -⟩, rfl⟩ := ha
      exact ⟨_, ⟨i, j, ⟨hij, trivial, trivial⟩, rfl⟩, le_trans hle le_self_add⟩
    · exact ⟨Finsupp.single y 1 + Finsupp.single x 1,
        ⟨y, x, ⟨hy.symm, trivial, trivial⟩, rfl⟩, add_le_add_left hle _⟩

theorem solution_main : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  rw [edgeIdeal_eq, edgeIdeal_eq, nbr_eq, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  constructor
  · intro h m hm
    exact (comb G x m).1 (h _ (Finset.mem_map_of_mem _ hm))
  · intro h m' hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
    exact (comb G x m).2 (h m hm)

end OMA.P_arxiv_2007_08869

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main :=
  OMA.P_arxiv_2007_08869.solution_main
