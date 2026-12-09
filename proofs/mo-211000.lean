import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Torsion
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_211000

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _instGroup _instFinite
  constructor
  · -- a perfect group has only trivial one-dimensional representations
    intro hper χ
    refine MonoidHom.ext fun x => ?_
    have hsub : commutator G ≤ χ.ker := Abelianization.commutator_subset_ker χ
    have htop : (⊤ : Subgroup G) ≤ χ.ker := hper ▸ hsub
    exact (MonoidHom.mem_ker).mpr (htop (Subgroup.mem_top x))
  · -- a group with a nontrivial abelianization has a nontrivial character
    intro hall
    by_contra hne
    have hex : ∃ g : G, g ∉ commutator G := by
      by_contra h
      apply hne
      have htop : (⊤ : Subgroup G) ≤ commutator G := by
        intro x _
        by_contra hx
        exact h ⟨x, hx⟩
      exact top_le_iff.mp htop
    obtain ⟨g, hg⟩ := hex
    have hof : (Abelianization.of g : Abelianization G) ≠ 1 := by
      intro h1
      apply hg
      rw [← Abelianization.ker_of, MonoidHom.mem_ker]
      exact h1
    have hExp : Monoid.ExponentExists (Abelianization G) :=
      ⟨Nat.card (Abelianization G), Nat.card_pos,
        fun g => pow_card_eq_one' (G := Abelianization G) (x := g)⟩
    have hExpNe : Monoid.exponent (Abelianization G) ≠ 0 :=
      Monoid.exponent_ne_zero.mpr hExp
    haveI hNe : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨by exact_mod_cast hExpNe⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Abelianization G →* ℂˣ,
        φ (Abelianization.of g) ≠ 1 :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G := Abelianization G) (M := ℂ)
        (a := Abelianization.of g) hof
    have h1 : (φ.comp Abelianization.of) g = 1 := by
      rw [hall (φ.comp Abelianization.of)]
      simp
    exact hφ (by simpa using h1)
