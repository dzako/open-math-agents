import FormalConjectures.ErdosProblems.«207»
import Mathlib

/-!
A reduction of the high-girth Steiner triple system theorem of
Kwan, Sah, Sawhney and Simkin (arXiv 2201.04554) to excluding
a smaller family of configurations in the chosen design.

We keep the existential choice of design throughout. In particular
this avoids imposing a girth condition on every design, the problem
with R1.H2 reported in issue 238674. In a smallest obstruction with
j edges there are exactly j+2 vertices. Every vertex is repeated,
at least six occur exactly twice, and every split into two parts
of size at least two has at least four shared vertices.
-/

namespace OMA.R_Erdos207_erdos_207_R2

open Finset Filter

def H1 : Prop := ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H.IsBlockDesign 2 3 →
    ∀ E ⊆ H, 2 ≤ E.card → E.card ≤ 3 → E.card + 3 ≤ (E.biUnion id).card

def H2 : Prop := ∀ (n : ℕ) (E : Finset (Finset (Fin n))), 4 ≤ E.card →
    (E.biUnion id).card ≤ E.card+2 →
    (∀ A ⊆ E, 2 ≤ A.card → A.card < E.card → A.card+3 ≤ (A.biUnion id).card) →
    (E.biUnion id).card = E.card+2 ∧
    (∀ v ∈ E.biUnion id, 2 ≤ E.hypergraphDegree v) ∧
    ∀ A B : Finset (Finset (Fin n)), A ∪ B = E → Disjoint A B →
      2 ≤ A.card → 2 ≤ B.card → 4 ≤ (A.biUnion id ∩ B.biUnion id).card

def H3 : Prop := ∀ (n : ℕ) (E : Finset (Finset (Fin n))), E.IsUniform 3 →
    (E.biUnion id).card = E.card+2 → (∀ v ∈ E.biUnion id, 2 ≤ E.hypergraphDegree v) →
    6 ≤ ((E.biUnion id).filter fun v => E.hypergraphDegree v = 2).card

def H4 : Prop := ∀ g : ℕ, 4 ≤ g → ∀ᶠ n : ℕ in atTop,
    n%6=1 ∨ n%6=3 → ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 ∧
    ∀ E ⊆ H, 4 ≤ E.card → E.card ≤ g → (E.biUnion id).card = E.card+2 →
    (∀ v ∈ E.biUnion id, 2 ≤ E.hypergraphDegree v) →
    6 ≤ ((E.biUnion id).filter fun v => E.hypergraphDegree v = 2).card →
    (∀ A B : Finset (Finset (Fin n)), A ∪ B = E → Disjoint A B →
      2 ≤ A.card → 2 ≤ B.card → 4 ≤ (A.biUnion id ∩ B.biUnion id).card) → False

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos207.erdos_207 := by
  intro small structureLemma degrees avoid g _
  filter_upwards [avoid (max 4 g) (le_max_left _ _)] with n hn
  intro hmod
  obtain ⟨H,hH,hgood⟩ := hn hmod
  refine ⟨H,hH,?_⟩
  intro F hF hf hg
  by_contra! hbad
  let S := H.powerset.filter fun E => 2 ≤ E.card ∧ E.card ≤ g ∧
      (E.biUnion id).card < E.card+3
  have hmem : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hF,hf,hg,hbad⟩
  obtain ⟨E,hE,hmin⟩ := exists_min_image S card ⟨F,hmem⟩
  obtain ⟨hm,h₂,hg',he⟩ := mem_filter.mp hE
  have hsub := mem_powerset.mp hm
  have h₄ : 4 ≤ E.card := by
    by_contra! h
    exact he.not_ge (small n H hH E hsub h₂ (by omega))
  have hproper : ∀ A ⊆ E, 2 ≤ A.card → A.card < E.card → A.card+3 ≤ (A.biUnion id).card := by
    intro A ha hl hu
    by_contra! hh
    exact hu.not_ge (hmin A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hsub),hl,by omega,hh⟩))
  obtain ⟨heq,hdeg,hsplit⟩ := structureLemma n E h₄ (by omega) hproper
  have hu : E.IsUniform 3 := fun e h => hH.1 e (hsub h)
  exact hgood E hsub h₄ (hg'.trans (le_max_right _ _)) heq hdeg
    (degrees n E hu heq hdeg) hsplit

end OMA.R_Erdos207_erdos_207_R2
