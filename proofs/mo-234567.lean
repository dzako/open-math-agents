import OMAStatements.S_mo_234567

open OMA.S_mo_234567

namespace OMA.P_mo_234567
open CategoryTheory

variable {X : Type} [TopologicalSpace X] {k : ℕ}

theorem le_iff' {D : Fin (k+1) → Set X} (A B : Patch D) :
    A ≤ B ↔ (A.stage ≤ B.stage ∧ A.carrier ⊆ B.carrier) := Iff.rfl

def interPatch {D : Fin (k+1) → Set X} (hD : Monotone D) (B C : Patch D)
    (h : B.stage ≤ C.stage) : Patch D where
  stage := B.stage
  carrier := B.carrier ∩ C.carrier
  relOpen := by
    obtain ⟨O1, hO1, e1⟩ := B.relOpen
    obtain ⟨O2, hO2, e2⟩ := C.relOpen
    refine ⟨O1 ∩ O2, hO1.inter hO2, ?_⟩
    rw [e1, e2]
    have hs : D B.stage ⊆ D C.stage := hD h
    ext y
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨h1, h2⟩, hs h1, h4⟩

def topo {D : Fin (k+1) → Set X} (hD : Monotone D) : GrothendieckTopology (Patch D) where
  sieves A := {S | Covers A S}
  top_mem' A := by
    intro x hx
    exact ⟨A, 𝟙 A, rfl, hx, trivial⟩
  pullback_stable' := by
    intro A B S f hS x hx
    have hBA := (le_iff' B A).1 (leOfHom f)
    obtain ⟨C, g, hCs, hxC, hg⟩ := hS x (hBA.2 hx)
    have hle : B.stage ≤ C.stage := hCs ▸ hBA.1
    let E := interPatch hD B C hle
    have hEB : E ≤ B := (le_iff' E B).2 ⟨le_rfl, Set.inter_subset_left⟩
    have hEC : E ≤ C := (le_iff' E C).2 ⟨hle, Set.inter_subset_right⟩
    refine ⟨E, homOfLE hEB, rfl, ⟨hx, hxC⟩, ?_⟩
    show S (homOfLE hEB ≫ f)
    have : homOfLE hEB ≫ f = homOfLE hEC ≫ g := Subsingleton.elim _ _
    rw [this]
    exact S.downward_closed hg _
  transitive' := by
    intro A S hS R hR x hx
    obtain ⟨B, f, hBs, hxB, hf⟩ := hS x hx
    obtain ⟨C, g, hCs, hxC, hg⟩ := hR hf x hxB
    exact ⟨C, g ≫ f, hCs.trans hBs, hxC, hg⟩

end OMA.P_mo_234567

theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hD _
  exact ⟨OMA.P_mo_234567.topo hD, fun A S => Iff.rfl⟩
