import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

private lemma part_a :
    ∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
      (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
      Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
      𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
      (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal := by
  let G := Equiv.Perm Bool
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  let instAct : MulAction Gᵐᵒᵖ G :=
    { smul := fun g x => x * g.unop
      one_smul := fun x => mul_one x
      mul_smul := fun g h x => by
        show x * (g * h).unop = (x * h.unop) * g.unop
        rw [MulOpposite.unop_mul, mul_assoc] }
  let 𝒢 : GroupoidData G G :=
    { r := id
      s := id
      unit := id
      mul := fun a _ => a
      inv := id }
  have hGroupoid : 𝒢.IsGroupoid :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => ⟨rfl, h⟩, fun _ _ _ _ _ => rfl,
     fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have hEtale : 𝒢.IsEtaleGroupoid :=
    ⟨hGroupoid, continuous_of_discreteTopology, continuous_of_discreteTopology,
     continuous_of_discreteTopology, Topology.IsEmbedding.id,
     continuous_of_discreteTopology.continuousOn,
     (Homeomorph.refl G).isLocalHomeomorph⟩
  have hPrincipal : 𝒢.Principal := fun _ _ => rfl
  have hFree : FreeAction G G := fun g x hx => by
    have : x * g = x := hx
    exact mul_left_cancel (this.trans (mul_one x).symm)
  have hAct : IsGroupoidAction G 𝒢 := fun _ =>
    ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
     fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have hSemiPrincipal : (semidirect G 𝒢).Principal := by
    rintro ⟨a, g⟩ h
    have h1 : a = a * g := h
    have hg : g = 1 := mul_left_cancel ((mul_one a).symm.trans h1).symm
    subst hg
    rfl
  have hSemiEss : (semidirect G 𝒢).EssentiallyPrincipal := by
    intro F _ _ x hx
    exact subset_closure ⟨hx, fun a hr hs => by
      have ha := hSemiPrincipal a (hr.trans hs.symm)
      simpa [hr] using ha⟩
  exact ⟨G, G, G, ⊥, ⊥, inferInstance, instAct, instAct, 𝒢,
    ⟨⟨Equiv.swap true false, 1, by decide⟩⟩,
    hEtale, inferInstance, inferInstance, hPrincipal, hFree, hAct, hSemiPrincipal, hSemiEss⟩

private lemma part_b :
    ∀ (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
      [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X),
      𝒢.IsEtaleGroupoid → LocallyCompactSpace X → 𝒢.Principal → FreeAction G X →
      IsGroupoidAction G 𝒢 →
      ((semidirect G 𝒢).Principal ↔
        ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ) := by
  intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
  constructor
  · intro hSP g hg γ hEq
    have h1 := hSP (γ, g) hEq
    have hg1 : g = 1 := congrArg Prod.snd h1
    exact hg hg1
  · intro hNo ⟨γ, g⟩ hEq
    have hg : g = 1 := by
      by_contra hne
      exact hNo g hne γ hEq
    subst hg
    have hEq' : 𝒢.r γ = 𝒢.s γ := by
      simpa [semidirect] using hEq
    have hγ := hP γ hEq'
    exact Prod.ext hγ rfl

theorem OMA.solution : type_of% @OMA.S_mo_239190.main :=
  ⟨part_a, part_b⟩
