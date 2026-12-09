import OMAStatements.S_mo_463049
import Mathlib

namespace OMA.S_mo_463049

private lemma polya_orbit_count :
    ∀ (G H X Y : Type*) [Group G] [Group H]
      [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
      (P : (X → Y) → Prop)
      (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)),
      Nat.card (admissibleOrbits P hP) = orbitCountFormula G H P := by
  intro G H X Y _ _ _ _ _ _ P hP
  classical
  let K := PermImage G X × PermImage H Y
  let : Fintype K := Fintype.ofFinite K
  let α := {f : X → Y // P f}
  let : Fintype α := Fintype.ofFinite α
  have hK_pres : ∀ (p : K) (f : X → Y), P f → P (fun x => p.2.val (f (p.1.val⁻¹ x))) := by
    rintro ⟨⟨π, g, hg⟩, ⟨σ, h, hh⟩⟩ f hf
    have heq : (fun x => σ (f (π⁻¹ x))) = relabel g h f := by
      funext x
      have h1 : π⁻¹ x = g⁻¹ • x := by
        have hinv : π⁻¹ = MulAction.toPermHom G X g⁻¹ := by
          rw [map_inv, hg]
        rw [hinv]
        rfl
      have h2 : σ (f (g⁻¹ • x)) = h • f (g⁻¹ • x) := by
        rw [← hh]
        rfl
      rw [h1, h2]
      rfl
    rw [heq]
    exact hP g h f hf
  let actK : MulAction K α := {
    smul := fun p f => ⟨fun x => p.2.val (f.val (p.1.val⁻¹ x)), hK_pres p f.val f.property⟩
    one_smul := fun f => by
      apply Subtype.ext
      funext x
      rfl
    mul_smul := fun p q f => by
      apply Subtype.ext
      funext x
      change (p.2.val * q.2.val) (f.val ((p.1.val * q.1.val)⁻¹ x)) =
        p.2.val (q.2.val (f.val (q.1.val⁻¹ (p.1.val⁻¹ x))))
      rw [mul_inv_rev]
      rfl
  }
  let actGH : MulAction (G × H) α := admissibleAction P hP
  have horb_rel : ∀ a b : α,
      (MulAction.orbitRel (G × H) α).r a b ↔
        @Setoid.r α (@MulAction.orbitRel K α _ actK) a b := by
    intro a b
    constructor
    · rintro ⟨⟨g, h⟩, hgh⟩
      refine ⟨⟨⟨MulAction.toPermHom G X g, g, rfl⟩, ⟨MulAction.toPermHom H Y h, h, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      funext x
      exact congrFun (congrArg Subtype.val hgh) x
    · rintro ⟨⟨⟨π, g, hg⟩, ⟨σ, h, hh⟩⟩, hp⟩
      refine ⟨(g, h), ?_⟩
      apply Subtype.ext
      funext x
      have hx := congrFun (congrArg Subtype.val hp) x
      have h1 : π⁻¹ x = g⁻¹ • x := by
        have hinv : π⁻¹ = MulAction.toPermHom G X g⁻¹ := by rw [map_inv, hg]
        rw [hinv]; rfl
      have h2 : σ (b.val (g⁻¹ • x)) = h • b.val (g⁻¹ • x) := by rw [← hh]; rfl
      change h • b.val (g⁻¹ • x) = a.val x
      rw [← h2, ← h1]
      exact hx
  let eOrb : admissibleOrbits P hP ≃ @MulAction.orbitRel.Quotient K α _ actK :=
    Quotient.congr (Equiv.refl α) (fun a b => horb_rel a b)
  let : MulAction K α := actK
  let : Fintype (MulAction.orbitRel.Quotient K α) := Fintype.ofFinite _
  have hcard_orb : Nat.card (admissibleOrbits P hP) =
      Fintype.card (MulAction.orbitRel.Quotient K α) := by
    rw [Nat.card_congr eOrb, Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K α
  have hfix_card : ∀ p : K,
      Fintype.card (MulAction.fixedBy α p) =
        Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} := by
    intro p
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr {
      toFun := fun f => ⟨f.val.val, f.val.property, fun x => by
        have hfx := congrFun (congrArg Subtype.val f.property) (p.1.val x)
        change p.2.val (f.val.val (p.1.val⁻¹ (p.1.val x))) = f.val.val (p.1.val x) at hfx
        have hinv : p.1.val⁻¹ (p.1.val x) = x := p.1.val.symm_apply_apply x
        rw [hinv] at hfx
        exact hfx.symm⟩
      invFun := fun f => ⟨⟨f.val, f.property.1⟩, by
        apply Subtype.ext
        funext x
        change p.2.val (f.val (p.1.val⁻¹ x)) = f.val x
        have hfx := f.property.2 (p.1.val⁻¹ x)
        have hinv : p.1.val (p.1.val⁻¹ x) = x := p.1.val.apply_symm_apply x
        rw [hinv] at hfx
        exact hfx.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
    }
  have hK_pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨(1, 1)⟩
  rw [hcard_orb]
  unfold orbitCountFormula
  have hsum_eq : (∑ p : K, Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)}) =
      Fintype.card (MulAction.orbitRel.Quotient K α) * Fintype.card K := by
    rw [← hburn]
    refine Finset.sum_congr rfl fun p _ => (hfix_card p).symm
  rw [Nat.card_eq_fintype_card]
  convert (Nat.mul_div_cancel (Fintype.card (MulAction.orbitRel.Quotient K α)) hK_pos).symm

end OMA.S_mo_463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main :=
  OMA.S_mo_463049.polya_orbit_count
