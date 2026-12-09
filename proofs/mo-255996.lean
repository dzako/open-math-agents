import OMAStatements.S_mo_255996
import Mathlib

namespace OMA.S_mo_255996.Proof

open CategoryTheory MonoidalCategory

/-!
Proof of `OMA.S_mo_255996.main`:
1. For a multiplicative morphism property closed under tensor products in a
   symmetric monoidal category, `L.prod L` localizes `W.prod W` and the
   localization `D` inherits a symmetric monoidal structure making `L` braided
   strong monoidal.
2. Without the identity assumption (`W.IsMultiplicative`), tensor closure alone
   does not force `W.Q` to invert `f ▷ Z` (counterexample on `(ℕ, ≤)` with
   multiplication and `W = {(0 ⟶ 1)}`).
-/

private lemma part1
    {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
    (W : MorphismProperty C) [W.IsMultiplicative]
    (htensor : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      W f → W g → W (f ⊗ₘ g))
    (L : C ⥤ D) [L.IsLocalization W] :
    (L.prod L).IsLocalization (W.prod W) ∧
      (∃ M : MonoidalCategory D,
        letI : MonoidalCategory D := M
        ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided) := by
  letI : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W htensor
  let ε : L.obj (𝟙_ C) ≅ L.obj (𝟙_ C) := Iso.refl _
  refine ⟨inferInstance, ?_⟩
  change ∃ M : MonoidalCategory (LocalizedMonoidal L W ε),
    letI : MonoidalCategory (LocalizedMonoidal L W ε) := M
    ∃ _ : (Localization.Monoidal.toMonoidalCategory L W ε).Monoidal,
      ∃ _ : SymmetricCategory (LocalizedMonoidal L W ε),
        Nonempty (Localization.Monoidal.toMonoidalCategory L W ε).Braided
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

private lemma part2 :
    ∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z)) := by
  let cat : Category.{0} ℕ := Preorder.smallCategory ℕ
  letI : Category.{0} ℕ := cat
  let M : MonoidalCategory ℕ :=
    { tensorObj := (· * ·)
      whiskerLeft := fun X _ _ f => homOfLE (Nat.mul_le_mul_left X (leOfHom f))
      whiskerRight := fun f Y => homOfLE (Nat.mul_le_mul_right Y (leOfHom f))
      tensorHom := fun f g => homOfLE (Nat.mul_le_mul (leOfHom f) (leOfHom g))
      tensorUnit := 1
      associator := fun X Y Z =>
        ⟨homOfLE (Nat.mul_assoc X Y Z).le, homOfLE (Nat.mul_assoc X Y Z).ge,
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      leftUnitor := fun X =>
        ⟨homOfLE (Nat.one_mul X).le, homOfLE (Nat.one_mul X).ge,
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rightUnitor := fun X =>
        ⟨homOfLE (Nat.mul_one X).le, homOfLE (Nat.mul_one X).ge,
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      tensorHom_def := fun _ _ => Subsingleton.elim _ _
      id_tensorHom_id := fun _ _ => Subsingleton.elim _ _
      tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _
      whiskerLeft_id := fun _ _ => Subsingleton.elim _ _
      id_whiskerRight := fun _ _ => Subsingleton.elim _ _
      associator_naturality := fun _ _ _ => Subsingleton.elim _ _
      leftUnitor_naturality := fun _ => Subsingleton.elim _ _
      rightUnitor_naturality := fun _ => Subsingleton.elim _ _
      pentagon := fun _ _ _ _ => Subsingleton.elim _ _
      triangle := fun _ _ => Subsingleton.elim _ _ }
  letI : MonoidalCategory ℕ := M
  let S : SymmetricCategory ℕ :=
    { braiding := fun X Y =>
        ⟨homOfLE (Nat.mul_comm X Y).le, homOfLE (Nat.mul_comm X Y).ge,
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      braiding_naturality_right := by intros; exact Subsingleton.elim _ _
      braiding_naturality_left := by intros; exact Subsingleton.elim _ _
      hexagon_forward := by intros; exact Subsingleton.elim _ _
      hexagon_reverse := by intros; exact Subsingleton.elim _ _
      symmetry := by intros; exact Subsingleton.elim _ _ }
  let W : MorphismProperty ℕ := fun {X Y} _ => X = 0 ∧ Y = 1
  have htensor : ∀ {X₁ X₂ Y₁ Y₂ : ℕ} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      W f → W g → W (f ⊗ₘ g) := by
    rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  let f : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
  have hfW : W f := ⟨rfl, rfl⟩
  have hnotIso : ¬ IsIso (W.Q.map (f ▷ (2 : ℕ))) := by
    letI : Category.{0} Bool := Preorder.smallCategory Bool
    let F : ℕ ⥤ Bool :=
      { obj := fun n => decide (2 ≤ n)
        map := fun {m n} h => homOfLE (by
          have hm : m ≤ n := leOfHom h
          cases hm1 : decide (2 ≤ m) <;> cases hn1 : decide (2 ≤ n)
          · exact le_rfl
          · exact Bool.false_le true
          · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hm1 hn1
            exact False.elim (hn1 (le_trans hm1 hm))
          · exact le_rfl)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    have hF : W.IsInvertedBy F := by
      rintro X Y g ⟨rfl, rfl⟩
      exact ⟨⟨homOfLE (by decide : F.obj 1 ≤ F.obj 0),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    let L : W.Localization ⥤ Bool := Localization.Construction.lift F hF
    intro hiso
    have h1 : IsIso ((W.Q ⋙ L).map (f ▷ (2 : ℕ))) := by
      change IsIso (L.map (W.Q.map (f ▷ (2 : ℕ))))
      infer_instance
    rw [Localization.Construction.fac] at h1
    have hle : F.obj ((1 : ℕ) ⊗ (2 : ℕ)) ≤ F.obj ((0 : ℕ) ⊗ (2 : ℕ)) :=
      leOfHom (@inv _ _ _ _ (F.map (f ▷ (2 : ℕ))) h1)
    have hf0 : F.obj ((0 : ℕ) ⊗ (2 : ℕ)) = false := by decide
    have hf1 : F.obj ((1 : ℕ) ⊗ (2 : ℕ)) = true := by decide
    rw [hf0, hf1] at hle
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
  exact ⟨ℕ, cat, M, S, W, htensor, 0, 1, 2, f, hfW, hnotIso⟩

private lemma main_proof :
    (∀ {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative]
      (_ : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g))
      (L : C ⥤ D) [L.IsLocalization W],
      (L.prod L).IsLocalization (W.prod W) ∧
        (∃ M : MonoidalCategory D,
          letI : MonoidalCategory D := M
          ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided)) ∧
    (∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z))) :=
  ⟨fun W _ htensor L _ => part1 W htensor L, part2⟩

end OMA.S_mo_255996.Proof

theorem OMA.solution : type_of% @OMA.S_mo_255996.main :=
  OMA.S_mo_255996.Proof.main_proof
