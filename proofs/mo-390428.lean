import OMAStatements.S_mo_390428
import Mathlib

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ X Y f ⟨i, hi⟩ a h
  have hf : f ≫ (ρ_ Y).inv ≫ (Y ◁ a) ≫ (ρ_ Y).hom = f := by
    rw [← Category.assoc f, rightUnitor_inv_naturality, Category.assoc,
      ← Category.assoc (f ▷ _), ← MonoidalCategory.tensorHom_def]
    exact h
  have hnat : ∀ g : 𝟙_ C ⟶ Y, g ≫ (ρ_ Y).inv ≫ (Y ◁ a) ≫ (ρ_ Y).hom = a ≫ g := by
    intro g
    rw [← Category.assoc g, rightUnitor_inv_naturality, Category.assoc,
      ← Category.assoc (g ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc, rightUnitor_naturality,
      ← Category.assoc (_ ◁ a), ← MonoidalCategory.unitors_equal, leftUnitor_naturality, ← MonoidalCategory.unitors_inv_equal]
    simp
  have h3 := hnat (i ≫ f)
  rw [Category.assoc i f, hf] at h3
  exact (cancel_mono (i ≫ f)).1 (by rw [← h3, Category.id_comp])
