import OMAStatements.S_mo_247808
import Mathlib

open CategoryTheory in
theorem c1_247808 {C D : Type*} [Category C] [Category D] {Fa Fx : C} (R : C ⥤ D) {B : D}
    (ia : R.obj Fa ≅ B) (ix : R.obj Fx ≅ B) (γ : Fa ≅ Fx)
    (hγ : R.mapIso γ = ia ≪≫ ix.symm) (u : Fa ≅ Fa) :
    ix.symm ≪≫ R.mapIso (γ.symm ≪≫ u ≪≫ γ) ≪≫ ix = ia.symm ≪≫ R.mapIso u ≪≫ ia := by
  have hγ' : R.map γ.hom = ia.hom ≫ ix.inv := congrArg Iso.hom hγ
  have hγi : R.map γ.inv = ix.hom ≫ ia.inv := congrArg Iso.inv hγ
  ext; simp [hγ', hγi]

open CategoryTheory in
theorem c2_247808 {C : Type*} [Category C] {Fa Fx : C} (γ δ : Fa ≅ Fx) (u : Fa ≅ Fa) :
    δ.symm ≪≫ u ≪≫ δ = (γ.symm ≪≫ δ).symm ≪≫ (γ.symm ≪≫ u ≪≫ γ) ≪≫ (γ.symm ≪≫ δ) := by
  ext; simp

open CategoryTheory in
theorem c3_247808 {C : Type*} [Category C] {Fa Fx : C} (γ : Fa ≅ Fx) (k : Fx ≅ Fx) (u : Fa ≅ Fa) :
    k.symm ≪≫ (γ.symm ≪≫ u ≪≫ γ) ≪≫ k = (γ ≪≫ k).symm ≪≫ u ≪≫ (γ ≪≫ k) := by
  ext; simp

open CategoryTheory in
theorem c4_247808 {C D : Type*} [Category C] [Category D] {Fa Fx : C} (R : C ⥤ D) {B : D}
    (ia : R.obj Fa ≅ B) (ix : R.obj Fx ≅ B) (γ δ : Fa ≅ Fx)
    (hγ : R.mapIso γ = ia ≪≫ ix.symm) (hδ : R.mapIso δ = ia ≪≫ ix.symm) :
    R.mapIso (γ.symm ≪≫ δ) = Iso.refl _ := by
  have hγi : R.map γ.inv = ix.hom ≫ ia.inv := congrArg Iso.inv hγ
  have hδ' : R.map δ.hom = ia.hom ≫ ix.inv := congrArg Iso.hom hδ
  ext; simp [hγi, hδ']

open CategoryTheory in
theorem c5_247808 {C D : Type*} [Category C] [Category D] {Fa Fx : C} (R : C ⥤ D) {B : D}
    (ia : R.obj Fa ≅ B) (ix : R.obj Fx ≅ B) (γ : Fa ≅ Fx) (k : Fx ≅ Fx)
    (hγ : R.mapIso γ = ia ≪≫ ix.symm) (hk : R.mapIso k = Iso.refl _) :
    R.mapIso (γ ≪≫ k) = ia ≪≫ ix.symm := by
  have hγ' : R.map γ.hom = ia.hom ≫ ix.inv := congrArg Iso.hom hγ
  have hk' : R.map k.hom = 𝟙 _ := congrArg Iso.hom hk
  ext; simp [hγ', hk']

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_247808.main := by
  intro C D _ _ Fa Fx R B ia ix s hs γ hγ
  refine ⟨fun g => ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [c1_247808 R ia ix γ hγ (s g)]; exact hs g
  · rintro ⟨δ, hδ, ht⟩
    refine ⟨γ.symm ≪≫ δ, c4_247808 R ia ix γ δ hγ hδ, fun g => ?_⟩
    rw [ht g]; exact c2_247808 γ δ (s g)
  · rintro ⟨k, hk, ht⟩
    refine ⟨γ ≪≫ k, c5_247808 R ia ix γ k hγ hk, fun g => ?_⟩
    rw [ht g]; exact c3_247808 γ k (s g)
