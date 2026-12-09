import OMAStatements.S_mo_352607
import Mathlib

namespace OMA.S_mo_352607.P
open CategoryTheory CategoryTheory.Limits Opposite

lemma move {J : Type*} [Category J] (F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat) [HasCoend F] {i k : J}
    (s : i ⟶ k) (r : k ⟶ i) (h : s ≫ r = 𝟙 i) (y : (F.obj (op i)).obj i) :
    ∃ y' : (F.obj (op k)).obj k, coend.ι F k y' = coend.ι F i y := by
  refine ⟨(F.map r.op).app k ((F.obj (op i)).map s y), ?_⟩
  have := ConcreteCategory.congr_hom (coend.condition F r) ((F.obj (op i)).map s y)
  simp only [ConcreteCategory.comp_apply] at this
  have e : (F.obj (op i)).map r ((F.obj (op i)).map s y) = y := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]; simp
  rw [this, e]

end OMA.S_mo_352607.P

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_352607.P in
theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ hJ hret F _ x
  let X : AddCommGrpCat := coend F
  let S : AddSubgroup X :=
    { carrier := {x | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = x}
      zero_mem' := by
        obtain ⟨j⟩ := hJ
        exact ⟨j, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨i, y, rfl⟩ ⟨j, y', rfl⟩
        obtain ⟨k, ⟨si, ri, hi⟩, ⟨sj, rj, hj⟩⟩ := hret i j
        obtain ⟨a, ha⟩ := move F si ri hi y
        obtain ⟨b, hb⟩ := move F sj rj hj y'
        exact ⟨k, a + b, by rw [map_add, ha, hb]⟩
      neg_mem' := by
        rintro _ ⟨j, y, rfl⟩
        exact ⟨j, -y, map_neg _ _⟩ }
  let π : coend F ⟶ AddCommGrpCat.of (X ⧸ S) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  have hπ : π = 0 := by
    apply coend.hom_ext
    intro j
    ext y
    simp only [π, ConcreteCategory.comp_apply, Limits.comp_zero]
    show (QuotientAddGroup.mk' S) (coend.ι F j y) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨j, y, rfl⟩
  have hx := ConcreteCategory.congr_hom hπ x
  have hx' : (QuotientAddGroup.mk' S) x = 0 := hx
  exact (QuotientAddGroup.eq_zero_iff _).mp hx'
