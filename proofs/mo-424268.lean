import OMAStatements.S_mo_424268
import Mathlib

open CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev zZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

def dd424 (i : ℤ) : (fun _ : ℤ => zZ) i ⟶ (fun _ : ℤ => zZ) (i + 1) :=
  if i = 1 then 𝟙 zZ else 0

lemma dd424_sq (i : ℤ) : dd424 i ≫ dd424 (i + 1) = 0 := by
  unfold dd424
  by_cases h : i = 1
  · subst h; simp
  · simp [h]

abbrev cx424 : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ : ℤ => zZ) dd424 dd424_sq

lemma cx424_d12 : cx424.d 1 2 = 𝟙 zZ := by
  have := CochainComplex.of_d (fun _ : ℤ => zZ) dd424 1
  simp only [dd424, if_true] at this
  exact this

def hA (i j : ℤ) : cx424.X i ⟶ cx424.X j := if i = 2 ∧ j = 1 then 𝟙 zZ else 0
def hB (i j : ℤ) : cx424.X i ⟶ cx424.X j := if i = 1 ∧ j = 0 then 𝟙 zZ else 0

lemma hA_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) : hA i j = 0 := by
  unfold hA
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact h (by simp)

lemma hB_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) : hB i j = 0 := by
  unfold hB
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact h (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro H
  let α := Homotopy.nullHomotopy hA hA_zero
  let β := Homotopy.nullHomotopy hB hB_zero
  have e := H cx424 cx424 cx424 _ _ _ _ α β
  have e2 := congrArg (fun K => K.hom 1 0) e
  simp only [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom,
    HomologicalComplex.zero_f_apply, comp_zero, zero_comp, add_zero, zero_add, α, β,
    Homotopy.nullHomotopy] at e2
  have hf1 : (Homotopy.nullHomotopicMap hA).f 1 = 𝟙 zZ := by
    rw [Homotopy.nullHomotopicMap_f (k₂ := 0) (k₀ := 2) (by simp) (by simp), cx424_d12]
    simp [hA]
  rw [hf1] at e2
  have h10A : hA 1 0 = 0 := by simp [hA]
  have h10B : hB 1 0 = 𝟙 zZ := by simp [hB]
  have e3 : (0 : zZ ⟶ zZ) = 𝟙 zZ := by
    simpa [h10A, h10B] using e2
  have := congrArg (fun f : zZ ⟶ zZ => f.hom (1 : ℤ)) e3
  simp at this

end
