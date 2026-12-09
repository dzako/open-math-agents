import OMAStatements.S_mo_133747
import Mathlib

namespace OMA.P_mo_133747

open OMA.S_mo_133747 Set Matroid

private noncomputable def injMatroid {α β : Type*} [Finite α] (E : Set α) (f : α → β) :
    Matroid α :=
  (IndepMatroid.ofFinite
    (E := E)
    (hE := Set.toFinite E)
    (Indep := fun I => I ⊆ E ∧ Set.InjOn f I)
    (indep_empty := ⟨empty_subset _, injOn_empty _⟩)
    (indep_subset := fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (indep_aug := by
      intro I J hI hJ hcard
      have hIfin : I.Finite := Set.toFinite I
      have hJfin : J.Finite := Set.toFinite J
      have hncardI : (f '' I).ncard = I.ncard := hI.2.ncard_image
      have hncardJ : (f '' J).ncard = J.ncard := hJ.2.ncard_image
      have hlt : (f '' I).ncard < (f '' J).ncard := by
        rw [hncardI, hncardJ]
        exact hcard
      have hnot : ¬ f '' J ⊆ f '' I := by
        intro hsub
        have hle := Set.ncard_le_ncard hsub (hIfin.image f)
        omega
      obtain ⟨y, hyJ, hyI⟩ := Set.not_subset.mp hnot
      obtain ⟨e, heJ, rfl⟩ := hyJ
      have heI : e ∉ I := fun h => hyI ⟨e, h, rfl⟩
      refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, ?_⟩
      rw [Set.injOn_insert heI]
      exact ⟨hI.2, fun h => hyI h⟩)
    (subset_ground := fun _ hI => hI.1)).matroid

private lemma injMatroid_E {α β : Type*} [Finite α] (E : Set α) (f : α → β) :
    (injMatroid E f).E = E := rfl

private lemma injMatroid_indep {α β : Type*} [Finite α] (E : Set α) (f : α → β) (I : Set α) :
    (injMatroid E f).Indep I ↔ I ⊆ E ∧ Set.InjOn f I := by
  simp [injMatroid]

end OMA.P_mo_133747

theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  intro n _ region allowed
  let M : Fin 4 → Matroid (OMA.S_mo_133747.Entry n) := ![
    OMA.P_mo_133747.injMatroid allowed Prod.fst,
    OMA.P_mo_133747.injMatroid allowed (fun e => (e.1.1, e.2)),
    OMA.P_mo_133747.injMatroid allowed (fun e => (e.1.2, e.2)),
    OMA.P_mo_133747.injMatroid allowed (fun e => (region e.1, e.2))
  ]
  refine ⟨M, ?_, ?_⟩
  · intro j
    fin_cases j <;> rfl
  · intro I
    constructor
    · rintro ⟨hsurj, hindep⟩
      have h0 := (OMA.P_mo_133747.injMatroid_indep allowed Prod.fst I).1 (hindep 0)
      have h1 := (OMA.P_mo_133747.injMatroid_indep allowed (fun e => (e.1.1, e.2)) I).1 (hindep 1)
      have h2 := (OMA.P_mo_133747.injMatroid_indep allowed (fun e => (e.1.2, e.2)) I).1 (hindep 2)
      have h3 := (OMA.P_mo_133747.injMatroid_indep allowed (fun e => (region e.1, e.2)) I).1 (hindep 3)
      let g : OMA.S_mo_133747.Cell n → Fin n :=
        fun c => (Classical.choose (hsurj (Set.mem_univ c))).2
      have hg_mem : ∀ c, (c, g c) ∈ I := by
        intro c
        have hc := Classical.choose_spec (hsurj (Set.mem_univ c))
        have heq : (c, g c) = Classical.choose (hsurj (Set.mem_univ c)) := by
          ext <;> simp [g, hc.2]
        rw [heq]
        exact hc.1
      refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro c
        exact h0.1 (hg_mem c)
      · intro c₁ c₂ heq
        have hmem := h1.2 (hg_mem c₁) (hg_mem c₂) heq
        exact congrArg Prod.fst hmem
      · intro c₁ c₂ heq
        have hmem := h2.2 (hg_mem c₁) (hg_mem c₂) heq
        exact congrArg Prod.fst hmem
      · intro c₁ c₂ heq
        have hmem := h3.2 (hg_mem c₁) (hg_mem c₂) heq
        exact congrArg Prod.fst hmem
      · ext e
        constructor
        · intro he
          refine ⟨e.1, ?_⟩
          have heq := h0.2 (hg_mem e.1) he rfl
          exact heq
        · rintro ⟨c, rfl⟩
          exact hg_mem c
    · rintro ⟨g, ⟨hallow, hinj1, hinj2, hinj3⟩, rfl⟩
      constructor
      · intro c _
        exact ⟨(c, g c), ⟨c, rfl⟩, rfl⟩
      · intro j
        have hsub : Set.range (fun c => (c, g c)) ⊆ allowed := by
          rintro _ ⟨c, rfl⟩
          exact hallow c
        fin_cases j <;> dsimp [M]
        · rw [OMA.P_mo_133747.injMatroid_indep]
          refine ⟨hsub, ?_⟩
          rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
          dsimp only at heq
          subst heq
          rfl
        · rw [OMA.P_mo_133747.injMatroid_indep]
          refine ⟨hsub, ?_⟩
          rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
          have hc := hinj1 heq
          subst hc
          rfl
        · rw [OMA.P_mo_133747.injMatroid_indep]
          refine ⟨hsub, ?_⟩
          rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
          have hc := hinj2 heq
          subst hc
          rfl
        · rw [OMA.P_mo_133747.injMatroid_indep]
          refine ⟨hsub, ?_⟩
          rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
          have hc := hinj3 heq
          subst hc
          rfl
