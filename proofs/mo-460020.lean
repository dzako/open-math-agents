import OMAStatements.S_mo_460020
import Mathlib

open Set

namespace OMA.X460020

open OMA.S_mo_460020

theorem tot_mem {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∈ D) :
    totalize D f x = some (f ⟨x, hx⟩) := by
  unfold totalize; rw [dif_pos hx]

theorem tot_nmem {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∉ D) :
    totalize D f x = none := by
  unfold totalize; rw [dif_neg hx]

end OMA.X460020

open Set OMA.S_mo_460020 OMA.X460020 in
theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f
  intro inst
  have hopen : ∀ U : Set (Option Y), IsOpen U ↔
      (IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)) := fun U => Iff.rfl
  refine ⟨⟨fun hc => ⟨?_, ?_⟩, fun ⟨hD, hf⟩ => ?_⟩, fun K _ U hU => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hU : IsOpen (range (Option.some : Y → Option Y)) := by
      rw [hopen]
      refine ⟨?_, fun h => ?_⟩
      · have : (Option.some ⁻¹' range (Option.some : Y → Option Y)) = univ := by
          ext y; simp
        rw [this]; exact isOpen_univ
      · obtain ⟨y, hy⟩ := h; exact absurd hy (by simp)
    have := hc.isOpen_preimage _ hU
    have e : totalize D f ⁻¹' range Option.some = D := by
      ext x
      by_cases hx : x ∈ D
      · simp [tot_mem D f x hx, hx]
      · simp [tot_nmem D f x hx, hx]
    rwa [e] at this
  · rw [continuous_def]
    intro V hV
    have hU : IsOpen (Option.some '' V) := by
      rw [hopen]
      refine ⟨?_, fun h => ?_⟩
      · rw [preimage_image_eq _ (Option.some_injective Y)]; exact hV
      · obtain ⟨y, _, hy⟩ := h; exact absurd hy (by simp)
    have := (continuous_subtype_val (p := fun x => x ∈ D)).isOpen_preimage _ (hc.isOpen_preimage _ hU)
    have e : Subtype.val ⁻¹' (totalize D f ⁻¹' (Option.some '' V)) = f ⁻¹' V := by
      ext x
      simp [tot_mem D f x.1 x.2]
    rwa [e] at this
  · rw [continuous_def]
    intro U hU
    rw [hopen] at hU
    by_cases hn : none ∈ U
    · rw [hU.2 hn, preimage_univ]; exact isOpen_univ
    · have e : totalize D f ⁻¹' U = Subtype.val '' (f ⁻¹' (Option.some ⁻¹' U)) := by
        ext x
        constructor
        · intro hx
          by_cases hxD : x ∈ D
          · refine ⟨⟨x, hxD⟩, ?_, rfl⟩
            simp only [mem_preimage] at hx ⊢
            rwa [tot_mem D f x hxD] at hx
          · simp only [mem_preimage] at hx
            rw [tot_nmem D f x hxD] at hx
            exact absurd hx hn
        · rintro ⟨y, hy, rfl⟩
          simp only [mem_preimage] at hy ⊢
          rw [tot_mem D f y.1 y.2]
          exact hy
      rw [e]
      exact hD.isOpenMap_subtype_val _ (hf.isOpen_preimage _ hU.1)
  · by_cases hn : none ∈ U
    · left; exact ((hopen U).1 hU).2 hn
    · right
      intro x hxK
      have hx := h ⟨x, hxK, rfl⟩
      by_cases hxD : x ∈ D
      · refine ⟨hxD, ?_⟩
        rw [tot_mem D f x hxD] at hx
        exact hx
      · rw [tot_nmem D f x hxD] at hx
        exact absurd hx hn
  · rcases h with h | h
    · rw [h]; exact subset_univ _
    · rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨hxD, hfx⟩ := h x hxK
      rw [tot_mem D f x hxD]
      exact hfx
