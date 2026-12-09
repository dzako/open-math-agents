import OMAStatements.S_mo_413182
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  intro C _ _ _ X n
  have h1 : OMA.S_mo_413182.perm X n 1 = 𝟙 _ := by
    unfold OMA.S_mo_413182.perm; ext i; simp
  have h2 : ∀ σ τ, OMA.S_mo_413182.perm X n (σ * τ) =
      OMA.S_mo_413182.perm X n σ ≫ OMA.S_mo_413182.perm X n τ := by
    intro σ τ; unfold OMA.S_mo_413182.perm; ext i; simp [Equiv.Perm.mul_apply]
  refine ⟨h1, h2, ?_⟩
  let f : {g : (∏ᶜ fun _ : Fin n => X) ⟶ (∏ᶜ fun _ : Fin n => X) //
      ∃ σ, g = OMA.S_mo_413182.perm X n σ} → ((∏ᶜ fun _ : Fin n => X) ⟶ (∏ᶜ fun _ : Fin n => X)) :=
    fun g => g.1
  haveI : Nonempty {g : (∏ᶜ fun _ : Fin n => X) ⟶ (∏ᶜ fun _ : Fin n => X) //
      ∃ σ, g = OMA.S_mo_413182.perm X n σ} := ⟨⟨_, 1, rfl⟩⟩
  refine ⟨wideCoequalizer f, wideCoequalizer.π f, fun σ => ?_, fun Y g hg => ?_⟩
  · have := wideCoequalizer.condition f ⟨_, σ, rfl⟩ ⟨_, 1, rfl⟩
    simpa [f, h1] using this
  · have hc : ∀ j₁ j₂, f j₁ ≫ g = f j₂ ≫ g := by
      rintro ⟨_, σ, rfl⟩ ⟨_, τ, rfl⟩
      simp only [f, hg]
    refine ⟨wideCoequalizer.desc g hc, wideCoequalizer.π_desc _ _, fun k hk => ?_⟩
    apply wideCoequalizer.hom_ext
    rw [hk, wideCoequalizer.π_desc]
