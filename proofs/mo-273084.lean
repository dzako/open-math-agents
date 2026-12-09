import OMAStatements.S_mo_273084
import Mathlib

namespace OMA.P273084

open OMA.S_mo_273084

theorem closure_preserves {n : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GenLin n)
    (W : Submodule ℂ (V n)) (hW : Invariant (Set.range ρ) W) (g : GenLin n)
    (hg : InClosure ρ g) : ∀ w ∈ W, (g : E n) w ∈ W := by
  intro w hw
  by_contra hgw
  obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hgw inferInstance
  let ℓ : Module.Dual ℂ (E n) := φ ∘ₗ (LinearMap.applyₗ (R := ℂ) w)
  have hℓ : ∀ T : E n, ℓ T = φ (T w) := fun T => rfl
  have hφW' : ∀ v ∈ W, φ v = 0 := by
    intro v hv
    have : φ v ∈ W.map φ := Submodule.mem_map_of_mem hv
    rw [hφW] at this
    exact this
  have := hg (MvPolynomial.X ℓ) (fun γ => by
    rw [MvPolynomial.eval_X, hℓ]
    exact hφW' _ (hW _ ⟨γ, rfl⟩ w hw))
  rw [MvPolynomial.eval_X, hℓ] at this
  exact hφ this

theorem inClosure_range {n : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GenLin n) (γ : Γ) :
    InClosure ρ (ρ γ) := fun p hp => hp γ

theorem unit_apply_inv {n : ℕ} (a : GenLin n) (y : V n) :
    (a : E n) (((a⁻¹ : GenLin n) : E n) y) = y := by
  rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Module.End.one_apply]

end OMA.P273084

open OMA.S_mo_273084 OMA.P273084 in
theorem OMA.solution : type_of% @OMA.S_mo_273084.main := by
  intro Γ _ n ρ hcr N hNcl hNnorm hunip
  let W : Submodule ℂ (V n) :=
    { carrier := {v | ∀ u ∈ N, (u : E n) v = v}
      add_mem' := fun ha hb u hu => by simp [map_add, ha u hu, hb u hu]
      zero_mem' := fun u _ => by simp
      smul_mem' := fun c v hv u hu => by simp [map_smul, hv u hu] }
  have hWinv : Invariant (Set.range ρ) W := by
    rintro _ ⟨γ, rfl⟩ v hv u hu
    have hconj := hNnorm (ρ γ⁻¹) (inClosure_range ρ γ⁻¹) u hu
    have h1 := hv _ hconj
    rw [map_inv, inv_inv] at h1
    simp only [Units.val_mul, Module.End.mul_apply] at h1
    have h2 := congrArg (fun y => (ρ γ : E n) y) h1
    rw [unit_apply_inv] at h2
    exact h2
  obtain ⟨U, hWU, hUinv⟩ := hcr W hWinv
  have hUN : ∀ u ∈ N, ∀ v ∈ U, (u : E n) v ∈ U :=
    fun u hu v hv => closure_preserves ρ U hUinv u (hNcl u hu) v hv
  obtain ⟨r, F, hF0, hFr, hFm, hFu⟩ := hunip
  have hUbot : U = ⊥ := by
    by_contra hne
    have hex : ∃ i, U ⊓ F i ≠ ⊥ := ⟨r, by rw [hFr, inf_top_eq]; exact hne⟩
    classical
    let i0 := Nat.find hex
    have hi0 : U ⊓ F i0 ≠ ⊥ := Nat.find_spec hex
    have hi0pos : i0 ≠ 0 := by
      intro h
      apply hi0
      rw [h, hF0, inf_bot_eq]
    obtain ⟨j, hj⟩ : ∃ j, i0 = j + 1 := ⟨i0 - 1, by omega⟩
    have hmin : U ⊓ F j = ⊥ := by
      have := Nat.find_min hex (show j < i0 by omega)
      push Not at this
      exact this
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi0
    have hvU : v ∈ U := (Submodule.mem_inf.1 hv).1
    have hvF : v ∈ F (j+1) := by rw [← hj]; exact (Submodule.mem_inf.1 hv).2
    have hvW : v ∈ W := by
      intro u hu
      have h1 : (u : E n) v - v ∈ U ⊓ F j :=
        Submodule.mem_inf.2 ⟨Submodule.sub_mem _ (hUN u hu v hvU) hvU, hFu j u hu v hvF⟩
      rw [hmin, Submodule.mem_bot, sub_eq_zero] at h1
      exact h1
    have : v ∈ W ⊓ U := Submodule.mem_inf.2 ⟨hvW, hvU⟩
    rw [hWU.inf_eq_bot, Submodule.mem_bot] at this
    exact hv0 this
  have hWtop : W = ⊤ := by
    have := hWU.sup_eq_top
    rw [hUbot, sup_bot_eq] at this
    exact this
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ W := by rw [hWtop]; trivial
  simpa using hv u hu
