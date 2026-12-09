import OMAStatements.S_mo_455414

-- Problem: finite generation and finite presentation of quotients (MathOverflow 455414)
-- Upstream: formal-conjectures statements/mo-455414.lean (declaration OMA.S_mo_455414.main)
-- Credit: @yhay81
-- The only nontrivial part: if G and G ⧸ N are finitely presented then N is finitely normally
-- generated. Key lemma: for surjections α : F_n → H and ψ : F_m → H from finitely generated free
-- groups with ker ψ finitely normally generated, ker α is too; lifting through each other with
-- θ, η, ker α is the normal closure of η(relators of ψ) and of the (xᵢ)⁻¹ η(θ(xᵢ)).

namespace OMA.P455414

open Function

theorem key {H : Type} [Group H] {n m : ℕ} (α : FreeGroup (Fin n) →* H)
    (ψ : FreeGroup (Fin m) →* H) (hα : Surjective α) (hψ : Surjective ψ)
    (hk : ψ.ker.IsFinitelyNormallyGenerated) : α.ker.IsFinitelyNormallyGenerated := by
  classical
  obtain ⟨S, hSfin, hS⟩ := hk
  let θ : FreeGroup (Fin n) →* FreeGroup (Fin m) :=
    FreeGroup.lift fun i => surjInv hψ (α (FreeGroup.of i))
  let η : FreeGroup (Fin m) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun j => surjInv hα (ψ (FreeGroup.of j))
  have hθ : ψ.comp θ = α := FreeGroup.ext_hom _ _ fun i => by
    simp [θ, surjInv_eq hψ]
  have hη : α.comp η = ψ := FreeGroup.ext_hom _ _ fun j => by
    simp [η, surjInv_eq hα]
  let T : Set (FreeGroup (Fin n)) :=
    η '' S ∪ Set.range fun i : Fin n => (FreeGroup.of i)⁻¹ * η (θ (FreeGroup.of i))
  refine ⟨T, (hSfin.image _).union (Set.finite_range _), le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro x (⟨s, hs, rfl⟩ | ⟨i, rfl⟩)
    · have hs' : s ∈ ψ.ker := hS ▸ Subgroup.subset_normalClosure hs
      rw [MonoidHom.mem_ker] at hs'
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hs', ← hη]
      rfl
    · dsimp only
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
      have : α (η (θ (FreeGroup.of i))) = α (FreeGroup.of i) := by
        rw [← MonoidHom.comp_apply α η, hη, ← MonoidHom.comp_apply ψ θ, hθ]
      rw [this, inv_mul_cancel]
  · intro w hw
    let M := Subgroup.normalClosure T
    have hagree : (QuotientGroup.mk' M).comp (η.comp θ) = QuotientGroup.mk' M :=
      FreeGroup.ext_hom _ _ fun i => by
        simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
        rw [eq_comm, QuotientGroup.eq]
        exact Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)
    have h1 : θ w ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hθ]
      exact hw
    have h2 : η (θ w) ∈ M := by
      rw [← hS] at h1
      have hle : Subgroup.normalClosure S ≤ (Subgroup.normalClosure (η '' S)).comap η :=
        Subgroup.normalClosure_le_normal fun s hs =>
          Subgroup.subset_normalClosure ⟨s, hs, rfl⟩
      exact Subgroup.normalClosure_mono Set.subset_union_left (hle h1)
    have h3 := DFunLike.congr_fun hagree w
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at h3
    rw [← QuotientGroup.eq_one_iff, ← h3, QuotientGroup.eq_one_iff]
    exact h2

end OMA.P455414

open OMA.P455414 in
theorem OMA.solution : type_of% @OMA.S_mo_455414.main := by
  refine ⟨fun G _ N _ hG => Group.fg_of_surjective (QuotientGroup.mk'_surjective N), ?_⟩
  intro G _ N _ hG
  constructor
  · intro hQ
    obtain ⟨n, φ, hφ, -⟩ := hG.out
    obtain ⟨m, ψ, hψ, hψk⟩ := hQ.out
    have hα : Function.Surjective ((QuotientGroup.mk' N).comp φ) :=
      (QuotientGroup.mk'_surjective N).comp hφ
    have hk := key ((QuotientGroup.mk' N).comp φ) ψ hα hψ hψk
    have hker : ((QuotientGroup.mk' N).comp φ).ker = N.comap φ := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rw [hker] at hk
    have := hk.map hφ
    rwa [Subgroup.map_comap_eq_self_of_surjective hφ] at this
  · intro hN
    exact Group.IsFinitelyPresented.quotient N hN
