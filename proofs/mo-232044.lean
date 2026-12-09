import OMAStatements.S_mo_232044
import Mathlib

/-!
# The mapping-cone obstruction for a prescribed quasi-isomorphism

Proves `OMA.S_mo_232044.main` for any ring `R`, cochain complexes `C D : CochainComplex (ModuleCat R) ℤ`,
and chain map `f : C ⟶ D`:
- If `f` extends to a `HomotopyEquiv C D` with inverse `g` and homotopies `α : 𝟙 C ~ f ≫ g`,
  `β : 𝟙 D ~ g ≫ f`, we construct an explicit contracting homotopy on `CochainComplex.mappingCone f`
  via `CochainComplex.mappingCone.descHomotopy`.
- Conversely, a contracting homotopy `H : Homotopy (𝟙 (mappingCone f)) 0` yields a cochain `ζ` of
  degree `-1` with `δ (-1) 0 ζ = Cochain.ofHom (𝟙 _)`, from whose components `inr ≫ ζ ≫ fst`,
  `inl ≫ ζ ≫ fst`, and `inr ≫ ζ ≫ snd` we extract `g : D ⟶ C` and homotopies `f ≫ g ~ 𝟙 C`,
  `g ≫ f ~ 𝟙 D`.
-/

open CategoryTheory
open CochainComplex.HomComplex

namespace OMA.P_mo_232044

private lemma δ_ofHom {R : Type} [Ring R] {X Y : CochainComplex (ModuleCat R) ℤ}
    (h : X ⟶ Y) (m : ℤ) : δ 0 m (Cochain.ofHom h) = 0 :=
  (Cocycle.ofHom h).δ_eq_zero m

private lemma comp_sub {R : Type} [Ring R] {X Y Z : CochainComplex (ModuleCat R) ℤ}
    {n₁ n₂ n₁₂ : ℤ} (z₁ : Cochain X Y n₁) (z₂ z₂' : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    z₁.comp (z₂ - z₂') h = z₁.comp z₂ h - z₁.comp z₂' h := by
  rw [sub_eq_add_neg, Cochain.comp_add, Cochain.comp_neg, ← sub_eq_add_neg]

private lemma sub_comp {R : Type} [Ring R] {X Y Z : CochainComplex (ModuleCat R) ℤ}
    {n₁ n₂ n₁₂ : ℤ} (z₁ z₁' : Cochain X Y n₁) (z₂ : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    (z₁ - z₁').comp z₂ h = z₁.comp z₂ h - z₁'.comp z₂ h := by
  rw [sub_eq_add_neg, Cochain.add_comp, Cochain.neg_comp, ← sub_eq_add_neg]

private lemma negOnePow_one_smul {R : Type} [Ring R] {X Y : CochainComplex (ModuleCat R) ℤ}
    {n : ℤ} (z : Cochain X Y n) : (1 : ℤ).negOnePow • z = -z := by
  rw [Int.negOnePow_one]
  exact neg_one_smul ℤ z

private lemma negOnePow_neg_one_smul {R : Type} [Ring R] {X Y : CochainComplex (ModuleCat R) ℤ}
    {n : ℤ} (z : Cochain X Y n) : (-1 : ℤ).negOnePow • z = -z := by
  rw [Int.negOnePow_neg]
  exact negOnePow_one_smul z

end OMA.P_mo_232044

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  constructor
  · rintro ⟨e, he⟩
    let g : D ⟶ C := e.inv
    have hFG : Homotopy (𝟙 C) (f ≫ g) := (he ▸ e.homotopyHomInvId).symm
    have hGF : Homotopy (𝟙 D) (g ≫ f) := (he ▸ e.homotopyInvHomId).symm
    obtain ⟨α, hα⟩ := (Cochain.equivHomotopy (𝟙 C) (f ≫ g)) hFG
    obtain ⟨β, hβ⟩ := (Cochain.equivHomotopy (𝟙 D) (g ≫ f)) hGF
    have hδα : δ (-1) 0 α = Cochain.ofHom (𝟙 C) - Cochain.ofHom (f ≫ g) :=
      eq_sub_of_add_eq hα.symm
    have hδβ : δ (-1) 0 β = Cochain.ofHom (𝟙 D) - Cochain.ofHom (g ≫ f) :=
      eq_sub_of_add_eq hβ.symm
    let γ₂ : Cochain D (CochainComplex.mappingCone f) (-1) :=
      (Cochain.ofHom g).comp (CochainComplex.mappingCone.inl f) (by decide : (0 : ℤ) + -1 = -1) +
        β.comp (Cochain.ofHom (CochainComplex.mappingCone.inr f)) (by decide : (-1 : ℤ) + 0 = -1)
    have hγ₂_t1 : δ (-1) 0
        ((Cochain.ofHom g).comp (CochainComplex.mappingCone.inl f)
          (by decide : (0 : ℤ) + -1 = -1)) =
        Cochain.ofHom (g ≫ f ≫ CochainComplex.mappingCone.inr f) := by
      rw [δ_comp _ _ (by decide : (0 : ℤ) + -1 = -1) 1 0 0 (by decide) (by decide) (by decide)]
      rw [OMA.P_mo_232044.δ_ofHom g 1, Cochain.zero_comp, smul_zero, add_zero]
      rw [CochainComplex.mappingCone.δ_inl f, ← Cochain.ofHom_comp]
    have hγ₂_t2 : δ (-1) 0
        (β.comp (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          (by decide : (-1 : ℤ) + 0 = -1)) =
        Cochain.ofHom (CochainComplex.mappingCone.inr f) -
          Cochain.ofHom (g ≫ f ≫ CochainComplex.mappingCone.inr f) := by
      rw [δ_comp _ _ (by decide : (-1 : ℤ) + 0 = -1) 0 1 0 (by decide) (by decide) (by decide)]
      rw [OMA.P_mo_232044.δ_ofHom (CochainComplex.mappingCone.inr f) 1, Cochain.comp_zero, zero_add]
      rw [Int.negOnePow_zero, one_smul, hδβ, OMA.P_mo_232044.sub_comp]
      rw [Cochain.id_comp, ← Cochain.ofHom_comp, Category.assoc]
    have hγ₂ : Cochain.ofHom (CochainComplex.mappingCone.inr f ≫ 𝟙 (CochainComplex.mappingCone f)) =
        δ (-1) 0 γ₂ + Cochain.ofHom (CochainComplex.mappingCone.inr f ≫ 0) := by
      rw [Category.comp_id, Limits.comp_zero, Cochain.ofHom_zero, add_zero]
      dsimp [γ₂]
      rw [δ_add, hγ₂_t1, hγ₂_t2]
      abel
    let η : Cochain C D (-1) :=
      (Cochain.ofHom f).comp β (by decide : (0 : ℤ) + -1 = -1) -
        α.comp (Cochain.ofHom f) (by decide : (-1 : ℤ) + 0 = -1)
    have hδη : δ (-1) 0 η = 0 := by
      dsimp [η]
      rw [δ_sub]
      have ht1 : δ (-1) 0 ((Cochain.ofHom f).comp β (by decide : (0 : ℤ) + -1 = -1)) =
          Cochain.ofHom f - Cochain.ofHom (f ≫ g ≫ f) := by
        rw [δ_comp _ _ (by decide : (0 : ℤ) + -1 = -1) 1 0 0 (by decide) (by decide) (by decide)]
        rw [OMA.P_mo_232044.δ_ofHom f 1, Cochain.zero_comp, smul_zero, add_zero]
        rw [hδβ, OMA.P_mo_232044.comp_sub, Cochain.comp_id, ← Cochain.ofHom_comp]
      have ht2 : δ (-1) 0 (α.comp (Cochain.ofHom f) (by decide : (-1 : ℤ) + 0 = -1)) =
          Cochain.ofHom f - Cochain.ofHom (f ≫ g ≫ f) := by
        rw [δ_comp _ _ (by decide : (-1 : ℤ) + 0 = -1) 0 1 0 (by decide) (by decide) (by decide)]
        rw [OMA.P_mo_232044.δ_ofHom f 1, Cochain.comp_zero, zero_add]
        rw [Int.negOnePow_zero, one_smul, hδα, OMA.P_mo_232044.sub_comp, Cochain.id_comp,
          ← Cochain.ofHom_comp, Category.assoc]
      rw [ht1, ht2, sub_self]
    let γ₁ : Cochain C (CochainComplex.mappingCone f) (-2) :=
      -(α.comp (CochainComplex.mappingCone.inl f) (by decide : (-1 : ℤ) + -1 = -2)) -
        ((η.comp β (by decide : (-1 : ℤ) + -1 = -2)).comp
          (Cochain.ofHom (CochainComplex.mappingCone.inr f)) (by decide : (-2 : ℤ) + 0 = -2)) -
        ((η.comp (Cochain.ofHom g) (by decide : (-1 : ℤ) + 0 = -1)).comp
          (CochainComplex.mappingCone.inl f) (by decide : (-1 : ℤ) + -1 = -2))
    have ht_α : δ (-2) (-1)
        (-(α.comp (CochainComplex.mappingCone.inl f) (by decide : (-1 : ℤ) + -1 = -2))) =
        CochainComplex.mappingCone.inl f -
          (Cochain.ofHom (f ≫ g)).comp (CochainComplex.mappingCone.inl f)
            (by decide : (0 : ℤ) + -1 = -1) -
          (α.comp (Cochain.ofHom f) (by decide : (-1 : ℤ) + 0 = -1)).comp
            (Cochain.ofHom (CochainComplex.mappingCone.inr f))
            (by decide : (-1 : ℤ) + 0 = -1) := by
      rw [δ_neg]
      rw [δ_comp _ _ (by decide : (-1 : ℤ) + -1 = -2) 0 0 (-1) (by decide) (by decide) (by decide)]
      rw [CochainComplex.mappingCone.δ_inl f, Cochain.ofHom_comp]
      rw [← Cochain.comp_assoc α (Cochain.ofHom f)
        (Cochain.ofHom (CochainComplex.mappingCone.inr f))
        (by decide : (-1 : ℤ) + 0 = -1) (by decide : (0 : ℤ) + 0 = 0)
        (by decide : (-1 : ℤ) + 0 + 0 = -1)]
      rw [OMA.P_mo_232044.negOnePow_neg_one_smul, hδα, OMA.P_mo_232044.sub_comp]
      rw [Cochain.id_comp]
      abel
    have ht_ηβ : δ (-2) (-1)
        ((η.comp β (by decide : (-1 : ℤ) + -1 = -2)).comp
          (Cochain.ofHom (CochainComplex.mappingCone.inr f)) (by decide : (-2 : ℤ) + 0 = -2)) =
        η.comp (Cochain.ofHom (CochainComplex.mappingCone.inr f))
            (by decide : (-1 : ℤ) + 0 = -1) -
          (η.comp (Cochain.ofHom (g ≫ f)) (by decide : (-1 : ℤ) + 0 = -1)).comp
            (Cochain.ofHom (CochainComplex.mappingCone.inr f))
            (by decide : (-1 : ℤ) + 0 = -1) := by
      rw [δ_comp _ _ (by decide : (-2 : ℤ) + 0 = -2) (-1) 1 (-1)
        (by decide) (by decide) (by decide)]
      rw [OMA.P_mo_232044.δ_ofHom (CochainComplex.mappingCone.inr f) 1, Cochain.comp_zero, zero_add]
      rw [Int.negOnePow_zero, one_smul]
      rw [δ_comp _ _ (by decide : (-1 : ℤ) + -1 = -2) 0 0 (-1) (by decide) (by decide) (by decide)]
      rw [hδη, Cochain.zero_comp, smul_zero, add_zero, hδβ, OMA.P_mo_232044.comp_sub]
      rw [Cochain.comp_id, OMA.P_mo_232044.sub_comp]
    have ht_ηg : δ (-2) (-1)
        ((η.comp (Cochain.ofHom g) (by decide : (-1 : ℤ) + 0 = -1)).comp
          (CochainComplex.mappingCone.inl f) (by decide : (-1 : ℤ) + -1 = -2)) =
        (η.comp (Cochain.ofHom (g ≫ f)) (by decide : (-1 : ℤ) + 0 = -1)).comp
          (Cochain.ofHom (CochainComplex.mappingCone.inr f)) (by decide : (-1 : ℤ) + 0 = -1) := by
      rw [δ_comp _ _ (by decide : (-1 : ℤ) + -1 = -2) 0 0 (-1) (by decide) (by decide) (by decide)]
      have hδ_ηg : δ (-1) 0 (η.comp (Cochain.ofHom g) (by decide : (-1 : ℤ) + 0 = -1)) = 0 := by
        rw [δ_comp _ _ (by decide : (-1 : ℤ) + 0 = -1) 0 1 0 (by decide) (by decide) (by decide)]
        rw [OMA.P_mo_232044.δ_ofHom g 1, Cochain.comp_zero, zero_add, hδη, Cochain.zero_comp,
          smul_zero]
      rw [hδ_ηg, Cochain.zero_comp, smul_zero, add_zero]
      rw [CochainComplex.mappingCone.δ_inl f, Cochain.ofHom_comp]
      rw [← Cochain.comp_assoc (η.comp (Cochain.ofHom g) (by decide : (-1 : ℤ) + 0 = -1))
        (Cochain.ofHom f) (Cochain.ofHom (CochainComplex.mappingCone.inr f))
        (by decide : (-1 : ℤ) + 0 = -1) (by decide : (0 : ℤ) + 0 = 0)
        (by decide : (-1 : ℤ) + 0 + 0 = -1)]
      rw [Cochain.comp_assoc η (Cochain.ofHom g) (Cochain.ofHom f)
        (by decide : (-1 : ℤ) + 0 = -1) (by decide : (0 : ℤ) + 0 = 0)
        (by decide : (-1 : ℤ) + 0 + 0 = -1)]
      rw [← Cochain.ofHom_comp]
    have hγ₁ : (CochainComplex.mappingCone.inl f).comp
        (Cochain.ofHom (𝟙 (CochainComplex.mappingCone f))) (by decide : (-1 : ℤ) + 0 = -1) =
        δ (-2) (-1) γ₁ + (Cochain.ofHom f).comp γ₂ (by decide : (0 : ℤ) + -1 = -1) +
          (CochainComplex.mappingCone.inl f).comp (Cochain.ofHom 0)
            (by decide : (-1 : ℤ) + 0 = -1) := by
      rw [Cochain.comp_id, Cochain.ofHom_zero, Cochain.comp_zero, add_zero]
      have hfγ₂ : (Cochain.ofHom f).comp γ₂ (by decide : (0 : ℤ) + -1 = -1) =
          (Cochain.ofHom (f ≫ g)).comp (CochainComplex.mappingCone.inl f)
            (by decide : (0 : ℤ) + -1 = -1) +
            ((Cochain.ofHom f).comp β (by decide : (0 : ℤ) + -1 = -1)).comp
              (Cochain.ofHom (CochainComplex.mappingCone.inr f))
              (by decide : (-1 : ℤ) + 0 = -1) := by
        dsimp [γ₂]
        rw [Cochain.comp_add]
        rw [← Cochain.comp_assoc (Cochain.ofHom f) (Cochain.ofHom g)
          (CochainComplex.mappingCone.inl f)
          (by decide : (0 : ℤ) + 0 = 0) (by decide : (0 : ℤ) + -1 = -1)
          (by decide : (0 : ℤ) + 0 + -1 = -1)]
        rw [← Cochain.ofHom_comp]
        rw [← Cochain.comp_assoc (Cochain.ofHom f) β
          (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          (by decide : (0 : ℤ) + -1 = -1) (by decide : (-1 : ℤ) + 0 = -1)
          (by decide : (0 : ℤ) + -1 + 0 = -1)]
      have hη_exp : η.comp (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          (by decide : (-1 : ℤ) + 0 = -1) =
          ((Cochain.ofHom f).comp β (by decide : (0 : ℤ) + -1 = -1)).comp
            (Cochain.ofHom (CochainComplex.mappingCone.inr f)) (by decide : (-1 : ℤ) + 0 = -1) -
            (α.comp (Cochain.ofHom f) (by decide : (-1 : ℤ) + 0 = -1)).comp
              (Cochain.ofHom (CochainComplex.mappingCone.inr f))
              (by decide : (-1 : ℤ) + 0 = -1) := by
        dsimp [η]
        rw [OMA.P_mo_232044.sub_comp]
      dsimp [γ₁]
      rw [δ_sub, δ_sub, ht_α, ht_ηβ, ht_ηg, hfγ₂, hη_exp]
      abel
    exact ⟨CochainComplex.mappingCone.descHomotopy f
      (𝟙 (CochainComplex.mappingCone f)) 0 γ₁ γ₂ hγ₁ hγ₂⟩
  · rintro ⟨H⟩
    obtain ⟨ζ, hζ⟩ := (Cochain.equivHomotopy (𝟙 (CochainComplex.mappingCone f)) 0) H
    have hδζ : δ (-1) 0 ζ = Cochain.ofHom (𝟙 (CochainComplex.mappingCone f)) := by
      have h1 := hζ.symm
      rw [Cochain.ofHom_zero, add_zero] at h1
      exact h1
    let fstC : Cochain (CochainComplex.mappingCone f) C 1 :=
      (CochainComplex.mappingCone.fst f : Cocycle (CochainComplex.mappingCone f) C 1)
    have hδfstC : δ 1 2 fstC = 0 := (CochainComplex.mappingCone.fst f).δ_eq_zero 2
    let ζfst : Cochain (CochainComplex.mappingCone f) C 0 :=
      ζ.comp fstC (by decide : (-1 : ℤ) + 1 = 0)
    have hδζfst : δ 0 1 ζfst = -fstC := by
      have h1 : δ 0 1 (ζ.comp fstC (by decide : (-1 : ℤ) + 1 = 0)) =
          ζ.comp (δ 1 2 fstC) (by decide : (-1 : ℤ) + 2 = 1) +
            (1 : ℤ).negOnePow • (δ (-1) 0 ζ).comp fstC (by decide : (0 : ℤ) + 1 = 1) :=
        δ_comp ζ fstC (by decide : (-1 : ℤ) + 1 = 0) 0 2 1 (by decide) (by decide) (by decide)
      rw [hδfstC, Cochain.comp_zero, zero_add,
        OMA.P_mo_232044.negOnePow_one_smul, hδζ, Cochain.id_comp] at h1
      exact h1
    let g₀ : Cochain D C 0 :=
      (Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp ζfst
        (by decide : (0 : ℤ) + 0 = 0)
    have hδg₀ : δ 0 1 g₀ = 0 := by
      have h1 : δ 0 1 ((Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp ζfst
          (by decide : (0 : ℤ) + 0 = 0)) =
          (Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp (δ 0 1 ζfst)
            (by decide : (0 : ℤ) + 1 = 1) +
            (0 : ℤ).negOnePow •
              (δ 0 1 (Cochain.ofHom (CochainComplex.mappingCone.inr f))).comp ζfst
                (by decide : (1 : ℤ) + 0 = 1) :=
        δ_comp (Cochain.ofHom (CochainComplex.mappingCone.inr f)) ζfst
          (by decide : (0 : ℤ) + 0 = 0) 1 1 1 (by decide) (by decide) (by decide)
      rw [OMA.P_mo_232044.δ_ofHom (CochainComplex.mappingCone.inr f) 1, Cochain.zero_comp,
        smul_zero] at h1
      simp only [add_zero] at h1
      rw [hδζfst, Cochain.comp_neg] at h1
      change δ 0 1 g₀ = _ at h1
      rw [h1]
      have hinrfst : (Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp fstC
          (by decide : (0 : ℤ) + 1 = 1) = 0 := CochainComplex.mappingCone.inr_fst f
      rw [hinrfst, neg_zero]
    let g_coc : Cocycle D C 0 := Cocycle.mk g₀ 1 rfl hδg₀
    let g : D ⟶ C := (Cocycle.equivHom D C).symm g_coc
    have hg_eq : Cochain.ofHom g = g₀ :=
      congrArg (fun x : Cocycle D C 0 => (x : Cochain D C 0))
        ((Cocycle.equivHom D C).apply_symm_apply g_coc)
    let α : Cochain C C (-1) :=
      -((CochainComplex.mappingCone.inl f).comp ζfst (by decide : (-1 : ℤ) + 0 = -1))
    have hδα : δ (-1) 0 α = Cochain.ofHom (𝟙 C) - Cochain.ofHom (f ≫ g) := by
      have h1 : δ (-1) 0 ((CochainComplex.mappingCone.inl f).comp ζfst
          (by decide : (-1 : ℤ) + 0 = -1)) =
          (CochainComplex.mappingCone.inl f).comp (δ 0 1 ζfst) (by decide : (-1 : ℤ) + 1 = 0) +
            (0 : ℤ).negOnePow •
              (δ (-1) 0 (CochainComplex.mappingCone.inl f)).comp ζfst
                (by decide : (0 : ℤ) + 0 = 0) :=
        δ_comp (CochainComplex.mappingCone.inl f) ζfst
          (by decide : (-1 : ℤ) + 0 = -1) 0 1 0 (by decide) (by decide) (by decide)
      have hinlfst : (CochainComplex.mappingCone.inl f).comp fstC (by decide : (-1 : ℤ) + 1 = 0) =
          Cochain.ofHom (𝟙 C) := CochainComplex.mappingCone.inl_fst f
      rw [hδζfst, Cochain.comp_neg, hinlfst,
        Int.negOnePow_zero, one_smul, CochainComplex.mappingCone.δ_inl f, Cochain.ofHom_comp,
        Cochain.comp_assoc (Cochain.ofHom f) (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          ζfst (by decide : (0 : ℤ) + 0 = 0) (by decide : (0 : ℤ) + 0 = 0)
          (by decide : (0 : ℤ) + 0 + 0 = 0)] at h1
      change δ (-1) 0 ((CochainComplex.mappingCone.inl f).comp ζfst
          (by decide : (-1 : ℤ) + 0 = -1)) =
        -Cochain.ofHom (𝟙 C) + (Cochain.ofHom f).comp g₀ (by decide : (0 : ℤ) + 0 = 0) at h1
      dsimp [α]
      rw [δ_neg, h1, ← hg_eq, ← Cochain.ofHom_comp]
      abel
    let β : Cochain D D (-1) :=
      (Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp
        (ζ.comp (CochainComplex.mappingCone.snd f) (by decide : (-1 : ℤ) + 0 = -1))
        (by decide : (0 : ℤ) + -1 = -1)
    have hδβ : δ (-1) 0 β = Cochain.ofHom (𝟙 D) - Cochain.ofHom (g ≫ f) := by
      have h1 : δ (-1) 0 ((Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp
          (ζ.comp (CochainComplex.mappingCone.snd f) (by decide : (-1 : ℤ) + 0 = -1))
          (by decide : (0 : ℤ) + -1 = -1)) =
          (Cochain.ofHom (CochainComplex.mappingCone.inr f)).comp
            (δ (-1) 0 (ζ.comp (CochainComplex.mappingCone.snd f) (by decide : (-1 : ℤ) + 0 = -1)))
            (by decide : (0 : ℤ) + 0 = 0) +
            (-1 : ℤ).negOnePow •
              (δ 0 1 (Cochain.ofHom (CochainComplex.mappingCone.inr f))).comp
                (ζ.comp (CochainComplex.mappingCone.snd f) (by decide : (-1 : ℤ) + 0 = -1))
                (by decide : (1 : ℤ) + -1 = 0) :=
        δ_comp (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          (ζ.comp (CochainComplex.mappingCone.snd f) (by decide : (-1 : ℤ) + 0 = -1))
          (by decide : (0 : ℤ) + -1 = -1) 1 0 0 (by decide) (by decide) (by decide)
      have h2 : δ (-1) 0 (ζ.comp (CochainComplex.mappingCone.snd f)
          (by decide : (-1 : ℤ) + 0 = -1)) =
          ζ.comp (δ 0 1 (CochainComplex.mappingCone.snd f)) (by decide : (-1 : ℤ) + 1 = 0) +
            (0 : ℤ).negOnePow •
              (δ (-1) 0 ζ).comp (CochainComplex.mappingCone.snd f)
                (by decide : (0 : ℤ) + 0 = 0) :=
        δ_comp ζ (CochainComplex.mappingCone.snd f)
          (by decide : (-1 : ℤ) + 0 = -1) 0 1 0 (by decide) (by decide) (by decide)
      have hδsnd : δ 0 1 (CochainComplex.mappingCone.snd f) =
          -(fstC.comp (Cochain.ofHom f) (by decide : (1 : ℤ) + 0 = 1)) :=
        CochainComplex.mappingCone.δ_snd f
      rw [hδsnd, Int.negOnePow_zero, one_smul, hδζ, Cochain.id_comp]
        at h2
      rw [OMA.P_mo_232044.δ_ofHom (CochainComplex.mappingCone.inr f) 1, Cochain.zero_comp,
        smul_zero] at h1
      simp only [add_zero] at h1
      rw [h2, Cochain.comp_add, Cochain.comp_neg,
        CochainComplex.mappingCone.inr_snd f] at h1
      rw [Cochain.comp_neg,
        ← Cochain.comp_assoc ζ fstC (Cochain.ofHom f)
          (by decide : (-1 : ℤ) + 1 = 0) (by decide : (1 : ℤ) + 0 = 1)
          (by decide : (-1 : ℤ) + 1 + 0 = 0),
        ← Cochain.comp_assoc (Cochain.ofHom (CochainComplex.mappingCone.inr f))
          (ζ.comp fstC (by decide : (-1 : ℤ) + 1 = 0)) (Cochain.ofHom f)
          (by decide : (0 : ℤ) + 0 = 0) (by decide : (0 : ℤ) + 0 = 0)
          (by decide : (0 : ℤ) + 0 + 0 = 0)] at h1
      change δ (-1) 0 β =
        -(g₀.comp (Cochain.ofHom f) (by decide : (0 : ℤ) + 0 = 0)) + Cochain.ofHom (𝟙 D) at h1
      rw [h1, ← hg_eq, ← Cochain.ofHom_comp]
      abel
    have h1 : Homotopy (𝟙 C) (f ≫ g) :=
      (Cochain.equivHomotopy (𝟙 C) (f ≫ g)).symm ⟨α, by rw [hδα]; abel⟩
    have h2 : Homotopy (𝟙 D) (g ≫ f) :=
      (Cochain.equivHomotopy (𝟙 D) (g ≫ f)).symm ⟨β, by rw [hδβ]; abel⟩
    exact ⟨{ hom := f, inv := g, homotopyHomInvId := h1.symm, homotopyInvHomId := h2.symm }, rfl⟩
