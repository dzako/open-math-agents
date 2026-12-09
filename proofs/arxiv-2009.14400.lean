import OMAStatements.S_arxiv_2009_14400
import Mathlib

theorem Yrr {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g : G) (y : V) : ρ g (ρ g⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem Yrr' {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g : G) (y : V) : ρ g⁻¹ (ρ g y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem Ymul {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g h : G) (y : V) : ρ (g * h) y = ρ g (ρ h y) := by
  rw [map_mul, Module.End.mul_apply]

noncomputable def Yfwd {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (φ : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) :
    G ⧸ H → (V →ₗ[R] W) :=
  fun q => σ q.out ∘ₗ φ.toLinearMap ∘ₗ ρ q.out⁻¹

theorem Yfwd_mk {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (φ : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) (g : G) (x : V) :
    Yfwd H ρ σ φ (QuotientGroup.mk g) x = σ g (φ (ρ g⁻¹ x)) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  simp only [Yfwd, LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
  rw [hh, mul_inv_rev, Ymul σ, Ymul ρ]
  congr 1
  have := Representation.IntertwiningMap.isIntertwining _ _ φ h (ρ (h : G)⁻¹ (ρ g⁻¹ x))
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at this
  rw [← this, Yrr]

theorem Yfwd_mem {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (φ : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) :
    Yfwd H ρ σ φ ∈ OMA.S_arxiv_2009_14400.CosetMaps H ρ σ := by
  intro g t x
  rw [Yfwd_mk, Yfwd_mk, mul_inv_rev, Ymul ρ, Yrr', Ymul σ]

theorem Ymk1 {G : Type*} [Group G] (H : Subgroup G) (h : G) (hh : h ∈ H) :
    (QuotientGroup.mk (h * 1) : G ⧸ H) = QuotientGroup.mk 1 := by
  rw [QuotientGroup.eq]; simpa using H.inv_mem hh

noncomputable def Ybwd {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (F : OMA.S_arxiv_2009_14400.CosetMaps H ρ σ) :
    Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) where
  toLinearMap := F.1 (QuotientGroup.mk 1)
  isIntertwining' h := by
    ext v
    have := F.2 (h : G) 1 v
    rw [Ymk1 H _ h.2] at this
    simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_14400.main := by
  intro R G V W _ _ _ _ _ _ H ρ σ
  refine ⟨
    { toFun := fun φ => ⟨Yfwd H ρ σ φ, Yfwd_mem H ρ σ φ⟩
      map_add' := ?_
      map_smul' := ?_
      invFun := Ybwd H ρ σ
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · intro φ ψ
    apply Subtype.ext
    funext q
    ext x
    simp [Yfwd]
  · intro c φ
    apply Subtype.ext
    funext q
    ext x
    simp [Yfwd]
  · intro φ
    ext x
    show Yfwd H ρ σ φ (QuotientGroup.mk 1) x = φ x
    rw [Yfwd_mk]; simp
  · intro F
    apply Subtype.ext
    funext q
    ext x
    show σ q.out (F.1 (QuotientGroup.mk 1) (ρ q.out⁻¹ x)) = F.1 q x
    have := F.2 q.out 1 (ρ q.out⁻¹ x)
    rw [Yrr, mul_one, QuotientGroup.out_eq'] at this
    exact this.symm
  · intro f x
    show Yfwd H ρ σ f (QuotientGroup.mk 1) x = f x
    rw [Yfwd_mk]; simp
