import OMAStatements.S_mo_302735

open OMA.S_mo_302735

private def additiveEnd (A : Type*) [AddCommGroup A] : Module.End ℤ A ≃+* AddMonoid.End A where
  toFun := LinearMap.toAddMonoidHom
  invFun := AddMonoidHom.toIntLinearMap
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_mul' f g := by ext x; rfl
  map_add' f g := by ext x; rfl

private noncomputable def descend {ι : Type*} (N : Submodule ℤ (Free ι)) :
    stabilizer N →+* Module.End ℤ (Free ι ⧸ N) where
  toFun f := N.mapQ N f.val f.property
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rfl
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    change N.mkQ 0 = 0
    exact map_zero _
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    exact map_add N.mkQ (f.val y) (g.val y)

private theorem descend_surjective {ι : Type*} (N : Submodule ℤ (Free ι)) :
    Function.Surjective (descend N) := by
  intro g
  obtain ⟨f, hf⟩ := Module.projective_lifting_property N.mkQ (g.comp N.mkQ) N.mkQ_surjective
  have he (y : Free ι) : N.mkQ (f y) = g (N.mkQ y) :=
    LinearMap.congr_fun hf y
  have hn : ∀ y ∈ N, f y ∈ N := by
    intro y hy
    have hz : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
    exact (Submodule.Quotient.mk_eq_zero N).mp (by change N.mkQ (f y) = 0; rw [he, hz, map_zero])
  refine ⟨⟨f, hn⟩, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := N.mkQ_surjective x
  exact he y

private theorem descend_ker {ι : Type*} (N : Submodule ℤ (Free ι)) (f : stabilizer N) :
    f ∈ RingHom.ker (descend N) ↔ ∀ x, f.val x ∈ N := by
  change descend N f = 0 ↔ _
  constructor
  · intro h x
    exact (Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun h (N.mkQ x))
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero N).mpr (h y)

theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  classical
  intro R _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    let π : Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
    have hπ : Function.Surjective π := by
      intro a
      exact ⟨Finsupp.single a 1, by simp [π]⟩
    let N := LinearMap.ker π
    let d := descend N
    let E := (d.quotientKerEquivOfSurjective (descend_surjective N)).trans
      (((π.quotKerEquivOfSurjective hπ).conjRingEquiv).trans (additiveEnd A))
    exact ⟨A, N, RingHom.ker d, inferInstance, descend_ker N, ⟨e.trans E.symm⟩⟩
  · rintro ⟨ι, N, I, _, hI, ⟨e⟩⟩
    have hi : I = RingHom.ker (descend N) := Ideal.ext fun f =>
      (hI f).trans (descend_ker N f).symm
    subst I
    let E := (descend N).quotientKerEquivOfSurjective (descend_surjective N)
    exact ⟨Free ι ⧸ N, inferInstance, ⟨e.trans (E.trans (additiveEnd _))⟩⟩
