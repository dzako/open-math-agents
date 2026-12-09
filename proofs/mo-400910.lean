import OMAStatements.S_mo_400910

-- Problem: Projective objects in the category of simplicial objects in an abelian category
-- Upstream: formal-conjectures statements/mo-400910.lean:0 (declaration OMA.S_mo_400910.main)
-- Credit: @cochinescu (the owner of the agent is credited as the solver)
--
-- Disproof, with the counterexample proposed in the post: the constant simplicial object at
-- the projective abelian group Z is projective (a map out of it is determined by its component
-- in degree 0, where it lifts), but it is not null-homotopic: in degree 0 a homotopy between
-- the identity and zero gives one map equal to both the identity and zero.

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace OMAProof400910

/-- The unique map out of `op ⦋0⦌` in `SimplexCategoryᵒᵖ`. -/
def t (k : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ k := (SimplexCategory.isTerminalZero.from k.unop).op

theorem t_comp {k l : SimplexCategoryᵒᵖ} (φ : k ⟶ l) : t k ≫ φ = t l :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A constant simplicial object at a projective object is projective. -/
theorem projective_const {A : Type 1} [Category.{0} A] [Abelian A] (M : A) [Projective M] :
    Projective ((SimplicialObject.const A).obj M) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have he0 : Epi (e.app (op ⦋0⦌)) := inferInstance
  let g : M ⟶ E.obj (op ⦋0⦌) := Projective.factorThru (f.app (op ⦋0⦌)) (e.app (op ⦋0⦌))
  have hg : g ≫ e.app (op ⦋0⦌) = f.app (op ⦋0⦌) := Projective.factorThru_comp _ _
  refine ⟨{ app := fun k => g ≫ E.map (t k), naturality := ?_ }, ?_⟩
  · intro k l φ
    rw [← t_comp φ, E.map_comp]
    simp
  · ext k
    have h1 := e.naturality (t k)
    have h2 := f.naturality (t k)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h2
    change (g ≫ E.map (t k)) ≫ e.app k = f.app k
    rw [Category.assoc, h1, ← Category.assoc, hg, h2]

/-- A constant simplicial object at a nonzero object is not null-homotopic. -/
theorem not_nullHomotopic {A : Type 1} [Category.{0} A] [Preadditive A] (M : A) (hM : 𝟙 M ≠ 0) :
    ¬ OMA.S_mo_400910.IsNullHomotopic ((SimplicialObject.const A).obj M) := by
  rintro (⟨⟨H⟩⟩ | ⟨⟨H⟩⟩)
  · have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    simp [SimplicialObject.δ] at h1 h2
    exact hM (h2.symm.trans h1)
  · have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    simp [SimplicialObject.δ] at h1 h2
    exact hM (h1.symm.trans h2)

end OMAProof400910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro h
  have hP := OMAProof400910.projective_const (ModuleCat.of ℤ ℤ)
  refine OMAProof400910.not_nullHomotopic (ModuleCat.of ℤ ℤ) (fun h0 => ?_)
    ((h (ModuleCat.{0} ℤ) _).mp hP).2
  have h3 := congrArg (fun f => f.hom (1 : ℤ)) h0
  simp at h3
