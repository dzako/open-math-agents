import OMAStatements.S_mo_41499
import Mathlib

open OMA.S_mo_41499

universe u

noncomputable def OMA.mo41499_hmul {X : Type u} [TopologicalSpace X] {f f' g g' : C(X, Circle)}
    (F : ContinuousMap.Homotopy f f') (G : ContinuousMap.Homotopy g g') :
    ContinuousMap.Homotopy (f * g) (f' * g') where
  toFun p := F p * G p
  continuous_toFun := F.continuous.mul G.continuous
  map_zero_left x := by simp
  map_one_left x := by simp

noncomputable def OMA.mo41499_hinv {X : Type u} [TopologicalSpace X] {f f' : C(X, Circle)}
    (F : ContinuousMap.Homotopy f f') : ContinuousMap.Homotopy f⁻¹ f'⁻¹ where
  toFun p := (F p)⁻¹
  continuous_toFun := F.continuous.inv
  map_zero_left x := by simp
  map_one_left x := by simp

theorem OMA.mo41499_mul {X : Type u} [TopologicalSpace X] {f f' g g' : C(X, Circle)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') : (f * g).Homotopic (f' * g') :=
  ⟨OMA.mo41499_hmul hf.some hg.some⟩

theorem OMA.mo41499_inv {X : Type u} [TopologicalSpace X] {f f' : C(X, Circle)}
    (hf : f.Homotopic f') : (f⁻¹).Homotopic (f'⁻¹) :=
  ⟨OMA.mo41499_hinv hf.some⟩

noncomputable def OMA.mo41499_G (X : Type u) (t : TopologicalSpace X) : CommGroup (@CircleClasses X t) where
  mul := Quotient.map₂ (· * ·) (fun _ _ hf _ _ hg => OMA.mo41499_mul hf hg)
  one := classOf 1
  inv := Quotient.map (·⁻¹) (fun _ _ h => OMA.mo41499_inv h)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg classOf (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg classOf (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg classOf (mul_one a)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact congrArg classOf (inv_mul_cancel a)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg classOf (mul_comm a b)

theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  refine ⟨OMA.mo41499_G, ?_, ?_⟩
  · intro X t
    letI := OMA.mo41499_G X t
    refine ⟨fun f g => rfl, rfl, fun f => rfl, ?_⟩
    intro f g w hf hg
    have hfold : wedgeFold.comp w = (wedgeLeft.comp w) * (wedgeRight.comp w) := by
      have key : ∀ z : CircleWedge, wedgeFold z = z.val.1 * z.val.2 := by
        intro z
        rcases z.property with h | h
        · simp [wedgeFold, h]
        · by_cases h' : z.val.1 = 1 <;> simp [wedgeFold, h, h']
      ext x
      simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply, key]
      rfl
    rw [hfold]
    change classOf _ = classOf f * classOf g
    rw [show classOf f = classOf (wedgeLeft.comp w) from (Quotient.sound hf).symm,
      show classOf g = classOf (wedgeRight.comp w) from (Quotient.sound hg).symm]
    rfl
  · intro X Y tX tY k
    letI := OMA.mo41499_G X tX
    letI := OMA.mo41499_G Y tY
    refine ⟨{ toFun := Quotient.map (fun f : C(Y, Circle) => f.comp k)
                (fun _ _ h => h.comp (ContinuousMap.Homotopic.refl k))
              map_one' := rfl
              map_mul' := ?_ }, fun f => rfl⟩
    rintro ⟨a⟩ ⟨b⟩
    rfl
