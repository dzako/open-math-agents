import OMAStatements.S_mo_449731
import Mathlib

open CategoryTheory

abbrev OMA.B449731 : Cat.{0, 0} := Cat.of (Codiscrete Unit)

def OMA.X449731 : BasedCategory.{0, 0} OMA.B449731 where
  obj := Codiscrete Bool
  p := Codiscrete.functor (fun _ => ())

lemma OMA.lift449731 {R S : OMA.B449731} (f : R ⟶ S) {a b : OMA.X449731.obj} (φ : a ⟶ b) :
    OMA.X449731.p.IsHomLift f φ := by
  exact IsHomLift.of_fac OMA.X449731.p f φ rfl rfl rfl

lemma OMA.iso449731 {a b : OMA.X449731.obj} (φ : a ⟶ b) : IsIso φ :=
  ⟨⟨(Codiscrete.iso b a).hom, rfl, rfl⟩⟩

lemma OMA.sc449731 {R S : OMA.B449731} (f : R ⟶ S) {a b : OMA.X449731.obj} (φ : a ⟶ b) :
    OMA.X449731.p.IsStronglyCartesian f φ := by
  haveI := OMA.lift449731 f φ
  haveI := OMA.iso449731 φ
  infer_instance

lemma OMA.cart449731 {R S : OMA.B449731} (f : R ⟶ S) {a b : OMA.X449731.obj} (φ : a ⟶ b) :
    OMA.X449731.p.IsCartesian f φ := by
  haveI := OMA.sc449731 f φ
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  let K : OMA.S_mo_449731.Cleavage OMA.X449731 := fun a b f =>
    { source := a, hom := 𝟙 a, isCartesian := OMA.sc449731 f _ }
  let K' : OMA.S_mo_449731.Cleavage OMA.X449731 := fun a b f =>
    { source := (⟨!a.as⟩ : Codiscrete Bool), hom := (Codiscrete.iso _ a).hom,
      isCartesian := OMA.sc449731 f _ }
  have hfib : OMA.X449731.p.IsFibered :=
    { exists_isCartesian' := fun {a} {R} f => ⟨a, 𝟙 a, OMA.cart449731 f _⟩
      comp := by
        intros
        exact OMA.cart449731 _ _ }
  refine ⟨OMA.B449731, OMA.X449731, OMA.X449731, K, K', BasedFunctor.id _, hfib, hfib, ?_, ?_⟩
  · intro a a' b b' f g _
    exact OMA.cart449731 f _
  · refine ⟨(⟨true⟩ : Codiscrete Bool), (⟨()⟩ : Codiscrete Unit), 𝟙 _, ?_⟩
    intro h
    have := congrArg (fun x => (Comma.left x : Codiscrete Bool).as) h
    exact absurd (this : true = false) (by decide)
