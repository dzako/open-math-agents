import OMAStatements.S_mo_470935
import Mathlib

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935

theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  set g := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F with hg
  have hF : F = SingleObj.mapHom _ _ g := by simp [hg]
  have key : ∀ f : V →ₗ[k] W, encodedFunctor f = F ↔ (TrivSqZeroExt.map f).toMonoidHom = g := by
    intro f
    rw [hF, encodedFunctor]
    exact (SingleObj.mapHom _ _).injective.eq_iff
  simp only [key]
  constructor
  · rintro ⟨hadd0, halg0, hfst0⟩
    have hadd : ∀ x y, g (x + y) = g x + g y := hadd0
    have halg : ∀ r : k, g (algebraMap k (TrivSqZeroExt k V) r) = algebraMap k (TrivSqZeroExt k W) r := halg0
    have hfst : ∀ x, (g x).fst = x.fst := hfst0
    have hsnd0 : ∀ x : V, (g (inr x)).fst = 0 := fun x => by rw [hfst]; simp
    let f : V →ₗ[k] W :=
      { toFun := fun x => (g (inr x)).snd
        map_add' := fun x y => by simp [inr_add, hadd]
        map_smul' := fun r x => by
          have : (inr (r • x) : TrivSqZeroExt k V) = algebraMap k _ r * inr x := by
            ext <;> simp [algebraMap_eq_inl]
          rw [this, map_mul, halg]
          simp [algebraMap_eq_inl, hsnd0] }
    have hgf : (TrivSqZeroExt.map f).toMonoidHom = g := by
      ext x
      · simp [hfst]
      · have : x = algebraMap k _ x.fst + inr x.snd := by ext <;> simp [algebraMap_eq_inl]
        conv_rhs => rw [this, hadd, halg]
        simp [f, algebraMap_eq_inl]
    refine ⟨f, hgf, fun f' hf' => ?_⟩
    ext x
    have h1 := congrArg (fun φ : TrivSqZeroExt k V →* TrivSqZeroExt k W => (φ (inr x)).snd) (hf'.trans hgf.symm)
    simpa using h1
  · rintro ⟨f, hf, -⟩
    show (∀ x y, g (x + y) = g x + g y) ∧
      (∀ r : k, g (algebraMap k (TrivSqZeroExt k V) r) = algebraMap k (TrivSqZeroExt k W) r) ∧
      (∀ x, (g x).fst = x.fst)
    rw [← hf]
    refine ⟨fun x y => by simp, fun r => by simp, fun x => by simp⟩
