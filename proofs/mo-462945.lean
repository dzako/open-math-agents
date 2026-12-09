import OMAStatements.S_mo_462945
import Mathlib

namespace OMA.S_mo_462945

universe u v

theorem eval_natural {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) (X Y : Model.{u, v} arity n) (hX : valid X)
    (hY : valid Y) (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F t X hX x) = eval F t Y hY (φ.map x) := by
  let ψ : Hom F.model Y :=
    { map := φ.map ∘ (F.lift X hX (fun _ => x)).map
      op := by
        intro s y
        simp only [Function.comp, (F.lift X hX (fun _ => x)).op, φ.op]
      input := by
        intro i y
        simp only [Function.comp, (F.lift X hX (fun _ => x)).input, φ.input] }
  have hψ : ψ = F.lift Y hY (fun _ => φ.map x) := by
    apply F.lift_unique
    intro j
    simp only [ψ, Function.comp, F.lift_gen]
  have := congrArg (fun χ : Hom F.model Y => χ.map t) hψ
  simpa [ψ, eval] using this

theorem eval_gen {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) :
    eval F t F.model F.isValid (F.gen 0) = t := by
  let ι : Hom F.model F.model :=
    { map := id
      op := fun _ _ => rfl
      input := fun _ _ => rfl }
  have hι : ι = F.lift F.model F.isValid (fun _ => F.gen 0) := by
    apply F.lift_unique
    intro j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    rfl
  have := congrArg (fun χ : Hom F.model F.model => χ.map t) hι
  simpa [ι, eval] using this.symm

theorem eval_eq_apply {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (η : Operation valid) (X : Model.{u, v} arity n) (h : valid X)
    (x : X.carrier) :
    eval F (η.apply F.model F.isValid (F.gen 0)) X h x = η.apply X h x := by
  unfold eval
  rw [η.natural F.model X F.isValid h, F.lift_gen]

end OMA.S_mo_462945

open OMA.S_mo_462945 in
theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro hcond
    refine ⟨⟨fun X h x => eval (F 1) t X h x, ?_, ?_⟩, ?_, ?_⟩
    · intro X h s x
      let A := F (arity s)
      let φ := A.lift X h x
      have hx : x = fun j => φ.map (A.gen j) := by
        funext j
        exact (A.lift_gen X h x j).symm
      have h1 := hcond s
      simp only at h1
      calc eval (F 1) t X h (X.op s x)
          = eval (F 1) t X h (X.op s (fun j => φ.map (A.gen j))) := by rw [← hx]
        _ = eval (F 1) t X h (φ.map (A.model.op s A.gen)) := by rw [φ.op]
        _ = φ.map (eval (F 1) t A.model A.isValid (A.model.op s A.gen)) := by
            rw [eval_natural (F 1) t A.model X A.isValid h φ]
        _ = φ.map (A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))) := by
            rw [h1]
        _ = X.op s (fun j => φ.map (eval (F 1) t A.model A.isValid (A.gen j))) := by rw [φ.op]
        _ = X.op s (fun j => eval (F 1) t X h (φ.map (A.gen j))) := by
            congr 1
            funext j
            rw [eval_natural (F 1) t A.model X A.isValid h φ]
        _ = X.op s (fun j => eval (F 1) t X h (x j)) := by
            congr 1
            funext j
            rw [A.lift_gen X h x j]
    · intro X Y hX hY φ x
      exact eval_natural (F 1) t X Y hX hY φ x
    · exact eval_gen (F 1) t
    · intro η' hη'
      obtain ⟨app, pr, na⟩ := η'
      have : app = fun X h x => eval (F 1) t X h x := by
        funext X h x
        rw [← hη']
        exact (eval_eq_apply (F 1) ⟨app, pr, na⟩ X h x).symm
      subst this
      rfl
  · rintro ⟨η, hη, -⟩ s
    simp only
    subst hη
    rw [eval_eq_apply, η.preserves]
    congr 1
    funext j
    rw [eval_eq_apply]
