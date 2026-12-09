import OMAStatements.S_mo_257710

/-!
# Proof of MathOverflow 257710

Let `f : X → Y` be surjective, with `Y` equipped with `m : MeasurableSpace Y`, `X` equipped
with the pullback σ-algebra `m.comap f`, and `Quotient (fiberRelation f)` equipped with the
pushforward σ-algebra `(m.comap f).map q`.

1. Because `f` is surjective and `fiberRelation f` identifies points with the same `f`-image,
   `fiberMap f` is a bijection whose inverse preimage maps any measurable quotient set `u` to
   the measurable `s : Set Y` satisfying `q ⁻¹' u = f ⁻¹' s`, giving a `MeasurableEquiv`.
2. Pushforward `Measure.map f μ = ν` reduces via `Measure.ext_iff` and `Measure.map_apply` to
   matching values on preimages `f ⁻¹' s` of measurable sets `s : Set Y`.
3. Choosing a right inverse `sec : Y → X` of `f` (`f (sec y) = y`), every pullback-measurable
   set `f ⁻¹' s` has `sec ⁻¹' (f ⁻¹' s) = s`, so `sec` is measurable and `μ = Measure.map sec ν`
   is the unique measure on `X` pushing forward along `f` to `ν`.
-/

namespace OMA.S_mo_257710_proof

open MeasureTheory
open OMA.S_mo_257710

private lemma main_proof : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  let q : X → Quotient (fiberRelation f) := Quotient.mk (fiberRelation f)
  letI : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  have hf_meas : Measurable f := fun s hs => ⟨s, hs, rfl⟩
  have hbij : Function.Bijective (fiberMap f) := by
    constructor
    · intro a b hab
      induction a using Quotient.ind with
      | _ x =>
        induction b using Quotient.ind with
        | _ x' => exact Quotient.sound hab
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨q x, rfl⟩
  let eqv : Quotient (fiberRelation f) ≃ Y := Equiv.ofBijective (fiberMap f) hbij
  have heqv_coe : (⇑eqv : Quotient (fiberRelation f) → Y) = fiberMap f := rfl
  have hmeas_to : Measurable (eqv : Quotient (fiberRelation f) → Y) := by
    intro s hs
    change MeasurableSet[m.comap f] (q ⁻¹' ((eqv : Quotient (fiberRelation f) → Y) ⁻¹' s))
    have hpre : q ⁻¹' ((eqv : Quotient (fiberRelation f) → Y) ⁻¹' s) = f ⁻¹' s := by
      ext x
      change fiberMap f (q x) ∈ s ↔ f x ∈ s
      rfl
    rw [hpre]
    exact ⟨s, hs, rfl⟩
  have hmeas_inv : Measurable eqv.symm := by
    intro u hu
    change MeasurableSet[m.comap f] (q ⁻¹' u) at hu
    rcases hu with ⟨s, hs, hpre⟩
    have heq : eqv.symm ⁻¹' u = s := by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have hgx : eqv.symm (f x) = q x := by
        apply eqv.injective
        change eqv (eqv.symm (f x)) = fiberMap f (q x)
        simp only [Equiv.apply_symm_apply]
        rfl
      simp only [Set.mem_preimage, hgx]
      have hx1 : q x ∈ u ↔ x ∈ q ⁻¹' u := Iff.rfl
      have hx2 : x ∈ f ⁻¹' s ↔ f x ∈ s := Iff.rfl
      rw [hx1, ← hpre, hx2]
    rw [heq]
    exact hs
  have hconj1 : ∃ e : Quotient (fiberRelation f) ≃ᵐ Y,
      (⇑e : Quotient (fiberRelation f) → Y) = fiberMap f :=
    ⟨⟨eqv, hmeas_to, hmeas_inv⟩, heqv_coe⟩
  have hconj2 : ∀ μ : Measure X, ∀ ν : Measure Y,
      Measure.map f μ = ν ↔ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) = ν s := by
    intro μ ν
    rw [Measure.ext_iff]
    refine forall₂_congr fun s hs => ?_
    rw [Measure.map_apply hf_meas hs]
  refine ⟨hconj1, hconj2, ?_⟩
  intro ν
  let sec : Y → X := fun y => (hf y).choose
  have hsec : ∀ y, f (sec y) = y := fun y => (hf y).choose_spec
  have hsec_meas : Measurable sec := by
    intro A hA
    rcases hA with ⟨s, hs, rfl⟩
    have hpre : sec ⁻¹' (f ⁻¹' s) = s := by
      ext y
      simp [hsec y]
    rw [hpre]
    exact hs
  refine ⟨Measure.map sec ν, ?_, ?_⟩
  · dsimp only
    rw [Measure.map_map hf_meas hsec_meas]
    have hid : f ∘ sec = id := funext hsec
    rw [hid, Measure.map_id]
  · intro μ' hμ'
    have hmap : Measure.map f (Measure.map sec ν) = ν := by
      rw [Measure.map_map hf_meas hsec_meas]
      have hid : f ∘ sec = id := funext hsec
      rw [hid, Measure.map_id]
    rw [Measure.ext_iff]
    intro A hA
    rcases hA with ⟨s, hs, rfl⟩
    exact ((hconj2 μ' ν).mp hμ' s hs).trans ((hconj2 (Measure.map sec ν) ν).mp hmap s hs).symm

end OMA.S_mo_257710_proof

open OMA.S_mo_257710_proof in
theorem OMA.solution : type_of% @OMA.S_mo_257710.main := main_proof
